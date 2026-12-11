"""
Rebuild missing chop-chart history for a guillotine week.

The Fly machine sleeps when nobody is looking and the GitHub tick cron is
throttled, so the calibration log can miss whole game windows. This fills
each gap between two logged snapshots from ESPN play-by-play:

  - lineups: each surviving team's final Sleeper starters for the week;
  - points: every starter's fantasy points replayed play by play (the feed's
    play parser), then pinned to the logged points at both ends of the gap so
    the rebuilt line meets the real one exactly;
  - projections: the ones the dashboard had logged at the gap's edges;
  - chop %: the page's own simulation (blotter.simulate, 3000 draws) at each
    scoring play and every five minutes of game time.

Rows go into team_snaps / chop_snaps on Fly with INSERT OR IGNORE (never over
real data), and the inserted timestamps are saved under rebuild_undo/ so a
rebuild can be removed again. Where the log starts after the week's first
kickoff or stops before its last game ends, it adds an anchor (zeros before
kickoff; Sleeper's official finals once the week is over). It first hits /tick, which logs a fresh real
snapshot, so a gap running up to now has an anchor at its end.

    .venv/bin/python rebuild_chop.py                      # Paris, current week
    .venv/bin/python rebuild_chop.py --week 12 --dry-run  # show gaps, write nothing
    .venv/bin/python rebuild_chop.py --undo rebuild_undo/<file>.json

Needs flyctl logged in (`fly auth login`).
"""
import argparse
import base64
import bisect
import datetime
import gzip
import json
import subprocess
import sys
import time
from pathlib import Path

import numpy as np
import requests

import blotter as b

APP = "fantasydash"
SITE = "https://fantasydash.fly.dev"
DB = "/data/blotter.sqlite"
MIN_GAP = 600              # seconds between logged snapshots worth filling
GRID = 300                 # extra rebuilt snapshot every 5 min of live play
SIMS = 3000
UNDO_DIR = Path(__file__).parent / "rebuild_undo"
ARG_CHUNK = 100_000        # bytes per ssh command argument (Linux caps one at 128 KB)


# ---------------------------------------------------------------- fly helpers

def wake(tick=True):
    """Start the machine (auto-start on request); /tick also logs a snapshot."""
    r = requests.get(f"{SITE}/{'tick' if tick else 'healthz'}", timeout=120)
    print(f"{'tick' if tick else 'healthz'}: {r.status_code} {r.text.strip()[:60]}")
    time.sleep(3)


def fly_python(code, data=None):
    """Run `code` with python3 on the Fly machine; `data` (bytes) is staged at
    /tmp/rebuild.data first. Returns stdout."""
    def ssh(cmd, retry=True):
        out = subprocess.run(["flyctl", "ssh", "console", "--app", APP, "-C", f"sh -c '{cmd}'"],
                             capture_output=True, text=True, timeout=300)
        if out.returncode:
            err = out.stderr.strip() or out.stdout.strip()
            # The machine auto-stops when idle, e.g. while the rebuild computes.
            if retry and any(s in err for s in ("no started VMs", "handshake failed", "tunnel unavailable", "timed out")):
                wake(tick=False)
                return ssh(cmd, retry=False)
            raise RuntimeError(err)
        return out.stdout
    if data is not None:
        blob = base64.b64encode(gzip.compress(data)).decode()
        for i in range(0, len(blob), ARG_CHUNK):
            ssh(f"echo {blob[i:i + ARG_CHUNK]} {'>' if i == 0 else '>>'} /tmp/rebuild.b64")
    src = base64.b64encode(code.encode()).decode()
    return ssh(f"echo {src} | base64 -d > /tmp/rebuild.py && python3 /tmp/rebuild.py")


def remote_json(code, data=None):
    out = fly_python(code, data)
    line = next((x for x in out.splitlines() if x.startswith("JSON")), None)
    if line is None:
        raise RuntimeError(f"no result from Fly:\n{out[-2000:]}")
    return json.loads(gzip.decompress(base64.b64decode(line[4:])))


REMOTE_HEAD = f"""
import sqlite3, json, gzip, base64, sys
con = sqlite3.connect("{DB}", timeout=60)
def emit(obj):
    sys.stdout.write("JSON" + base64.b64encode(gzip.compress(json.dumps(obj).encode())).decode() + "\\n")
def staged():
    return json.loads(gzip.decompress(base64.b64decode(open("/tmp/rebuild.b64").read())))
"""


def dump_logged(lid, week, season):
    return remote_json(REMOTE_HEAD + f"""
L, W, S = {lid!r}, {week}, {season!r}
emit({{
  "players": con.execute("SELECT ts, rid, pid, pos, act, proj, rem, team FROM players WHERE season=? AND week=? AND league_id=?", (S, W, L)).fetchall(),
  "team_ts": [t for (t,) in con.execute("SELECT DISTINCT ts FROM team_snaps WHERE season=? AND week=? AND league_id=?", (S, W, L))],
}})
""")


# ------------------------------------------------------------- ESPN replay

ESPN_CACHE = Path(__file__).parent / "espn_cache"     # finished games' summaries (gitignored)


def espn_summary(event_id, final):
    """One game's ESPN summary. Finished games are cached on disk so dry runs,
    reruns and redo after undo don't hit ESPN again; live ones are always fetched.
    Calls are spaced out: a burst of fetches got this Mac 403'd by ESPN in 12/2026."""
    path = ESPN_CACHE / f"{event_id}.json.gz"
    if final and path.exists():
        return json.loads(gzip.decompress(path.read_bytes()))
    time.sleep(1.5)
    sm = requests.get(f"{b.ESPN_SITE}/summary?event={event_id}", headers=b.ESPN_UA, timeout=20).json()
    if final:
        ESPN_CACHE.mkdir(exist_ok=True)
        path.write_bytes(gzip.compress(json.dumps(sm).encode()))
    return sm


def espn_games(week):
    sb = requests.get(f"{b.ESPN_SITE}/scoreboard?dates={b.CONFIG['season']}&seasontype=2&week={week}",
                      headers=b.ESPN_UA, timeout=15).json()
    games = {}
    for ev in sb.get("events", []):
        state = ev["status"]["type"]["state"]
        if state == "pre":
            games["_pending"] = True
            continue
        sm = espn_summary(ev["id"], state == "post")
        drives = sm.get("drives") or {}
        raw = [pl for d in drives.get("previous") or [] for pl in d.get("plays") or []]
        raw += (drives.get("current") or {}).get("plays") or []
        seen, plays = set(), []
        for pl in raw:                    # the current drive is also in previous
            if pl.get("id") not in seen:
                seen.add(pl.get("id"))
                plays.append(pl)
        comp = (sm.get("header", {}).get("competitions") or [{}])[0]
        teams = {c["id"]: b.ESPN_TEAM_FIX.get(c["team"]["abbreviation"], c["team"]["abbreviation"])
                 for c in comp.get("competitors", [])}
        games[ev["id"]] = {"plays": plays, "teams": teams, "label": ev["shortName"], "final": state == "post"}
    return games


def wallclock(pl):
    w = pl.get("wallclock")
    return datetime.datetime.fromisoformat(w.replace("Z", "+00:00")).timestamp() if w else None


def remaining_timelines(games):
    """{team: (sorted [(ts, fraction of game left)], final ts or None)}, the
    same 1 -> 0 scale load_game_state uses."""
    out = {}
    for g in games.values():
        tl = []
        for pl in g["plays"]:
            t = wallclock(pl)
            if t is None:
                continue
            q = (pl.get("period") or {}).get("number") or 1
            try:
                mm, ss = ((pl.get("clock") or {}).get("displayValue") or "15:00").split(":")
                clock = int(mm) * 60 + int(ss)
            except ValueError:
                clock = 900
            frac = clock / 3600 if q > 4 else ((4 - q) * 900 + clock) / 3600
            tl.append((t, max(0.0, min(1.0, frac))))
        tl.sort()
        end = tl[-1][0] if g["final"] and tl else None
        for team in g["teams"].values():
            out[team] = (tl, end)
    return out


def rem_at(tls, team, t):
    if team not in tls:
        return 1.0                        # no game started (or bye)
    tl, end = tls[team]
    if not tl or t < tl[0][0]:
        return 1.0
    if end and t >= end + 60:
        return 0.0
    return tl[bisect.bisect_right([x for x, _ in tl], t) - 1][1]


def play_points(games, book, scoring):
    """{pid: [(ts, cumulative points)]} from the feed's play parser."""
    b.load_plays = lambda: {gid: {"teams": g["teams"], "label": g["label"], "plays": g["plays"]}
                            for gid, g in games.items()}
    b.FEED_MAX = 10 ** 7
    wall = {pl.get("id"): wallclock(pl) for g in games.values() for pl in g["plays"]}
    events = []
    for e in b.build_feed(book, None, {"P": {"scoring": scoring}}):
        t = wall.get(e["id"]) or e["ts"]
        for p in e["players"]:
            if p["deltas"].get("P"):
                events.append((t, p["id"], p["deltas"]["P"]))
    cum = {}
    for t, pid, d in sorted(events):
        c = cum.setdefault(pid, [(0, 0.0)])
        c.append((t, c[-1][1] + d))
    return cum


# ------------------------------------------------------------------ rebuild

def rebuild(lid, week, season):
    lg = b.get(f"/league/{lid}")
    scoring = lg["scoring_settings"]
    players = b.load_players()
    alive = {str(m["roster_id"]): [p for p in m["starters"] if p and p != "0"]
             for m in b.get(f"/league/{lid}/matchups/{week}") if any(p and p != "0" for p in m.get("starters") or [])}
    logged = dump_logged(lid, week, season)
    snaps, logged_team = {}, {}
    for ts, rid, pid, pos, act, proj, rem, team in logged["players"]:
        if team:
            logged_team[pid] = team       # the team he played for that week, not today's
        if rid in alive:
            snaps.setdefault(ts, {}).setdefault(rid, {})[pid] = {"act": act, "proj": proj, "rem": rem, "pos": pos}
    real = sorted(snaps)
    rebuilt_before = set(logged["team_ts"]) - set(real)
    games = espn_games(week)
    pending = games.pop("_pending", False)
    tls = remaining_timelines(games)
    team_of = lambda pid: logged_team.get(pid) or players.get(pid, {}).get("team")
    book = [{"id": pid, "name": players.get(pid, {}).get("name", pid), "team": team_of(pid),
             "for": ["P"], "against": [], "pts": 0}
            for pid in {p for ids in alive.values() for p in ids} | {p for s in snaps.values() for d in s.values() for p in d}]
    cum = play_points(games, book, scoring)
    final_stats = b.load_stats(season, week)

    def c_at(pid, t):
        c = cum.get(pid, [(0, 0.0)])
        return c[bisect.bisect_right([x for x, _ in c], t) - 1][1]

    def final_pts(pid):
        s = final_stats.get(pid) or {}
        return sum(v * scoring.get(k, 0) for k, v in s.items() if k in scoring)

    def act_at(rid, pid, t, t1, t2):
        """Points at t, pinned to the logged values at t1 and t2: shaped by
        the play-by-play where it saw the points, else by game clock."""
        d1, d2 = snaps[t1].get(rid, {}).get(pid), snaps[t2].get(rid, {}).get(pid)
        team = team_of(pid)
        a2 = d2["act"] if d2 else (final_pts(pid) if rem_at(tls, team, t2) == 0 else (d1 or {}).get("act", 0.0))
        a1 = d1["act"] if d1 else (0.0 if rem_at(tls, team, t1) == 1 else a2)
        if abs(a2 - a1) < 1e-9:
            return a1
        c1, c2 = c_at(pid, t1), c_at(pid, t2)
        if abs(c2 - c1) > 0.5:
            return a1 + (c_at(pid, t) - c1) / (c2 - c1) * (a2 - a1)
        f1, f2, ft = (1 - rem_at(tls, team, x) for x in (t1, t2, t))
        return a1 + ((ft - f1) / (f2 - f1) if f2 > f1 else 0.0) * (a2 - a1)

    def proj_of(rid, pid, t1, t2):
        for ts in (t1, t2):
            d = snaps[ts].get(rid, {}).get(pid)
            if d and d["proj"]:
                return d["proj"], d["pos"]
        return 0.0, players.get(pid, {}).get("pos", "WR")

    # Synthetic anchors where the log starts late or stops early: before the
    # week's first kickoff everyone sits at 0 (projections from the first
    # logged snapshot); once every game is final, Sleeper's official stats
    # for the last logged lineup. Without them the edges can't be rebuilt.
    synth = []
    starts = [tl[0][0] for tl, _ in tls.values() if tl]
    ends = [end for _, end in tls.values() if end]
    if real and starts and real[0] > min(starts):
        t0 = int(min(starts)) - 120
        snaps[t0] = {rid: {pid: {**d, "act": 0.0, "rem": 1.0} for pid, d in lineup.items()}
                     for rid, lineup in snaps[real[0]].items()}
        synth.append(t0)
    if real and ends and not pending and real[-1] < max(ends) + 90:
        t9 = int(max(ends)) + 120
        snaps[t9] = {rid: {pid: {**d, "act": round(final_pts(pid), 2), "rem": 0.0} for pid, d in lineup.items()}
                     for rid, lineup in snaps[real[-1]].items()}
        synth.append(t9)
    real = sorted(snaps)

    starters = {p for ids in alive.values() for p in ids} | {p for s in snaps.values() for d in s.values() for p in d}
    play_times = sorted({t for c in (cum.get(p, []) for p in starters) for t, _ in c[1:]})
    live_times = sorted(t for tl, _ in tls.values() for t, _ in tl)
    team_rows, chop_rows, gaps = [], [], []

    def emit(t, dets):
        sims = b.simulate(dets, SIMS)
        rids = list(dets)
        low = np.array([sims[r] for r in rids]).argmin(axis=0)
        share = np.bincount(low, minlength=len(rids)) / len(low)
        for rid, c in zip(rids, share):
            pts = sum(d["act"] for d in dets[rid].values())
            fin = sum(d["act"] + d["proj"] * d["rem"] for d in dets[rid].values())
            team_rows.append((season, week, lid, int(t), rid, round(pts, 2), round(fin, 2)))
            chop_rows.append((season, week, lid, int(t), rid, round(100 * float(c), 1)))
    for t1, t2 in zip(real, real[1:]):
        if t2 - t1 < MIN_GAP or any(t1 < t < t2 for t in rebuilt_before):
            continue
        live = [t for t in live_times if t1 < t < t2]
        times = {t for t in play_times if t1 < t < t2}
        if live:
            times |= {int(x) for x in np.arange(live[0], live[-1], GRID)}
            times |= {int(end + 90) for _, end in tls.values() if end and t1 < end + 90 < t2}
        if not times:
            continue
        gaps.append((t1, t2, len(times)))
        for t in sorted(times):
            dets = {}
            for rid, final_ids in alive.items():
                # The lineup the log had at the gap's end (what the real line
                # was summing), else Sleeper's final starters.
                ids = list(snaps[t2].get(rid) or snaps[t1].get(rid) or final_ids)
                dets[rid] = {}
                for pid in ids:
                    proj, pos = proj_of(rid, pid, t1, t2)
                    dets[rid][pid] = {"act": round(act_at(rid, pid, t, t1, t2), 2), "proj": proj,
                                      "rem": rem_at(tls, team_of(pid), t), "pos": pos}
            emit(t, dets)
    for t in synth:                       # the anchors themselves are new rows too
        if t not in rebuilt_before:
            emit(t, snaps[t])
    # Sanity: the last rebuilt point of each gap should sit on the next real one.
    worst = 0.0
    for t1, t2, _ in gaps:
        last = max(r[3] for r in team_rows if t1 < r[3] < t2)
        if t2 in synth:
            continue                      # nothing real to compare against
        for r in (r for r in team_rows if r[3] == last):
            real_pts = sum(d["act"] for d in snaps[t2].get(r[4], {}).values())
            worst = max(worst, abs(r[5] - real_pts))
    return gaps, team_rows, chop_rows, worst, real


def insert(team_rows, chop_rows):
    data = json.dumps({"team": team_rows, "chop": chop_rows}).encode()
    return remote_json(REMOTE_HEAD + """
d = staged()
before = con.total_changes
con.executemany("INSERT OR IGNORE INTO team_snaps VALUES (?,?,?,?,?,?,?)", [tuple(r) for r in d["team"]])
con.executemany("INSERT OR IGNORE INTO chop_snaps VALUES (?,?,?,?,?,?)", [tuple(r) for r in d["chop"]])
con.commit()
emit({"inserted": con.total_changes - before})
""", data)


def undo(path):
    rec = json.loads(Path(path).read_text())
    data = json.dumps(rec).encode()
    res = remote_json(REMOTE_HEAD + """
d = staged()
L, W, S = d["league_id"], d["week"], d["season"]
real = {t for (t,) in con.execute("SELECT DISTINCT ts FROM players WHERE season=? AND week=? AND league_id=?", (S, W, L))}
ts = [t for t in d["ts"] if t not in real]          # never touch logged snapshots
before = con.total_changes
for i in range(0, len(ts), 500):
    chunk = ts[i:i + 500]
    q = ",".join("?" * len(chunk))
    con.execute(f"DELETE FROM team_snaps WHERE season=? AND week=? AND league_id=? AND ts IN ({q})", (S, W, L, *chunk))
    con.execute(f"DELETE FROM chop_snaps WHERE season=? AND week=? AND league_id=? AND ts IN ({q})", (S, W, L, *chunk))
con.commit()
emit({"deleted": con.total_changes - before})
""", data)
    print(f"deleted {res['deleted']} rows")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--league", default=b.CONFIG["favorite_league"])
    ap.add_argument("--week", type=int)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--undo", metavar="FILE")
    a = ap.parse_args()
    season = b.CONFIG["season"]
    wake(tick=not a.undo)
    if a.undo:
        return undo(a.undo)
    week = a.week or b.get("/state/nfl")["week"]
    t0 = time.time()
    gaps, team_rows, chop_rows, worst, real = rebuild(a.league, week, season)
    fmt = lambda t: datetime.datetime.fromtimestamp(t).strftime("%a %H:%M")
    if not gaps:
        print(f"Week {week}: no gaps to fill ({len(real)} logged snapshots).")
        return
    for t1, t2, n in gaps:
        print(f"  {fmt(t1)} -> {fmt(t2)}: {n} snapshots")
    print(f"Week {week}: {len(gaps)} gaps, {len(team_rows) // max(1, len({r[4] for r in team_rows}))} snapshots, "
          f"largest mismatch with the next real snapshot {worst:.2f} pts ({time.time() - t0:.0f}s)")
    if a.dry_run:
        return
    res = insert(team_rows, chop_rows)
    UNDO_DIR.mkdir(exist_ok=True)
    path = UNDO_DIR / f"{a.league}-w{week}-{int(time.time())}.json"
    path.write_text(json.dumps({"league_id": a.league, "week": week, "season": season,
                                "ts": sorted({r[3] for r in team_rows})}))
    print(f"inserted {res['inserted']} rows; undo with: .venv/bin/python rebuild_chop.py --undo {path.relative_to(Path.cwd()) if path.is_relative_to(Path.cwd()) else path}")


if __name__ == "__main__":
    sys.exit(main())
