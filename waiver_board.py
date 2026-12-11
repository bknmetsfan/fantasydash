"""
Waiver board for one guillotine league (default: Paris).

    PYTHONPATH=. .venv/bin/python waiver_board.py [--league LID] [--weeks 3] [--top 30]

Prints, for the upcoming week:
  - each live team's FAAB
  - my roster with each player's drop cost (lineup points lost over the window)
  - the pool (the newly chopped roster plus free agents) ranked by my lineup gain
    over the window, with every rival's gain beside it so you can see who else wants him
  - recent winning and losing bids for price points

Gain = best-ball optimal lineup with the player minus without, summed over the
window, using Sleeper weekly projections in the league's scoring. Byes and
long-term injuries count as 0. It is a guide: it ignores who you'd actually start.
"""
import argparse
from collections import defaultdict

import blotter as b

PARIS = "1400335104223485952"
POS = {"QB", "RB", "WR", "TE"}
OUT_NOW = {"Out", "IR", "PUP", "Sus", "Doubtful"}
OUT_LONG = {"IR", "PUP", "Sus"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--league", default=PARIS)
    ap.add_argument("--weeks", type=int, default=3)
    ap.add_argument("--top", type=int, default=30)
    ap.add_argument("--healthy", action="append", default=[],
                    help="treat this player's injury tag as stale (repeatable), e.g. --healthy 'Brock Bowers'")
    ap.add_argument("--show", action="append", default=[], help="always list this player in the pool (repeatable)")
    a = ap.parse_args()

    st = b.get("/state/nfl")
    season, week = st["season"], int(st["week"])
    lg = b.get(f"/league/{a.league}")
    sc, slots = lg["scoring_settings"], lg["roster_positions"]
    budget = lg["settings"].get("waiver_budget", 0)
    users = {u["user_id"]: u["display_name"] for u in b.get(f"/league/{a.league}/users")}
    rosters = b.get(f"/league/{a.league}/rosters")
    players = b.load_players()
    for pid, pl in players.items():
        if pl.get("name") in a.healthy:
            pl["inj"] = None
    me_user = next((u for u, n in users.items() if n == b.CONFIG.get("sleeper_username", "ChrisPL")), None)

    live = [r for r in rosters if not (r.get("settings") or {}).get("eliminated")]
    name = {r["roster_id"]: users.get(r["owner_id"], str(r["roster_id"])) for r in rosters}
    mine = next(r for r in live if r["owner_id"] == me_user or name[r["roster_id"]] == "ChrisPL")
    rostered = {p for r in rosters for p in (r.get("players") or [])}

    weeks = list(range(week, week + a.weeks))
    proj = {}                                   # (pid, week) -> pts
    byes = defaultdict(list)
    for w in weeks:
        rows = b.get(f"/{season}/{w}?season_type=regular&" + "&".join(f"position[]={p}" for p in POS),
                     base=b.PROJ_BASE)
        seen = set()
        for row in rows:
            pid = row["player_id"]
            seen.add(pid)
            inj = players.get(pid, {}).get("inj")
            pts = sum(v * sc.get(k, 0) for k, v in (row.get("stats") or {}).items() if k in sc)
            if not row.get("opponent"):
                byes[pid].append(w)
                pts = 0.0
            if inj in OUT_LONG or (w == week and inj in OUT_NOW):
                pts = 0.0
            proj[(pid, w)] = round(pts, 2)

    def total(ids):
        return sum(sum(proj.get((p, w), 0.0) for p in b.best_lineup(ids, slots, lambda p: proj.get((p, w), 0.0), players))
                   for w in weeks)

    def wk(ids, w):
        return sum(proj.get((p, w), 0.0) for p in b.best_lineup(ids, slots, lambda p: proj.get((p, w), 0.0), players))

    # Newly chopped roster: last week's 'chopped' transaction.
    chopped = set()
    for tx in b.get(f"/league/{a.league}/transactions/{week - 1}"):
        if tx.get("type") == "chopped":
            chopped |= set((tx.get("drops") or {}).keys())

    pool = [p for p in players
            if p not in rostered and players[p].get("pos") in POS
            and (p in chopped or players[p].get("name") in a.show or proj.get((p, week), 0) >= 6 or sum(proj.get((p, w), 0) for w in weeks) >= 20)]

    base = {r["roster_id"]: total(r.get("players") or []) for r in live}
    base_wk = {r["roster_id"]: wk(r.get("players") or [], week) for r in live}
    rivals = [r for r in live if r is not mine]

    print(f"Week {week} · window weeks {weeks[0]}-{weeks[-1]} · {len(live)} alive")
    print("FAAB: " + " · ".join(f"{name[r['roster_id']]} ${budget - (r['settings'].get('waiver_budget_used') or 0)}"
                                 for r in sorted(live, key=lambda r: r['settings'].get('waiver_budget_used') or 0)))
    print("Proj this week (optimal): " + " · ".join(f"{name[r['roster_id']]} {base_wk[r['roster_id']]:.1f}"
                                                   for r in sorted(live, key=lambda r: -base_wk[r['roster_id']])))

    my_ids = mine.get("players") or []
    print(f"\nMy roster · drop cost = window points lost ({weeks[0]}-{weeks[-1]}), this week in ()")
    for p in sorted(my_ids, key=lambda p: -sum(proj.get((p, w), 0) for w in weeks)):
        rest = [x for x in my_ids if x != p]
        cost = base[mine["roster_id"]] - total(rest)
        cwk = base_wk[mine["roster_id"]] - wk(rest, week)
        pl = players.get(p, {})
        print(f"  {pl.get('name', p):24s} {pl.get('pos', ''):3s} {pl.get('team', ''):4s} "
              f"proj {'/'.join(f'{proj.get((p, w), 0):.1f}' for w in weeks):18s} drop cost {cost:5.1f} ({cwk:4.1f})"
              f"{'  ' + pl['inj'] if pl.get('inj') else ''}{'  bye ' + ','.join(map(str, byes[p])) if byes.get(p) else ''}")

    rows = []
    for p in pool:
        g = {r["roster_id"]: total((r.get("players") or []) + [p]) - base[r["roster_id"]] for r in live}
        gw = wk(my_ids + [p], week) - base_wk[mine["roster_id"]]
        rows.append((g[mine["roster_id"]], gw, p, g))
    rows.sort(key=lambda t: (-t[0], -t[1]))
    print(f"\nPool · my gain over the window (this week) · rivals' window gains · * = just chopped")
    print(f"  {'player':26s} {'pos':3s} {'team':4s} {'proj ' + '/'.join(str(w) for w in weeks):20s} {'me':>11s}  "
          + "  ".join(f"{name[r['roster_id']][:9]:>9s}" for r in rivals))
    for g_me, gw, p, g in [r for i, r in enumerate(rows) if i < a.top or players[r[2]].get("name") in a.show]:
        pl = players.get(p, {})
        flag = "*" if p in chopped else " "
        print(f" {flag}{pl.get('name', p)[:26]:26s} {pl.get('pos', ''):3s} {pl.get('team', ''):4s} "
              f"{'/'.join(f'{proj.get((p, w), 0):.1f}' for w in weeks):20s} {g_me:5.1f} ({gw:4.1f})  "
              + "  ".join(f"{g[r['roster_id']]:9.1f}" for r in rivals)
              + (f"  {pl['inj']}" if pl.get('inj') else "") + (f"  bye {','.join(map(str, byes[p]))}" if byes.get(p) else ""))

    print("\nRecent bids (won / lost):")
    for w in range(max(1, week - 3), week):
        for tx in b.get(f"/league/{a.league}/transactions/{w}"):
            if tx.get("type") != "waiver" or not (tx.get("adds") or {}):
                continue
            pid, rid = next(iter(tx["adds"].items()))
            bid = (tx.get("settings") or {}).get("waiver_bid")
            print(f"  wk{w} {'WON ' if tx['status'] == 'complete' else 'lost'} ${bid:<4} "
                  f"{players.get(pid, {}).get('name', pid):24s} {name.get(rid, rid)}")


if __name__ == "__main__":
    main()
