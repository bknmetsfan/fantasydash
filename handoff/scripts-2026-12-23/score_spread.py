import numpy as np, blotter as b
L = "1400335104223485952"; P = b.load_players(); lg = b.get(f"/league/{L}"); sc, slots = lg["scoring_settings"], lg["roster_positions"]
qs = "&".join(f"position[]={p}" for p in ("QB", "RB", "WR", "TE"))
rng = np.random.default_rng(3); rows = []; lines = []; skipped = 0
for w in range(1, 16):
    pr = {r["player_id"]: r.get("stats") or {} for r in b.get(f"/2026/{w}?season_type=regular&{qs}", base=b.PROJ_BASE)}
    st = {r["player_id"]: r.get("stats") or {} for r in b.get(f"/2026/{w}?season_type=regular&{qs}", base="https://api.sleeper.com/stats/nfl")}
    wk = {}
    for p, s in pr.items():
        pos = P.get(p, {}).get("pos"); x = b.proj_pts(p, pr, sc) or 0
        if pos not in ("QB", "RB", "WR", "TE") or x < 8: continue
        a = st.get(p) or {}
        if not a.get("gp"): skipped += 1; continue         # inactive: a manager would have swapped him
        y = b.proj_pts(p, st, sc) or 0; rows.append((pos, x, y, w)); wk[p] = (pos, x, y)
    for lo, hi in ((110, 125), (140, 155), (155, 175)):
        got = 0
        by = {q: sorted((p for p in wk if wk[p][0] == q), key=lambda p: -wk[p][1])[:n] for q, n in (("QB", 16), ("RB", 26), ("WR", 32), ("TE", 12))}
        for _ in range(60000):
            if got >= 400: break
            t = list(rng.choice(by["QB"], 2, False)) + list(rng.choice(by["RB"], 2, False)) + list(rng.choice(by["WR"], 2, False)) + [rng.choice(by["TE"])]
            fl = rng.choice(by["RB"] + by["WR"])
            if fl in t: continue
            t.append(fl); x = sum(wk[p][1] for p in t)
            if lo <= x < hi: lines.append((lo, w, x, sum(wk[p][2] for p in t))); got += 1
print("inactive skipped", skipped, "player-weeks", len(rows))
print("PLAYERS by projection tier")
for pos in ("QB", "RB", "WR", "TE"):
    for lo, hi in ((8, 12), (12, 16), (16, 20), (20, 40)):
        q = np.array([(x, y) for o, x, y, _ in rows if o == pos and lo <= x < hi])
        if len(q) < 15: continue
        d = q[:,1] - q[:,0]; print(f"  {pos} {lo}-{hi}: n {len(q)} proj {q[:,0].mean():.1f} actual {q[:,1].mean():.1f} bias {d.mean():+.2f} (se {d.std()/len(q)**.5:.2f}) SD {d.std():.1f} CV {d.std()/q[:,0].mean():.2f}")
print("RANDOM LINEUPS")
A = np.array(lines)
for lo in (110, 140, 155):
    q = A[A[:,0] == lo]
    if not len(q): print(lo, "none"); continue
    d = q[:,3] - q[:,2]; wm = np.array([d[q[:,1] == w].mean() for w in np.unique(q[:,1])])
    print(f"  proj {lo}+: n {len(q)} over {len(wm)} weeks, proj {q[:,2].mean():.1f} actual {q[:,3].mean():.1f} bias {d.mean():+.1f} (se by week {wm.std(ddof=1)/len(wm)**.5:.1f}) SD {d.std():.1f}  within-week SD {np.sqrt(np.mean([d[q[:,1]==w].var() for w in np.unique(q[:,1])])):.1f}")
