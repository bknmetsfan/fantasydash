import itertools, numpy as np, blotter as b
L, S = "1400335104223485952", b.CONFIG["season"]
P = b.load_players(); nm = lambda p: P[p]["name"]
users = {u["user_id"]: u["display_name"] for u in b.get(f"/league/{L}/users")}
lg = b.get(f"/league/{L}"); sc, slots = lg["scoring_settings"], lg["roster_positions"]
ros = b.get(f"/league/{L}/rosters")
T = {users[r["owner_id"]]: list(r["players"]) for r in ros if r.get("players")}
faab = {users[r["owner_id"]]: 1000 - r["settings"]["waiver_budget_used"] for r in ros if r.get("players")}
qs = "&".join(f"position[]={p}" for p in ("QB", "RB", "WR", "TE"))
raw = {16: b.load_projections(S, 16, P)}
raw[17] = {r["player_id"]: (r.get("stats") or {}) for r in b.get(f"/{S}/17?season_type=regular&{qs}", base=b.PROJ_BASE)}
for p in list(raw[17]):
    if P.get(p, {}).get("inj") in ("IR", "PUP", "Sus"): raw[17][p] = {}
V = {w: {p: b.proj_pts(p, raw[w], sc) or 0.0 for p in P if P[p]["pos"] in ("QB", "RB", "WR", "TE")} for w in raw}
lu = lambda ids, w: b.best_lineup(ids, slots, lambda p: V[w].get(p, 0.0), P)
tot = lambda ids, w: sum(V[w].get(p, 0.0) for p in lu(ids, w))
print("payouts 425/225/100; week 16 / 17 best lineups:", {t: (round(tot(T[t], 16), 1), round(tot(T[t], 17), 1), f"${faab[t]}") for t in T})
owned = {p for t in T.values() for p in t}
fa = sorted((p for p in V[17] if p not in owned), key=lambda p: -V[17][p])[:40]
fa16 = sorted((p for p in V[16] if p not in owned), key=lambda p: -V[16][p])[:40]
for t in T: print("best free agent this week for", t, max((round(tot(T[t] + [p], 16) - tot(T[t], 16), 1), nm(p)) for p in fa16))
def final_rosters(a, c, out, rng, waivers=True):
    R = {a: list(T[a]), c: list(T[c])}
    if not waivers: return R
    money = {a: faab[a], c: faab[c]}; pool = set(T[out]) | set(fa)
    for _ in range(10):                      # each round: best remaining add; richer team outbids by $1
        gains = {t: max(((tot(R[t] + [p], 17) - tot(R[t], 17), p) for p in pool)) for t in R}
        want = [t for t in R if gains[t][0] > 0.3]
        if not want: break
        if len(want) == 2 and gains[a][1] == gains[c][1]:
            w = max(want, key=lambda t: (money[t], rng.random()))
        else: w = max(want, key=lambda t: gains[t][0])
        lose = next(t for t in R if t != w)
        cost = min(money[w], money[lose] + 1) if lose in want else 0
        R[w].append(gains[w][1]); pool.discard(gains[w][1]); money[w] -= cost
    return R
SD, CUT = None, 1.0
def draws(ids, w, cv, n, rng):
    x = np.zeros(n)
    for p in lu(ids, w):
        m = V[w].get(p, 0.0)
        if m > 0: k = 1 / cv[P[p]["pos"]] ** 2; x += rng.gamma(k, m / k, n)
    if SD:                                   # shrink around the mean to the measured team spread
        mu = tot(ids, w); z = (x - mu) / x.std(); x = (145 + (mu - 145) * CUT if mu > 145 else mu) + z * SD
    return x
def run(cv, waivers=True, n=200000, seed=7, show=False):
    rng = np.random.default_rng(seed); names = list(T)
    sc16 = np.array([draws(T[t], 16, cv, n, rng) for t in names]); third = sc16.argmin(0)
    f = {t: [0.0, 0.0, 0.0] for t in names}
    for k, out in enumerate(names):
        p3 = float((third == k).mean()); f[out][2] += p3
        a, c = [t for t in names if t != out]; wins = 0; reps = 8
        for r in range(reps):
            R = final_rosters(a, c, out, rng, waivers)
            wins += float((draws(R[a], 17, cv, 30000, rng) > draws(R[c], 17, cv, 30000, rng)).mean()) / reps
        f[a][0] += p3 * wins; f[c][1] += p3 * wins; f[c][0] += p3 * (1 - wins); f[a][1] += p3 * (1 - wins)
        if show: print(f"  if {out} is chopped ({p3:.0%}): {a} {wins:.0%} v {c} {1-wins:.0%} | wk17 proj {tot(R[a],17):.1f} v {tot(R[c],17):.1f} | adds {a}: {[nm(p) for p in R[a] if p not in T[a]]} {c}: {[nm(p) for p in R[c] if p not in T[c]]}")
    return f
EMP = {"QB": .43, "RB": .51, "WR": .58, "TE": .58}
team_sd = lambda cv, t: np.sqrt(sum((cv[P[p]["pos"]] * V[16][p]) ** 2 for p in lu(T[t], 16)))
print("team SD measured-CV", {t: round(team_sd(EMP, t), 1) for t in T}, "default", {t: round(team_sd(b.CV, t), 1) for t in T})
for tag, sd, cut in (("MAIN SD 25", 25, 1.0), ("STRESS SD 25, totals above 145 cut 35%", 25, 0.65)):
    SD, CUT = sd, cut
    print("\n" + tag); f = run(b.CV, True, show=cut == 1.0)
    for t, (p1, p2, p3) in sorted(f.items(), key=lambda kv: -kv[1][0]):
        print(f"  {t:11s} 1st {p1:.1%} 2nd {p2:.1%} 3rd {p3:.1%}  EV ${425*p1+225*p2+100*p3:.0f}")
print("bye/zero wk17:", {t: [nm(p) for p in T[t] if V[17].get(p, 0) == 0] for t in T})
