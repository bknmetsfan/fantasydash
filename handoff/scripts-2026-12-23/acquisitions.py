import datetime, json, blotter as b
L = "1400335104223485952"
f = lambda ms: datetime.datetime.fromtimestamp(ms/1000).strftime("%a %m-%d %H:%M")
P = b.load_players(); nm = lambda p: P.get(p, {}).get("name", p)
users = {u["user_id"]: u["display_name"] for u in b.get(f"/league/{L}/users")}
R = {r["roster_id"]: r for r in b.get(f"/league/{L}/rosters")}
who = {k: users.get(r["owner_id"]) for k, r in R.items()}
lg = b.get(f"/league/{L}"); sc, slots = lg["scoring_settings"], lg["roster_positions"]
txs = []
for w in range(1, 18):
    for t in b.get(f"/league/{L}/transactions/{w}") or []:
        if t["status"] == "complete": t["_leg"] = w; txs.append(t)
txs.sort(key=lambda t: t["status_updated"])
print("leg date ranges:")
for w in range(1, 17):
    for ty in ("chopped", "waiver", "free_agent"):
        q = [t["status_updated"] for t in txs if t["_leg"] == w and t["type"] == ty]
        if q and w >= 13: print(" ", w, ty, len(q), f(min(q)), "->", f(max(q)))
picks = {p["player_id"]: p for p in b.get(f"/draft/1400335105121067008/picks")}
season = b.CONFIG["season"]
proj = b.load_projections(season, 16, P)
alive = [k for k, r in R.items() if r.get("players")]
mu = {m["roster_id"]: m for m in b.get(f"/league/{L}/matchups/16")}
for rid in sorted(alive, key=lambda r: -sum(b.proj_pts(p, proj, sc) or 0 for p in b.best_lineup(R[r]["players"], slots, lambda p: b.proj_pts(p, proj, sc) or 0, P))):
    val = lambda p: b.proj_pts(p, proj, sc) or 0
    best = b.best_lineup_slots(R[rid]["players"], slots, val, P)
    print(f"\n== {who[rid]}  FAAB left {1000 - R[rid]['settings'].get('waiver_budget_used', 0)}  best {sum(val(p) for _, p in best if p):.1f}  pts so far {mu[rid]['points']}")
    setl = [p for p in mu[rid]["starters"] if p != "0"]
    print("   set lineup proj", round(sum(val(p) for p in setl), 1), "| set not best:", [nm(p) for p in setl if p not in [x for _, x in best]], "| best not set:", [nm(p) for _, p in best if p and p not in setl])
    for sl, p in best + [("BN", p) for p in sorted(R[rid]["players"], key=lambda p: -val(p)) if p not in [x for _, x in best]]:
        last = next((t for t in reversed(txs) if (t.get("adds") or {}).get(p) == rid), None)
        if last:
            how = {"waiver": f"${(last.get('settings') or {}).get('waiver_bid')}", "free_agent": "FA $0", "trade": "TRADE"}.get(last["type"], last["type"]) + f" leg {last['_leg']} {f(last['status_updated'])}"
            if last["type"] == "trade": how += " " + json.dumps({"adds": {nm(k): who[v] for k, v in last["adds"].items()}, "faab": last.get("waiver_budget"), "picks": last.get("draft_picks")})
        else:
            pk = picks.get(p); how = f"DRAFT R{pk['round']} #{pk['pick_no']} by {who.get(pk['roster_id'])}" if pk else "??"
        pk = picks.get(p)
        print(f"  {sl:11s} {nm(p):24s} {P[p]['pos']:3s} {P[p]['team']:4s} {val(p):5.1f} {P[p].get('inj') or '':12s} {how}")
print("\nWEEKLY")
prize = b.weekly_prize(L, 16, [{"name": "x", "pts": 0, "proj": 0}])
for w in prize["weeks"]: print(w["week"], w["name"], w["pts"], "+", w["margin"])
for t in prize["tally"]: print(t["name"], t["wins"], t["won"], t["weeks"])
print("sum", sum(t["won"] for t in prize["tally"]), "LAST_WEEK", b.LAST_WEEK)
