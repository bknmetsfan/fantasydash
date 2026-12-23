import requests, datetime, json
from concurrent.futures import ThreadPoolExecutor
L = "1400335104223485952"; U = f"https://fantasydash.fly.dev/api/history/{L}"; A = f"https://api.sleeper.app/v1/league/{L}"
g = lambda u, **k: requests.get(u, timeout=50, **k).json()
f = lambda t: datetime.datetime.fromtimestamp(t).strftime("%a %H:%M")
users = {u["user_id"]: u["display_name"] for u in g(A + "/users")}
ros = g(A + "/rosters"); who = {str(r["roster_id"]): users.get(r["owner_id"]) for r in ros}
out_wk = {r["settings"]["eliminated"]: str(r["roster_id"]) for r in ros if r["settings"].get("eliminated")}
with ThreadPoolExecutor(3) as ex:
    H = dict(zip(range(1, 16), ex.map(lambda w: g(U, params={"week": w}), range(1, 16))))
    M = dict(zip(range(1, 16), ex.map(lambda w: {str(m["roster_id"]): m["points"] for m in g(f"{A}/matchups/{w}")}, range(1, 16))))
res, data = [], {}
for w, d in H.items():
    S = {str(t["rid"]): t["series"] for t in d["teams"]}
    ts = sorted({p[0] for s in S.values() for p in s})
    left = {}
    cur = {}
    idx = {r: {p[0]: p for p in s} for r, s in S.items()}
    for t in ts:
        for r in idx:
            if t in idx[r]: cur[r] = idx[r][t]
        left[t] = sum(max(0, (p[2] or 0) - (p[1] or 0)) for r, p in cur.items() if M[w].get(r) is not None)
    top = max(left.values()); lo = top; pl = {}
    for t in ts: lo = min(lo, left[t]); pl[t] = 1 - lo / top
    data[w] = {"played": pl, "S": S}
    vic = out_wk[w]; alive = [r for r in M[w] if M[w][r]]
    for r in ("2", "4", "17"):
        c = [(p[3] * pl[p[0]], p) for p in S[r] if p[3] is not None]
        sc, p = max(c); pk = max(p[3] for _, p in c)
        margin = M[w][r] - M[w][vic]; rank = sorted(alive, key=lambda x: M[w][x]).index(r) + 1
        res.append(dict(team=who[r], rid=r, week=w, score=round(sc, 1), chop=p[3], at=f(p[0]), t=p[0], played=round(100 * pl[p[0]]), peak=pk, margin=round(margin, 2), rank=rank, n=len(alive), pts=M[w][r], victim=who[vic], vpts=M[w][vic]))
for r in ("2", "4", "17"):
    print("==", who[r])
    for x in sorted((x for x in res if x["rid"] == r), key=lambda x: -x["score"])[:5]:
        print(f"  wk{x['week']:2d} score {x['score']:5.1f} chop {x['chop']}% at {x['at']} ({x['played']}% played) peak {x['peak']}% | finished {x['pts']} v {x['victim']} {x['vpts']}: survived by {x['margin']} ({x['rank']} lowest of {x['n']})")
    print("  closest by margin:", sorted((x["margin"], x["week"], x["victim"]) for x in res if x["rid"] == r)[:4])
bad = [(w, who[out_wk[w]], who[min((r for r in M[w] if M[w][r]), key=M[w].get)]) for w in M if out_wk[w] != min((r for r in M[w] if M[w][r]), key=M[w].get)]
print("weeks where the chopped team wasn't the lowest score:", bad)
json.dump({"res": res, "data": {w: {"played": {str(k): v for k, v in d["played"].items()}, "S": d["S"]} for w, d in data.items()}, "who": who, "out": out_wk}, open("brush.json", "w"))
