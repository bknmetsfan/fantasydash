import json, datetime, requests
from xml.sax.saxutils import escape as E
J = json.load(open("brush.json")); R = {(x["rid"], x["week"]): x for x in J["res"]}
m = {str(x["roster_id"]): x for x in requests.get("https://api.sleeper.app/v1/league/1400335104223485952/matchups/12", timeout=30).json()}["17"]
print("Hubbard wk12:", sorted(((v, p) for p, v in m["players_points"].items() if p in m["starters"]), reverse=True)[:2])
dt = datetime.datetime.fromtimestamp
clock = lambda t: dt(t).strftime("%a %-I:%M %p")
INK, MUTE, GRID, SURV, CHOP = "#191919", "#666666", "#e6e6e6", "#257de0", "#f47230"
ROWS = [("2", [(6, "Cousins, +5.8 in the last 2 min"), (5, "Nacua, 28.6 in the 2nd half")]),
        ("4", [(13, "Dak around 10:20"), (7, "Dak, 23.3 on Monday"), (15, "Dak +27.5, Bowers +20")]),
        ("17", [(12, "Hubbard, 44 on Monday"), (15, "Walker +24.8, Jefferson +15.3")])]
PW, PH, GX, GY, MX, TOP = 470, 236, 44, 84, 50, 140
W, HT = MX * 2 + 3 * PW + 2 * GX, TOP + 3 * (PH + GY) + 30
o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{HT}" viewBox="0 0 {W} {HT}" font-family="Helvetica, Arial, sans-serif"><rect width="{W}" height="{HT}" fill="#ffffff"/>']
T = lambda x, y, s, size=15, fill=INK, w="normal", a="start": o.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{fill}" font-weight="{w}" text-anchor="{a}">{E(s)}</text>')
T(MX, 50, "Brushes with the axe", 32, w="bold")
T(MX, 80, "Paris final three: the weeks each team came closest to being chopped. Live chop % through the week.", 17, MUTE)
o.append(f'<line x1="{MX}" x2="{MX+30}" y1="106" y2="106" stroke="{SURV}" stroke-width="4" stroke-linecap="round"/>'); T(MX + 40, 112, "Survivor", 16)
o.append(f'<line x1="{MX+130}" x2="{MX+160}" y1="106" y2="106" stroke="{CHOP}" stroke-width="4" stroke-linecap="round"/>'); T(MX + 170, 112, "Team that got chopped", 16)
for ri, (rid, ps) in enumerate(ROWS):
    for ci, (wk, note) in enumerate(ps):
        x0, y0 = MX + ci * (PW + GX), TOP + ri * (PH + GY) + 58
        r = R[(rid, wk)]; S = J["data"][str(wk)]["S"]; vic = J["out"][str(wk)]
        a = [p for p in S[rid] if p[3] is not None]; b = [p for p in S[vic] if p[3] is not None]
        go = min(p[0] for q in S.values() for p in q if (p[1] or 0) > 0) - 1
        a, b = [p for p in a if p[0] >= go], [p for p in b if p[0] >= go]
        ts = sorted({p[0] for p in a} | {p[0] for p in b}); ix = {t: i for i, t in enumerate(ts)}
        L, Rr = x0 + 40, x0 + PW - 6
        X = lambda t: L + ix[t] / (len(ts) - 1) * (Rr - L); Y = lambda v: y0 + (1 - v / 100) * (PH - 34)
        T(x0, y0 - 40, f'{J["who"][rid]}, Week {wk}: beat {r["victim"]} by {r["margin"]:.2f}', 18, w="bold")
        for v in (0, 25, 50, 75, 100):
            o.append(f'<line x1="{L}" x2="{Rr}" y1="{Y(v):.1f}" y2="{Y(v):.1f}" stroke="{GRID}" stroke-width="1"/>')
            if v % 50 == 0: T(L - 7, Y(v) + 5, f"{v}%", 13, MUTE, a="end")
        days = []
        for t in ts:
            d = (dt(t) - datetime.timedelta(hours=5)).strftime("%a")
            if not days or d != days[-1][0]: days.append((d, X(t)))
        for n, (d, x) in enumerate(days):
            if n: o.append(f'<line x1="{x:.1f}" x2="{x:.1f}" y1="{Y(100):.1f}" y2="{Y(0):.1f}" stroke="{GRID}" stroke-width="1"/>')
            if n == len(days) - 1 or days[n + 1][1] - x > 32: T(x + 2, Y(0) + 20, d, 13, MUTE)
        for s, c in ((b, CHOP), (a, SURV)):
            o.append(f'<polyline fill="none" stroke="{c}" stroke-width="2.5" stroke-linejoin="round" stroke-linecap="round" points="{" ".join(f"{X(p[0]):.1f},{Y(p[3]):.1f}" for p in s)}"/>')
        k = max(a, key=lambda p: p[3] * J["data"][str(wk)]["played"][str(p[0])])
        if wk == 13: k = max((p for p in a if p[0] <= datetime.datetime(2026, 12, 7, 22, 15).timestamp()), key=lambda p: p[0])
        px, py = X(k[0]), Y(k[3]); lab = f"{k[3]:.0f}%, {clock(k[0])}"
        o.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="6" fill="{SURV}" stroke="#fff" stroke-width="2"/>')
        T(x0, y0 - 18, (f"Peak {k[3]:.0f}%, {clock(k[0])}" if wk != 13 else "Trailing Mon 10:12 PM") + ". Saved by " + note, 15, MUTE)
        print(J["who"][rid], wk, lab, r["margin"], days, len(ts))
o.append("</svg>")
open("brushes.svg", "w").write("\n".join(o))
