# fantasydash

A live dashboard for Chris's fantasy football leagues: three Sleeper guillotine
leagues (Paris in 1795v2, Degenerates, The Red Queen's League), two Sleeper dynasty
h2h leagues, one ESPN league and an eliminator.gg team tracked by hand.

Live at https://fantasydash.fly.dev (basic auth, any username, password = the
`BLOTTER_PASSWORD` Fly secret). Leaguemate views need no login:
`/l/1400335104223485952` (Paris), `/l/1389721132256473088` (Degenerates),
`/l/1389387283332874240` (Red Queen's).

## What's on the page
- Leagues where your roster is chopped (Sleeper's `settings.eliminated`) are left out
  entirely, including their leaguemate pages.
- **Guillotine cards**: live points, projected final, chop line and survival odds
  (Monte Carlo over remaining players). The drill-down shows the field with chop %,
  FAAB left, lineups, and in Degenerates each team's jail cards left (set by hand in
  `CONFIG["jail_cards"]`) with its projected final after its best bench swaps, capped
  at those cards. Paris also tracks the weekly high score ($10 a week, Weeks 1–15,
  `CONFIG["weekly_prize"]`); the block shows one line (leader and projected leader)
  until you click it open for the week-by-week winners, and the browser remembers it.
- **Spectating**: a guillotine league in `CONFIG["spectate_leagues"]` stays on the page
  after you're chopped, as a "spectating" card (chop favourite, field table, weekly high
  score), so the leaguemate page `/l/<id>`, the chart and the chop log keep running. Its
  players don't count in your Feed or Exposure. Paris is listed for the rest of 2026.
- **Head to head**: win %, plus the vs-median game and Max PF in the dynasty leagues.
  W-L records show beside you and your opponent on each row and beside every team in
  the drill-down's week scoreboard (Sleeper records include the median game).
  The drill-down's Standings table toggles (remembered per browser) between **now**
  (official, through last week), **live** (as if every game ended at the current score)
  and **projected** (as if projected finals hold): W-L, this week's result(s) (median leagues
  add a top-half win), PF, ▲/▼ moves, and a red line at the playoff cut (top 6 in all
  three leagues). Ties broken by PF; ESPN divisions aren't modelled. Live/projected only
  show through the last regular-season week. Click any matchup in the drill-down's
  week scoreboard (the underlined "▸ v") to open both teams' lineups under it, each
  with a collapsible bench. Your opponent's bench also shows under their lineup.
- **Feed**: ESPN play-by-play for your players, priced in each league's scoring;
  benched players optional. Only the newest 60 plays, from games in progress (a
  restart drops finished games' plays). Players are matched from play text by
  initial + surname + team, ignoring names in parentheses (defenders).
  "All plays" (checkbox, remembered per browser) shows every play from the games in
  progress (last ~150), with your players still tagged; each play shows the score after it and, above
  the play text, the down and distance before the snap (none on kickoffs and PATs).
  The leaguemate page has the same checkbox: its normal feed follows the picked team and
  its nearest rival, "all plays" shows everything with each starter's team named.
- **Exposure**: per player, how much each fantasy point matters across leagues.
- **Waivers** (main page only): optimal lineup, slot holes, field FAAB, free agents
  ranked by Δ to your lineup this week and over three weeks (bye-aware), rest-of-season
  ranks, demand from other teams, bids history and price tags.
- **Chart**: projected final, live points or chop % per team over the week, with a
  hover tooltip. **Sweat** (in chop % and sweat views) ranks who sweated the chop: chop %
  averaged over the week's football (drops in the field's remaining projected points,
  so overnight gaps count for nothing), weighted 2g toward the end of the week, so a
  steady 30% scores 30. Also live hours at 50%+, peak, and a season total. A week in
  progress shows sweat so far (its remaining football counts in the total). The
  **sweat** view plots each team's running sweat through the week, plus a season chart
  of running totals for every manager (dashed lines end at a team's chop week; checkboxes
  and all · alive · none pick who's shown).
  Each snapshot's chop % is rescaled over Sleeper's field for that week, and snapshots
  with no chop row carry the last one.

## Files
- `blotter.py` — everything: data fetching, simulation, Flask app and the page
  (inline HTML/JS in `PAGE`). Settings in the `CONFIG` dict near the top.
- `manual.json` — the eliminator.gg lineup; update weekly (`"week"`, eight starters,
  `"mult": 1.5` for FLEX and "unique" players). A banner shows when it's stale.
  `"eliminated": true` hides an entry (Chris was eliminated from eliminator.gg after Week 13).
- `rankings/` — rest-of-season projection exports (FanDuel Research), one source per
  filename prefix; gitignored, see `rankings/README.md`. Blended with Sleeper.
- `rebuild_chop.py` — fills gaps in a week's chart (the machine sleeps when nobody's
  looking) from ESPN play-by-play, pinned to the logged snapshots on either side (or to
  zeros before the first kickoff and Sleeper's official finals once the week is over, when
  the log starts late or stops early), and writes them to the Fly log. `.venv/bin/python rebuild_chop.py [--week N] [--dry-run]`;
  undo with `--undo rebuild_undo/<file>.json`. Needs flyctl logged in. Finished games'
  ESPN summaries are cached in `espn_cache/` (gitignored) and live fetches are spaced
  1.5 s apart, so dry run + real run + reruns cost ESPN one call per game.
- `waiver_board.py` — waiver board for a guillotine league (default Paris): FAAB, my
  drop costs, the chopped roster + free agents ranked by lineup gain over the next 3
  weeks with each rival's gain, recent won/lost bids.
  `PYTHONPATH=. .venv/bin/python waiver_board.py [--healthy "Name"] [--show "Name"]`.
- `title_odds.py` — rough title odds by simulating the rest of the season (chops +
  FAAB auctions). Script only: `.venv/bin/python title_odds.py [league_id ...]`.
- `espn.json` — ESPN cookies (gitignored, local only; on Fly they're secrets).
- `handoff/` — session notes; the newest file is the current state.

## Run locally
```
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
PORT=5050 .venv/bin/python blotter.py      # macOS AirPlay holds :5000
```
Without `espn.json` the ESPN league is skipped. The calibration log is
`blotter.sqlite` (local) or `/data/blotter.sqlite` on Fly.

## Deploy
```
git push
flyctl deploy --app fantasydash --ha=false
```
`flyctl deploy` ships the local tree, so files in `rankings/` (not in git) go too —
deploy from the machine that has them. Fly app `fantasydash`, region ewr, 3 GB volume
`blotter_data` at `/data`, auto-stop on. Secrets: `BLOTTER_PASSWORD`, `ESPN_S2`,
`SWID`, `ESPN_LEAGUES`. If flyctl says `no access token available`, run
`flyctl auth login`.

`.github/workflows/tick.yml` hits `/tick` during game windows (keeps the log going
without a viewer) and Tue/Wed nights with `?waivers=1` (pre-bid boards + bid sync).

## Weekly routine
1. After Monday night: `curl -u x:$BLOTTER_PASSWORD 'https://fantasydash.fly.dev/tick?waivers=1'`,
   then check the Waivers boards. Manual-chop leagues (Degenerates, Red Queen's) need
   `CONFIG["pending_chop"]` only if a chop is decided but not yet executed in Sleeper.
2. If the chart has holes (the GitHub cron is throttled and doesn't cover Wednesday,
   Thanksgiving or Friday games): `.venv/bin/python rebuild_chop.py`.
3. Optional: drop a fresh FanDuel ROS export in `rankings/` (delete the old one) and deploy.
4. Before Sunday: update `manual.json` with the eliminator lineup and deploy (no longer
   needed while the entry is `"eliminated": true`).
