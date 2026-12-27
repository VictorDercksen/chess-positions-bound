# Referee report on Theorem V0 (tracks/lower/REPORT.md, sections 1 to 5)
**Verdict: CONFIRMED WITH CORRECTIONS.** The number 1533754377168372960248069446605339072 stands. The set V0 is well defined, the count is exact, and every step of the proof holds after the corrections below. None of them changes V0 or the count. V1 was not looked at.

## Corrections needed in the text or the programs
1. **Step 2, "rook or queen" on h1 / h8: it must be a rook.** (a) Step 3 needs rooks there. (b) A hostile queen on h8 attacks a1 along the diagonal as soon as b2 is opened (same for h1, a8, b7). Always possible: each side has two rooks, at most one is the old tempo man, and the other one is free or can be exchanged out.
2. **L4, shield (exch2.hpp): gap in the author's check.** The program accepts any single square as shield square. It does not ask whether an own man that can stand on that square colour is left. Bad case: b2 with tempo men on h1, h8. The program treats h8 as a blocked end of the line and so relies on a shield, and all squares c3 to g7 are dark. With 12 white men the only spare white men can be three light-squared bishops. Repair: with a ROOK on h8 / g8 the diagonal needs no shield, only squares free of hostile men (same for b7). For a2 / a7 a shield is needed (hostile rook or queen on the other end of the a-file). exch.py checks that it exists for each class of spare man (dark bishop, light bishop, Q/R/N). All 1008 cases pass.
3. **L4, shield square outside C1.** For a2 / a7 with tempo pairs (a2,b7), (b2,a7), (b2,b7) all of a3 to a6 is reserved or in S, so L3 does not put a shield there. An extra step (shield man walks from C1 to S and back) is needed. Checked for all kinds.
4. **Step 3, numbers.** "At least 3 are free, not on a wrong square colour" is not enough as written: up to 3 can be bishops of the wrong colour. Correct: a side has at least 11 men besides the king, 1 tempo man, at most 6 next to the kings, so at least 4 free; at most 3 have the wrong colour; so one fits and at least 3 more are left for the shield. Hostile men next to a king should be replaced first.
5. **Section 4, games.** 7 of the author's 243 distinct games in games_v0_11.txt and games_v0_12.txt (6 + 1) end outside V0: both windows hold more than 5 men. The likely cause is an earlier definition with a third window (W3 is still in v0test.py; member() now tests two). The games are legal, but they are not games for members of V0. "148 of 150" is the result after retries (first run 138).
6. Cosmetic: gc6b.txt is closed downwards, so it lacks 2 triples that pass (mask 280: 0,2,4; mask 394: 2,1,3). On the safe side.

## 1. Definition
Unambiguous (own reading and three own implementations agree with the count). By argument: all neighbours of each king are occupied by men that do not attack it, so only knights on b3, c2 / b6, c7 could, and these are excluded. By program (samp.cpp): 17901 random members, none with an attacked king.
## 2. Count
mycount.cpp: exact integers, direct summation over the 16 special squares (state = missing base men, bishops, totals), then the window contents, then a closed formula for the free squares. The tempo condition is a flag, not inclusion and exclusion. Result **1533754377168372960248069446605339072, identical**. Own Monte Carlo (uniform in class F with kings on a1, a8; 1.2e8 samples in two runs): 1.541e36 +- 0.013e36 and 1.492e36 +- 0.028e36.
## 3. Logic (by argument)
- L1 correct for the rules in Rules.lean (no rights, no en passant target, no king attacked).
- L2 correct: the four tempo states with the right side to move form a 4-cycle; the parity changes by a triangle of a queen or rook. The final positions have such a man free, so both sides to move are reached. Tempo squares are used by nobody else, so a tempo man always has its empty square.
- L3 correct: the split over strip and overlap plus two majorities on the same set of completions. Distinguishable men are the stronger case. When a parking square stays empty, only bishops of the other colour are left, so no extra table condition is needed.
- Step 4: per side at least 2 dark and 2 light promotions, at most 2 promoted bishops per colour, base men original; x = nw - 12 covers 12 to 16.
## 4. Computed parts, re-implemented
- mywin.cpp: window table, all 226 masks up to reflection (complete, not a sample), 101474 contents. Agrees with gc6b.txt except item 6. comp5.txt: identical for masks with at most 4 blocked squares; free window with at most 5 men, at most 3 + 3 bishops: always connected.
- region.cpp: window system and parking order for the 9 tempo pairs (20 men) and for h1, h8 (18 men): all pass, C1 = 42 to 50 squares, f1-h4 and f5-h8 are start windows in all 9.
- exch.py: order for the men on S, L4, common room for step 2, start windows of the 5 final positions: all pass.
- small.cpp: exact search, 6 men on 4x4 (4 multisets) and 5x4 (1 multiset): one component.
- ck_sched.py: the five schedules with own move generator. 520 transfers, each promoted man checked for all four kinds in all four tempo states, other promoted men counted as queen plus knight. This is enough for all assignments: occupied squares do not depend on kinds, and attacks of Q + N contain those of every kind. Captures (x, 4-x), all pawn takes pawn; men (12+x, 16-x); square colours kept.
## 5. Explicit games
games.py (own builder on the author's schedules, own rules rules_own.py with perft 20, 400, 8902; 48, 2039; 14, 191, 2812; 6, 264). 250 of 250 random members and 240 of 240 hard members (queen and rooks all next to kings, 8 bishops, crowded west side) reached, 478 distinct targets, about 490 plies. replay.py replays each from the initial position and tests membership in V0. One hard member needed a change of the builder. The author's 273 games replay legally.
## Not checked, limits
- No formal proof. The argument parts were read, not verified by machine.
- Independence: my first versions of all programs were written before I read the author's. After reading rl.hpp I took over its search heuristics in region.cpp (which window to drop, sweep orders, parking from a neighbour window). The conditions are tested by my own code.
- The schedules themselves are the author's; only checked, not rebuilt.
- The remark "35 percent of all legal positions" was not checked.
- A few short checks ran while my count or window table was still running (against the rule of one process at a time).
