# Referee report on track v3 (V3a: 28 men, exactly one pawn, no check)
Labels: PROVED (argument, not in Lean), COMPUTED (own program, complete over what is stated), SAMPLED, NOT CHECKED. V0, L1 to L3, W1 to W5 and the region theorem with (H1), (H2) are taken from the earlier referee reports.

## Verdict on reachability: CONFIRMED WITH CORRECTIONS (no correction removes a position)
What is complete and what is not: graph, own-men step, schedules, final nodes are COMPUTED for every triple. The closing of the skeletons (definition point 5) was repeated only for a SAMPLE (83072 skeletons, 0 failures), so for the remaining skeletons the author's program stands alone.
## Verdict on the count: CONFIRMED (as a lower bound; by an independent sampling method, not by an exact recount). For the 770 triples that were counted when I took the list, the author has 4.6038e40, I find 6.312e40 +- 0.008e40 (SAMPLED): the bound is 0.729 of the true size, 220 standard deviations below it. Effect of the corrections on the number: none.

| point | verdict | how |
|---|---|---|
| (a) pawn step back | CONFIRMED | PROVED, own engine |
| (b) B+ | CONFIRMED with D empty. The author's form with filled squares D and "kept men" was NOT CHECKED; it is not needed | short proof, bp.cpp; my engine never fills squares by B+ and still settles every triple |
| (c) men at hand (point 6) | CONFIRMED | COMPUTED for all 5284 triples and both goals; closing SAMPLED |
| (d) schedules | CONFIRMED | COMPUTED, 1016 of 1016, 16 demands missing = the excluded ones |
| (e) final nodes, images | CONFIRMED | COMPUTED for all 8 files; every triple and every mirror image reaches (a1,a8,H) itself |

## Corrections and findings (none changes the set or the number)
1. **Node with locked men (text gap).** Point 4 demands empty squares E only outside F. First men may stand on locked squares or in a corner next to a king (a1 for a king on b1). They are still there after the closing. The report does not say that they must leave later; the engine does it (doors, freeAll). In my sample 11 percent of the closings leave such a man (9332 of 83072, 2001 different cases by triple, square and kinds).
   free.cpp: all 2001 cases are solved, some only after one step of a king or of the pawn (a white bishop on a8 behind a pawn on b7 can leave only after b7-b6). SAMPLED, not complete over all such cases.
2. **"R' holds at most 4 men" in B+ is not right as written**: the pair and up to 4 bishops of one square colour can be left (6 men). Harmless, because |R'| >= 16. The simple form is enough (section 2).
3. Own men in a corner next to their own king count as "at hand" in point 6, but they cannot be used until they are freed; the text does not mention it. With this counted as occupied the numbers of the definition are still sufficient (section 3).
4. "Other corner" (step 4 of the proof) is not needed.
5. **Old binaries.** label3, rank3, targets3 and mc3 in tracks/v3 were compiled at 17:24, before the last change of cnt3.cpp (17:32, rounding of the thresholds in point 6). They use a slightly larger set. Consequences: the "sampled size 1.42e41" belongs to that older set; the present V3a has 1.372e41 (section 7).
   One of the 84 games ends in a position that is not in V3a any more ("men at hand"; the old label3 says MEMBER, the frozen one says no). The label test should be repeated with the frozen program. The count is not affected.
6. The running cntalld uses the engine without the rule "men left behind". The report says that nothing changes, tested on nine triples. I compared both engines on 40000 random positions for each of the 5284 triples (the same positions): no difference. SAMPLED.
7. d2 at home: a man on c1 would be locked (b2, d2 occupied). In all 128 schedules with a home pawn on the d file c1 (c8) is empty at the end, so step 6 is right; the text does not say it.

## 1. Pawn step back (PROVED)
q arises from r by a single push x- to x. The square x is empty in r, no king is attacked in r and q, so the push is legal and undoes the step. A single push creates no en passant target; no double step is used anywhere on the path. The step back uses the turn of the pawn's side in backward play; both sides to move are available before and after it, because the good placements hold for both.
In every state my engine tests that the pawn attacks no king (also on its new square), that a king never steps on a guarded square, and that all squares that become visible behind x are known to be empty. A white pawn never passes a man: y is emptied first.

## 2. B+ (PROVED for D empty, finite check COMPUTED)
Claim: R' a linked union of windows of R without X, n <= |R'| - 8. Then all men can be brought into R'. Proof: order the windows, those of R' first, each linked with an earlier one. For the last window w_k outside R' let S be its strip against its parent. While a man stands on S, the first k - 1 windows hold at most |R'| - 9 men, so by the second part of (B) the parent gets the pair and at most 1 other man, or at most two bishops of one colour, and two only if all four of that colour are there, so none on S.
From such a content the window goes to w_k and comes back with fewer men on S (bp.cpp: 13 pairs, all contents, all strips, 56274 cases, 0 failures). Repeat until S is empty, then the next window. QED

## 3. Graph and own men (e.hpp, steps.hpp, gr.cpp, gr2.cpp, own.cpp, ownc.cpp, feas2.cpp, feas4.cpp)
The engine was written from the text of the report before the author's engine was read. It uses only: send a man out (D), take a man in (C), shrink R (section 2), park spare men on hidden squares. Start and end of a step: neighbours own men, all other men on R.
| file | nodes, author / mine | good triples of the author | of these with a path to (a1,a8,H) and to (h1,h8,H) | own-men step from every state of unknown neighbours |
|---|---|---|---|---|
| a | 7747 / 7747 | 1929 | 1929 | 1929 |
| b | 6993 / 6993 | 617 | 617 | 617 |
| c | 6406 / 6406 | 1170 | 1170 | 1170 |
| d | 7038 / 7038 | 1568 | 1568 | 1568 |
My engine connects more nodes than the author's (6462, 5716, 5222, 5741 in the first complete run); nothing of the author's list is missing. Unknown squares of my closed states lie inside the author's column in all 5284 cases (equal in 5114).
*Demands.* Every put is counted: slots for any own man, any Q R N, a reserve knight, a reserve queen or rook. Rule: at most 1 + nt reserve knights and 1 reserve Q or R at one time, reserve men go back before the step ends, one own man and a hostile Q or R stay on R as base pair. The own-men step fits into the numbers of point 6 for all 5284 triples (in 4 of file c a queen or rook stays on a neighbour square; each side has at least 3).
All paths fit for all 5284 triples and both goals, using also that each side has at least 12 men. In 19 triples (c2, kings on the east side, goal a1a8) the last spare man is needed: there the reserve knight and the sixth man are never out at the same time, and a knight on a neighbour square can be exchanged first (sw.cpp).
*Closing.* cl.cpp takes skeletons accepted by the author's skelTest (60 per triple, drawn by weight, every third triple of order.txt), closes them with my engine and compares the demands: 83072 of 83072 closed, demands never larger than allowed, start region and E as in the definition.

## 4. Schedules (ck3.py, cov.py: COMPUTED)
Own rules, start from the initial position. 1016 of 1016: every pawn move, capture, promotion and king step legal; every transfer of a promoted man checked for Q, R, N, B (Q, R, N for the pair of the home pawn) with all states of the tempo men; other promoted men count as queen plus knight; no king ever attacked. End: kings a1, a8, b1 N, a2 R, b2 B, b8 N, a7 R, b7 B (or the home pawn), rooks h1, h8, g1 and g8 empty; captures (x, 4 - x), 12 + x white men, base men and square colours right.
Coverage: 2864 demands, 16 missing: 16 men against 12 with 3 dark and 3 light bishops, as excluded in point 1. Exchange of colours: the wanted moves are a list and the other side toggles its knight (g1 f3 or g8 f6) when it has the move, so the exchanged list can start with White to move. PROVED.

## 5. Final nodes (final.cpp: COMPUTED)
For all 8 home squares my engine goes from the clean node (a1,a8,H) to the set-up of the schedules. The region then has 32 to 40 squares without g1, g8, lies in the L3 region C1 and holds all of its 16 to 22 start windows. Every final position of a schedule has free windows with at most 5 men and at most 3 possible bishops of a colour (ck3.txt).
NOT CHECKED again: the L3 region check itself (finreg.cpp; it is the program of the first referee with other blocked squares).
Mirror images: files e to h are images of a to d; the image of (h1,h8,H) is (a1,a8,H'), and all triples reach both corners. Images with exchanged colours: section 4.

## 6. Definition
memb3.hpp is my own reading of points 1 to 4, 6 and 7 with my own table of good placements; only the closing program of point 5 and the rounding of Need are the author's. Compared with member() and good() on 1.78 million random positions of 88 triples: 11510 positions passed material, checks, line lengths and room and were compared, 0 differences.
The text does not fix the set without the program (order of closings, first largest region, pair of windows, rounding); the author says so in his section 8, point 4.

## 7. Count
Own Monte Carlo (mc.cpp): 25 officers on random squares with random kinds, membership from section 6, "good placement" included. No groups, no formulas, all 5 conditions evaluated on the position.
| quantity (times 8) | author | own | ratio |
|---|---|---|---|
| the 770 triples counted so far, 300000 positions each | 4.6038e40 (lower bound) | 6.312e40 +- 0.008e40 | 0.729 |
| all 5284 triples, 40000 positions each | 1.4225e41 (older set, without "good placement") | 1.372e41 +- 0.003e41; without "good placement" 1.398e41 | |
Single triples: the ratio is between 0.42 and 0.91 for the 767 triples with at least 100 hits. The other three are the smallest; in two of them the first sample (30 and 35 hits) was not above the bound, so I drew 3 million positions for the 17 smallest: all ratios lie between 0.49 and 0.85. No triple is above its true size.
The loss of 27 percent is larger than in V2 (15 percent). It is a loss of the formulas, not of the set.
Factor 8 = side to move (2), colour of the pawn (2), left-right mirror image (2). The four sets of placements are disjoint: colour of the pawn, pawn on files a to d or e to h. PROVED. The numbers count positions WITH side to move.
The error analysis of the floating point sums was not derived again; the margin makes it irrelevant.

## 8. Search for an unreachable member
- hardgen.cpp: 3055 members from 150 random triples, the 20 most extreme for each of 7 criteria (few quiet moves, few of one side, few queens and rooks, hostile neighbours, many bishops and knights, pawn close to both kings): 140 positions, 111 different. pocket.cpp: backward search over quiet moves and pawn steps back: every component has at least 20000 positions (stopped there), no closed pocket. Evidence only.
- The author's 84 games: replayed with rules_own.py from the initial position, all legal, 84 different targets, 453 to 1216 plies; 83 targets are members.
- Games for my hard members with the author's builder: 23 of 60 reached (455 to 1139 plies), replayed with rules_own.py, legal, all 23 targets are members. The other 37 are failures of the search heuristic, no evidence either way.

## Not checked, limits
- Closing test only on a sample; exact recount of a triple not done.
- B+ with filled squares, bplus.cpp, pair2.cpp, keep3.cpp, resv.cpp, the author's graph with these tools.
- After the first complete graph I read eng3.hpp, cnt3.cpp, g1b.cpp; the later additions (men in corners, locked men, limits for reserve men) were written after that. No code is shared, except skelTest and the table files as input.
- My foreground tests ran several times next to my own background run.
- free.cpp (locked men) was run with at most 2 reserve knights and 2 reserve queens or rooks per side; its demands were not compared with point 6.
- "Park a spare man": that R holds a man who is not needed and fits the square is an argument (R holds at least 13 men there, at most 8 are needed, at most 4 bishops of a colour), not a program check.
- sched.py and sched3.py were on my screen before I wrote ck3.py; ck3.py shares no code with them.
- The own-men accounting was strengthened twice while I worked (first versions counted too little); the numbers above are from the last version. For paths, limits on reserve men were part of the test, not of the first graph.
- No formal proof.
