# Referee report on Theorem V1 (tracks/lower/REPORT.md, section 6)
**Verdict: CONFIRMED WITH CORRECTIONS.** At least 1.0578e40 positions are reachable. The integer 10578061751927670000000000000000000000000 is a valid lower bound for |V1|. One step of the proof (phase F) is missing in the text; I closed it with a computation of my own. No correction changes V1 or the number. No unreachable member was found.
Labels: PROVED (by argument, not in Lean), COMPUTED (own program), NOT CHECKED.

## Corrections
1. **Phase F, gap: "(a1, a8) up to symmetry" is not enough.** The graph of quiet moves has the 8 symmetries and the colour exchange, the initial position does not. Section 3 gives a game only for white king a1, black king a8. The walk plan can end with other corners (white h1, black h8; white a8, black a1; ...). Repair: let one king walk from a1 to h1 while the other stays on a8. This connects the ordered corner pairs (a1,a8) and (h1,a8); with its reversal and its images under symmetry all 8 ordered pairs of corners on a common side are connected (example: (a1,a8), (h1,a8), (h1,a1)). COMPUTED (plan.cpp, "round" in plan.log): all 7 steps, the tempo links, the link with the tempo pair h1/g1, h8/g8 and all exchanges at both ends pass. Effect on the number: none.
2. **6.1 is not a complete definition without the program.** The text does not describe the format of classV1.txt: order of the lines (E, NE, N, NW, W, SW, S, SE), second column of a row (index of the tempo line, counted from 0), codes in acc (Q 1, R 2, N 8). It does not say that BOTH sides must have a tempo man. My first reading allowed rows without one and gave 7.8e39 instead of 1.31e40. With these points fixed the text and mem1.cpp agree.
3. **rl.hpp skips the empty window** (loop from content 1). An empty sparse window must also be able to move on. My checker tests it; all regions pass. Effect: none.
4. **Phase E2, text: "after its first step the corner is an ordinary square" is wrong for one more step.** King b1 to c1: a bishop or a hostile knight on a1 still cannot leave (b2, c2 occupied, b3 forbidden). It is free only when the king stands on d1. Also a new closed corner in front of a king (a8 for a7) can be a square that a knight cannot leave; walk4.cpp accepts it as a new neighbour (S contains the stuck squares). It is harmless because the corner was emptied earlier and is kept empty; this must be said. My planner tracks both points.
5. Phase D: with tempo lines c3/f5 (or d3/f5) and a king on h7 the region has 27 (25) squares, and the free men have no room there together with a sparse window and two dominoes. Room exists only if some men stay on squares of S (filled in the reverse of the exit order). links4.cpp does not test this. Checked, passes.
6. Cosmetic: links4_nodes.log ends with "failures 112" (older criterion); the valid result is in links4_conf.log.

## 1. Definition (COMPUTED)
Own test my.hpp, written before reading mem1.cpp. After correction 2: 1281300 positions (members, and members with 1 to 4 random changes, random symmetry and colours), 655063 members, 0 disagreements. All 16 classes are different and the orbit sizes are right.

## 2. Proof, by argument (PROVED, given the computations of 3)
- Phase A: reversible, squares passed are empty, the boxes are disjoint, so no line of the other king changes. Either side can move first, because both have a tempo man. Tempo man at distance >= 2: its first slide is a move of its own side.
- Phases B, C: no man in C0 or on the way attacks a king, lines stay closed by the first man or lie inside the box; hostile knights never stop on knight squares.
- Phase E1, number of spare men: recomputed for every class. Total free men >= 14, so one side has >= 7. The other has >= 11-1-4-1 = 5. Normal form: >= 5 in every class (12 men needed for the classes with b1). With >= 5 free men one of the 4 others fits any shield colour.
- Assignment (Hall): 5 men for 2 dark and 2 light squares, at most 3 bishops per colour: condition holds. The four men can be reused for the whole walk, since the square released and the square two steps ahead have the same colour.
- A guest in a closed corner cannot attack the king when it leaves: it is an own man, a bishop or a knight.
- L2 (both sides to move) holds at every node; the exchange and the steps treat tempo squares as hostile ends.

## 3. Proof, computed parts, re-implemented (complete, not samples)
Used from the earlier referee: L1, L2, window table mywin.txt, five schedules. Everything else is own code.
| part | program | result |
|---|---|---|
| L3 for the 54 regions C0, A0 men, start windows | l3.hpp, c0b.cpp | 54 of 54 |
| phase C, every row of both tables, all kinds, room | phc.cpp | 22180 rows, 0 failures. Mutation test: one square of X removed: 14705 of 19108 rows fail; u1 lowered: 10115 of 13774 fail |
| phase D, all pairs of tempo lines, link to the start node, change of a tempo queen to a rook | phd.cpp | 557 pairs, 102 with stuck squares, 0 failures |
| E1, all neighbour squares, 6 leaving kinds, 4 entering kinds, all shield classes | node.hpp, nodes1.cpp | 16 classes and (a1,a8): pass |
| E2, E3, F: own walk plans with own tempo pairs for all 16 classes, links, end node with the tempo pair of the schedule | plan.cpp, plan5.cpp | 16 of 16 (plan.log) |
The author's own step list (walkplan.txt) was not checked line by line; it is replaced by my plans. For b1h7, b1g8 I used his idea of a turn on d1, for d1h5 his order of king steps.
Some first runs failed because of my own search heuristics (window choice, parking order, number of candidates, room only in C1) and passed after a wider search; the conditions were not weakened, except that men may be parked on S (item 5).

## 4. Count
- **Exact counts** (cnt.cpp, integers modulo 2^128, all orders of inclusion and exclusion, exact filling condition, nothing left out):
| configuration | own exact value | author | own Monte Carlo |
|---|---|---|---|
| 39 (a1h8) | 8 * 97366416560573652507517181263817280030 = 7.78931e38 | 7.41078e38 | 7.804(32)e38 |
| 40 (a1h8, overlap with 39 removed) | 96169338784088342383558946154719087432 = 9.6169e37 | 8.5289e37 | 9.43(11)e37 |
| 12 (a1h1) | 16 * 91772339899483440616190248116903635057 = 1.46836e39 | 1.36280e39 | 1.4615(63)e39 |
| 13 (a1h1, overlap with 12 removed) | 318527324937408237002637961457270727792 = 3.18527e38 | 2.93346e38 | 3.185(29)e38 |
| 8 (a1g1) | 32 * 31354129327996017218251838080760478528 = 1.003332e39 | 8.88889e38 | 1.00303(65)e39 (4e8 samples) |

The Monte Carlo of the table is mc1.log (3e6 samples per class) except for configuration 8. There the exact value was first 2.0 sigma above the sample; after 6e6 and 4e7 further samples the pooled difference was still about 2.2 sigma, so I drew 4e8 new samples (mc4_*.log): difference 0.5 sigma. The earlier deviation was noise.
- Every one of the 31 values of count8_all.log is below my Monte Carlo value of the same configuration, by at least 5.2 standard deviations (tab.py). Same 31 configurations: author 1.0578e40, own estimate 1.2118e40 +- 0.0024e40.
- Possible double use of the square behind an adjacent line man (limit 1 now, >= 2 in an earlier configuration): nx.cpp shows that in the 31 counted configurations it never lies in the box of the other king. In 19, 36, 37 it lies in C0; count8.cpp drops these cases, which is safe and fits the low ratios 0.61 to 0.63 there.
- Overlap: a position is counted once: first configuration whose two tables accept it, one fixed symmetry, 16 different orbits.
- Whole V1: own Monte Carlo (mc.cpp, uniform in class F, 3e6 samples per class, 48e6 in all) **1.3086e40 +- 0.0024e40**; author 1.3054e40 +- 0.0053e40. A second run with 96e6 samples (mc2.log) gives 1.3117e40 +- 0.0017e40.
- The integer in the state table is reproduced from the log (31 values, half a unit of the last digit and 1e-6 subtracted).

## 5. Explicit games (COMPUTED)
- The 169 stored games replayed with rules_own.py (rules of the earlier referee, not the author's): all legal; 151 end in V1 by my test, 18 do not, as the report says.
- 40 members chosen to look hard (only 6 to 8 queens and rooks in all, 5 or 6 hostile men next to the kings, 8 bishops, 13 knights, men in all corners, one side with only 11 men besides the king). The author's solver, 4 seeds, reaches 16 different ones; games replayed with rules_own.py and tested for membership with my test. The other 24 are failures of the solver ("nobody for ..."), not evidence.
- comp.cpp: breadth first search over quiet moves from the 40 hard members and 1000 random members, both sides to move, stopped at 20000 positions: every component is at least that large. No closed pocket, no candidate for unreachability. This does not prove reachability.

## Not checked, limits
- No formal proof. The argument parts were read by one referee.
- Exact counts exist for 5 of the 31 configurations, in 3 start classes (a1g1, a1h1, a1h8), all with a king on a1. For the b1 classes and d1h5 there is no exact count: configuration 120 ran out of memory, 72 was stopped (estimated hours), 36 is not supported by my program. There only the Monte Carlo and the reading of count8.cpp support the author's values. I read count8.cpp only in part.
- The floating point error estimate (1e-6) was not re-derived. For the five configurations above the exact value shows directly that the author's value is below; for the others only the Monte Carlo shows it (margin at least 5.2 standard deviations, 5 to 39 percent of the value).
- The window table and the schedules were taken from the earlier referee. In l3.hpp I took over the author's window removal heuristic and his parking orders as hints; the conditions are tested by my code. Order of reading: my.hpp was written before mem1.cpp, phc.cpp without reading phase.hpp at all; l3.hpp was written after reading rl.hpp (the first check with the earlier referee's region.cpp had passed only 25 of 54 regions), and node.hpp, plan.cpp, phd.cpp after reading walk4.cpp, exch3.hpp, path5.py and links4.cpp. They share no code with them.
- The remarks in sections 8 to 10 were not checked.
- Rules broken by me: my first cnt.cpp used 5.7 GB and was killed by the kernel (a second run reached 3.4 GB before I stopped it); later runs had a cap of 1.5 GB, still above the 1 GB allowed (largest seen 0.8 GB). Several times two of my processes ran together.
