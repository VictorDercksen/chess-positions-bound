# Exact count of legal chess positions: is it possible in principle?

Track "exact". Labels: PROVED (argument given here, not in Lean), COMPUTED (program named), CONJECTURED.

## 0. Answer

1. The simple form of the hypothesis is false. A reachable macrostate can have several large components, and some of them are never reached. COMPUTED.
2. A corrected form held exactly in 8 of the 16 small variants, and in 10 of 16 after one extra lemma about pieces caged at home. It says: once a macrostate is entered, its largest component is reached. It fails on denser boards, mostly with bishops. COMPUTED.
3. On the real 8x8 board the hypothesis was exact for the 16 macrostates "all 32 men, all pawns at home": 25,452,174 reachable positions, which are exactly the valid positions with the right parity and a possible last move. COMPUTED, parity PROVED.
4. This is not a practical route to an exact count of 8x8. It is a sound framework for a much better upper bound. Reasons in section 6.

## 1. Definitions (for ChessBound/Rules.lean)

- Position p = (b, t, k, e): board, side to move, castling rights, en passant square. VALID: one king each, the king of the side not to move is not attacked, k and e consistent with the board.
- MACROSTATE M(p) = (squares of all pawns, number of men of each colour and kind with bishops split by square colour, k, e).
- REVERSIBLE move: a legal move p -> q with M(p) = M(q). In Rules.lean these are the non-capturing moves of N, B, R, Q, K from a position with e = none that are not castling and do not touch the home square of a live castling right. Every other move is IRREVERSIBLE.
- COMPONENT: strongly connected component (SCC) of the digraph of reversible moves on valid positions of one macrostate. NONTRIVIAL: more than one position. BULK(M): the largest component.
- R: the reachable set. LIVE: valid positions that are reachable from the start or have backward paths of unlimited length inside the macrostates that can be entered from live positions. This is the strongest possible "last move" condition; it does not use knowledge of R.
- ROOT component: an unreached nontrivial component that no live position outside it can move into.

## 2. Theorems

**T0 (PROVED). Macrostates form an acyclic graph.** Each irreversible move raises the tuple (captures, promotions, total pawn advance, rights lost, ep cleared) lexicographically, and a reversible move changes none of it. So reachability can be decided one macrostate at a time, in this order.

**T1 (PROVED). Entry formula.** Let E(M) be the positions of M that are the start position or the result of an irreversible move from a reachable position. Then R ∩ M is the forward closure of E(M) under reversible moves. Proof: cut a game at its last irreversible move. Hence if one position of a component C is reachable, so are C and everything C leads to, and

  N = sum over entered M of |Fwd(E(M))|.

**T2 (PROVED). Time reversal.** Let τ swap the side to move. If p -> q is reversible, p and q are valid and neither side is in check in p or q, then τq -> τp is legal and reversible. Proof: the mover goes back along the same empty line; the mover's king is safe on the old board because p has no check; τq is valid because q has no check. With checks this fails: a position in check often can be left but not re-entered. That is why components have one-way tails.

**T3 (PROVED). Connectivity up to tempo.** Let S be a set of boards of one macrostate with no king attacked, and H the graph on S whose edges are single reversible moves, coloured by the moving side. Assume H is connected and every edge X-Y of one colour lies in a square X, Y, Y', X' of H in which X-X' and Y-Y' have the other colour and X'-Y' has the colour of X-Y. Then S x {White, Black} lies in at most two components, and in one component if H has an odd cycle.
Proof: for a White edge X-Y the square gives the two closed walks
(X,W)(Y,B)(Y',W)(X',B)(X,W) and (X,B)(X',W)(Y',B)(Y,W)(X,B),
so (X,W)~(Y,B) and (X,B)~(Y,W); the same holds for Black edges. The classes are therefore unions of components of the bipartite double cover of H, which is connected exactly when H is connected and not bipartite. ∎
A queen, rook or bishop with three free squares in line, or a king with three mutually adjacent free squares, gives an odd cycle. Knights never do.

**T4 (PROVED). Parity on 8x8.** In every reachable position with all 32 men and all 16 pawns on their home squares, the side to move is determined by the board. Proof: such a position is only reached through positions of the same kind. The bishops, queens and kings on files c to f cannot move, because each neighbouring square holds a pawn or another man of this block. The only moves are knight moves and rook moves a1-b1, g1-h1, a8-b8, g8-h8. Each changes the square colour of exactly one man, so the parity of the number of men on dark squares flips with every move. ∎ This explains ledger item S1.

**T5 (PROVED). Cages.** Let D be a set of men on their squares such that, for every non-pawn man in D, each first-step square (one step along each ray, each knight jump, each king step) is occupied by a man of D. Then no man of D moves in any reversible path forwards or backwards, so D is constant on the whole weak component. Proof: the first move of a man of D needs an empty first-step square. ∎

**T6 (PROVED). Home cage lemma.** In a reachable 8x8 position with white pawns on b2 and d2, the original c1 bishop never moved. So the number of white dark-squared bishops NOT on c1 is part of the promotions: with this count in place of (bishopsOn dark - 1), the inequality pawns + excess <= 8 still holds. The same holds for (e2,g2; f1), (b7,d7; c8), (e7,g7; f8). Proof: a pawn on its home rank has never moved, so both exits of c1 were always occupied; every other such bishop is a promoted one. ∎
`Inv` does not contain this. It is a small valid strengthening; I did not measure its size.
Warning: an enemy bishop CAN stand on c1, by promotion there. My first version of the filter excluded this and the program's soundness check rejected it.

**T7 (PROVED). Exact error of the local test.** R ⊆ LIVE. If v is in LIVE \ R, then v is a descendant of an unreached root component. So LIVE = R if and only if there is no root component, and
  N = |LIVE| - |descendants of root components that are not reachable|.
Proof: every live predecessor of an unreached position is unreached, and v always has one. The backward path is infinite in a finite set, so it meets a cycle, hence an unreached nontrivial component; going up the acyclic graph of components ends in a root component. ∎

## 3. Programs and validation

- `macro.cpp` (binary `macro2`): full exact search on boards up to 32 squares, one macrostate at a time in the order of T0. It computes validity, LIVE (peeling), R, all components, roots, and the bulk predictor G.
- `naive.py`: independent second implementation that transcribes Rules.lean on strings. It agrees with the C++ on reachable positions, macrostates, valid, one-move-live, live, positions in nontrivial components, and number of components, for t1, t2, t5 (double step, en passant) and t6 (castling, 122,691 reachable).
- `macro3.cpp`: same with the home cage filter; it stops if a reachable position violates the filter.
- `m0.cpp`, `naive_m0.py`: the 8x8 set of T4. Distinct positions per ply agree for 0 to 9 plies (1, 4, 16, 76, 356, 1290, 4546, 13099, 37129, 86383).
- `macro64.cpp`, `rand64*.py`: components of single 8x8 macrostates. `nmacro.py`: number of macrostates.
- Raw output: `suite.txt`, `suite3.txt`, `m0.txt`, `nmacro.txt`, `rand64_*.txt`, `out/`.

Rules on small boards are as in Rules.lean, except: promotion only to the listed piece types, double step and en passant only where marked "dbl", one-sided castling only where marked "castle".

## 4. Experiments (COMPUTED, complete searches)

Three predictors, each a superset of R:
- L1: valid, macrostate enterable, and at least one possible last move.
- LIVE: as defined above.
- G: closure of the start under all moves, plus the rule "if a macrostate is entered, its bulk is reached".

The columns L1, LIVE and G give the number of positions wrongly accepted.

| id | board | start, promotion | men/squares | macrostates reached/enterable | valid | L1 errors | LIVE errors | G errors | reachable N | components | roots (positions) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| t1 | 3x4 | `kr./p../.P./.KR` R | 6/12 | 70/70 | 273008 | 3043 | 1442 | 0 | 216554 | 254 | 19 (521) |
| t2 | 3x5 | `k.b/.p./.../.P./K.B` B | 6/15 | 128/160 | 400556 | 47864 | 46764 | 23797 | 320208 | 463 | 41 (3144) |
| t4 | 4x4 | `k..n/.p../..P./K..N` N | 6/16 | 77/80 | 3042836 | 32211 | 31345 | 24879 | 2859647 | 104 | 7 (20892) |
| t5 | 3x6 | `..k/.p./.../.../P.P/..K` R dbl | 5/18 | 317/317 | 1361323 | 1344 | 247 | 0 | 1265560 | 472 | 35 (221) |
| a1 | 4x5 | `k..b/.p../..../..P./K..B` B | 6/20 | 175/183 | 4063187 | 216245 | 211817 | 153091 | 3550093 | 261 | 3 (34525) |
| a2 | 4x5 | `k..r/.p../..../..P./K..R` R | 6/20 | 173/173 | 11895258 | 3642 | 0 | 0 | 10520250 | 279 | 0 (0) |
| a3 | 4x5 | `k..n/.p../..../..P./K..N` N | 6/20 | 173/173 | 16570126 | 952 | 0 | 0 | 15982552 | 189 | 0 (0) |
| a4 | 4x5 | `k..q/.p../..../..P./K..Q` Q | 6/20 | 173/173 | 7442254 | 7180 | 0 | 0 | 6075348 | 179 | 0 (0) |
| c1 | 5x5 | `.k..r/..p../...../..P../.K..R` R castle | 6/25 | 171/171 | 12441070 | 2973 | 220 | 0 | 11668916 | 287 | 44 (176) |
| b1 | 3x5 | `kbr/.p./.../.P./RBK` BR | 8/15 | 944/944 | 63256876 | 1320681 | 1061667 | 1053236 | 50502365 | 6294 | 526 (5234) |
| d1 | 3x5 | `k.b/ppp/.../PPP/B.K` B | 10/15 | 23217/28258 | 161346086 | 29389335 | 27520169 | 19710720 | 99500237 | 362306 | 27615 (706904) |
| d4 | 4x4 | `k..r/pp../..PP/R..K` R | 8/16 | 869/882 | 49418842 | 357060 | 252566 | 176008 | 36503844 | 7855 | 753 (15576) |
| d6 | 4x6 | `r..k/.p../..../..../P.P./...K` R dbl | 6/24 | 869/869 | 60905333 | 12232 | 162 | 0 | 55547271 | 1383 | 33 (135) |
| c2 | 5x6 | `.k..r/..p../...../...../.P.../.K...` R dbl castle | 5/30 | 154/154 | 14549498 | 1634 | 94 | 0 | 13831548 | 189 | 18 (84) |
| d3 | 4x5 | `k..b/.pp./..../.PP./B..K` B | 8/20 | 2786/3456 | 89634318 | 13229854 | 13095416 | 9165094 | 66568446 | 9411 | 297 (281614) |
| d5 | 4x6 | `k..b/.p../..../..../.P.P/B..K` B dbl | 7/24 | 1587/1655 | 46443526 | 2446344 | 2410138 | 2162292 | 40907558 | 2295 | 12 (47178) |
| t2cage | 3x5 | `k.b/.p./.../.P./K.B` B | 6/15 | 128/128 | 354232 | 4190 | 3172 | 1484 | 320208 | 259 | 37 (544) |
| a1cage | 4x5 | `k..b/.p../..../..P./K..B` B | 6/20 | 175/175 | 3874272 | 35031 | 30785 | 0 | 3550093 | 229 | 2 (19975) |
| t4cage | 4x4 | `k..n/.p../..P./K..N` N | 6/16 | 77/77 | 3013029 | 1509 | 581 | 0 | 2859647 | 93 | 3 (336) |
| d3cage | 4x5 | `k..b/.pp./..../.PP./B..K` B | 8/20 | 2786/3049 | 85773330 | 9754018 | 9624864 | 6468492 | 66568446 | 6939 | 277 (745148) |
| d5cage | 4x6 | `k..b/.p../..../..../.P.P/B..K` B dbl | 7/24 | 1587/1597 | 44751838 | 848135 | 813652 | 662274 | 40907558 | 2050 | 17 (118114) |
| d1cage | 3x5 | `k.b/ppp/.../PPP/B.K` B | 10/15 | 23217/27794 | 158888794 | 27280763 | 25443875 | 18225866 | 99500237 | 328036 | 26718 (778364) |

Rows ending in "cage" use the filter of T6, applied to any bishop or knight whose exits in the start position are all pawns. Two further runs (d2, d7) were stopped for time and are not used; d8 was not started.

Reading of the table:
- Rook, knight or queen with one pawn each on 4x5 (a2, a3, a4): LIVE = R with no exception among 10.5, 16.0 and 6.1 million reachable positions. The hypothesis is exact there.
- t1, t5, c1, c2, d6: G is exact. LIVE errs by 1442, 247, 220, 94 and 162 positions.
- Bishop variants fail badly without T6 (a1: 5.6 percent of LIVE is unreachable, d1: 21.7 percent). With T6, a1 and t4 become exact for G, and in t2, a1 and t4 every enterable macrostate is really reached. In t2 the G error falls from 23,797 to 1,484. In d1, d3 and d5 the filter helps but large errors remain.
- The errors have few causes. In t2, 41 roots with 3,144 positions produce all 46,764 errors; in a1, 3 roots produce all 211,817.
- L1 is nearly as good as LIVE: longer backward analysis removes little (a2: 3,642 of 10.5 million; d1: 1.9 million of 127 million).

Share of live positions outside the bulk of their macrostate: about 8 percent (a2), 2 percent (a3), 22 percent (a4), 8 percent (a1), 19 percent (b1), 45 percent (d1). Most of it in a2 to a4 is one-way tails (checks and mates), not other components.

### 4.1 The real board, all 32 men and pawns at home (m0.cpp)

| quantity | value |
|---|---|
| valid positions (16 sets of castling rights) | 50,984,802 |
| with the parity of T4 | 25,492,401 |
| of these without any possible last move | 40,227 |
| reachable | 25,452,174 |
| other exceptions | 0 |

### 4.2 Single 8x8 macrostates, random pawns, few pieces (macro64)

Uniformly random pawn squares, so these are structures, not proven reachable ones. "Split" = second component has at least 1 percent of the live positions.

| men | pawns per side | samples | split | bulk/live, range |
|---|---|---|---|---|
| K v K | 8 | 40 | 20 | 0.43 to 1.00 |
| K+B v K+B | 8 | 8 | 8 | 0.21 to 0.78 |
| K+N v K+N | 8 | 4 | 4 | 0.89 to 0.97 |
| K+R v K+R | 8 | 5 | 5 | 0.15 to 0.92 |
| K v K | 4 | 20 | 0 | 1.00 to 1.00 |
| K+B v K+B | 4 | 6 | 3 | 0.96 to 1.00 |
| K+R v K+R | 4 | 4 | 1 | 0.94 to 1.00 |
| K v K | 2 | 20 | 0 | 1.00 to 1.00 |
| K+B v K+B | 2 | 4 | 2 | 0.93 to 1.00 |

Under BoardInv a random position has on average 3.8 pawns in total and 27.7 men (nmacro.py). So typical pawn structures are in the easy range. The dense piece crowd of a typical position was NOT tested on 8x8.

## 5. All exceptions, classified

Every root component of every run is labelled automatically (`cls.py`) by size and by the men that never move in it. The label for "nothing frozen but pawns" cannot separate C2 from the second form of C1 (a man outside a cage that never opened); I inspected only the largest cases by hand (a1 is C1, t4 and d4 are C2), so the split for d1, d3 and d5 is not decided:

| class | meaning | where |
|---|---|---|
| C1 cage | a non-pawn, non-king man is fixed for the whole component (T5), but on a square it could not have reached, or a man is outside a cage that never opened | t2, t4, a1, b1, d1, d3, d4, d5; all three roots of a1. I did not attribute errors to classes where several classes occur |
| C2 separation | nothing is frozen, but pawns and their attacks split the board; kings or pieces stand on the wrong side | t1, t4, d4; possibly d1, d3, d5 |
| C3 frozen king | a king fixed by pawns and attacks | t1, d1, d4 |
| C4 micro-cycle | at most 12 positions, usually a 4-cycle in which every backward move is forced by checks | t1, t2, t4, t5, c1, c2, d1, d3, d4, d5, d6, b1; the only class in t5, c1, c2, d6 |
| C5 tempo | the same boards are reached with the other side to move | 4 roots with 84 positions in d1; also the parity of T4 |

All other errors are descendants of these roots. Descendants can be large: a tiny illegal component can be the only door into the bulk of a later macrostate. In b1, roots with 5,234 positions lead to 1,061,667 errors.

Unreached macrostates come mainly from the order of events. Example (a1 with filter): White has a bishop on a5 behind a black pawn on b4 and nothing was captured. The bishop could only have promoted on a5, but without captures the c pawn promotes on c5.

**Comparison with the 17 examples of 17_illegal.txt.** By my reading of Texel's explanations, all 17 involve a confined bishop:
- bishop needed on, or trapped at, a promotion square: 1, 2, 3, 4, 5, 6, 11, 13. In 4, 5, 6 and 11 this bishop also blocks a rook or knight.
- home bishop caged until a pawn moves or captures: 7, 9.
- pocket beside a pawn chain that had to be entered before a pawn capture closed it: 8, 10, 12, 14, 15, 16, 17.

These are class C1, combined with an order constraint, the same type as in a1, and the largest roots of t2 are also of this type. Classes C2 to C5 do not occur among the 17. The reason bishops dominate: a bishop on an edge square has at most two first-step squares, and in a corner one, so two pawns are enough for a cage.

## 6. What this means for 8x8

**Most plausible general statement (CONJECTURED).** For 8x8, p is reachable if and only if
 (a) its macrostate can be entered in the macrostate graph,
 (b) p has a sufficiently long backward path that does not close up in a micro-cycle, and
 (c) the pattern of cages in p (which bishop pockets are occupied, by which men) can be produced in an order compatible with the pawn moves and captures of (a).
Outside cages, separations and micro-cycles, each macrostate has one component. External support: Texel's automatic tests are roughly (a) and (b), and only 17 of 100,000 positions passing them are illegal (ledger C4), all of type (c).
The conjecture is not supported for boards as crowded as d1 or d4, where C2 and C3 also matter.

**What an exact count needs.**

| step | size | status |
|---|---|---|
| number of macrostates allowed by BoardInv, without rights and ep | 5.6e20 | COMPUTED. An upper bound for the reachable ones |
| macrostates holding 50 / 90 / 99 / 99.99 percent of the positions | 5.8e10 / 4.4e13 / 4.5e15 / 8.0e17 | COMPUTED, king safety ignored, bishop colours approximated |
| largest macrostate | about 1e39.6 positions | same approximation; listing is impossible, closed counting needed |
| decide (a) and (c) for each macrostate | a search over orders of captures and pawn moves | no polynomial method known |
| count (b) inside a macrostate | king safety and one last move look countable by local patterns; unlimited backward depth is not local | open |

Obstacles:
1. **Number of cases.** At one microsecond each, 5.6e20 macrostates need about 18 million core years. An exact count may not skip the small ones. The factor must be removed by treating files or pawn patterns together, as the border states do for Go. But Go needs only a local legality test, while here capture budgets, promotions and the order of events couple all files.
2. **Frozen components have histories.** One wrong tiny component changes the count of whole later macrostates (b1). The state of the dynamic programme is (macrostate, component), not the macrostate.
3. **Complexity.** On n x n boards reachability is PSPACE-complete [1]. This does not forbid a computation at n = 8, but no general shortcut can be expected.
4. **No proof of bulk connectivity.** T3 reduces it to a checkable condition; I have no proof for general 8x8 macrostates, and it is false for many structures with 8 pawns a side (4.2).

**Verdict.** Route to an exact 8x8 number: no, not with anything known. In principle the number is of course computable. Route to a much better bound: yes. (a) and (b) relaxed are necessary conditions, so any provable part of them gives a valid bound. By ledger C2 and C3, their full strength corresponds to about 4.8e44, against 1.218e45 for `Inv` (C1) and 1.461e45 proved. T7 says what would remain.

**Most promising next step.** Prove a one-move last-move condition in Lean (a check that cannot have arisen) and count it, since L1 captures almost all of LIVE in every experiment, and Texel attributes 1.10e44 of rejected weight to missing last moves (C3). The home cage lemma T6 is a cheap addition. As an exact result that can be finished now, T4 with the count 25,452,174 could be verified in Lean as a small exact theorem about real chess.

## 7. Literature (all opened during this work)

1. Brunner, Demaine, Hendrickson, Wellman, *Complexity of Retrograde and Helpmate Chess Problems: Even Cooperative Chess is Hard*, arXiv:2010.09271. Reachability from a natural start on n x n boards is PSPACE-complete. Their Corollary 3.2: a blocked region away from the first and last two ranks can be left backwards if a file beside it is empty, so blocks must reach the board edges. This fits the edge cages found here.
2. Toninelli, Biroli, Fisher, *Cooperative Behavior of Kinetically Constrained Lattice Gas Models of Glassy Dynamics*, arXiv:cond-mat/0410647. The closest physical analogue: on hypercubic lattices one component ("frameable" configurations) has probability tending to one, yet on any finite lattice blocked configurations exist. That is the same pattern as bulk plus cages. (Read in part.)
3. Nakamigawa, Sakuma, *On the order of the shortest solution sequences for the pebble motion problems*, arXiv:2503.20550. Its introduction summarises Wilson 1974 (one hole) and Kornhauser, Miller, Spirakis 1984 (two or more holes). (Introduction read.) These theorems assume steps to a neighbouring free vertex, no attacks and no alternating turns, so they do not apply directly; T3 is the tempo part that has to be added.
4. Kornhauser, *Coordinating Pebble Motion on Graphs, The Diameter of Permutation Groups, and Applications*, MIT-LCS-TR-320, https://dspace.mit.edu/handle/1721.1/149593. (Abstract only.)
5. Tromp, Farnebäck, *Combinatorics of Go*, https://tromp.github.io/go/gostate.pdf. Exact count by border states; it counts positions by a local legality rule and does not decide reachability. (Read through an automatic summary.)
6. Ishii, Tanaka, *Estimating the number of reachable positions in Minishogi*, arXiv:2409.00129. Unreachable samples die within 8 backward plies, most at once. This matches L1 being close to LIVE. Pieces can be dropped in that game, so cages play no role.
7. Ishii, Tanaka, *High-Precision Estimation of the State-Space Complexity of Shogi via the Monte Carlo Method*, arXiv:2604.06189. Reverse search towards king-king positions, which are mutually reachable with the start. (Abstract read.) In chess this return is impossible because captures are final.

I found no earlier work that splits chess reachability into macrostates and components; the search was brief.

## 8. Limits

- Theorems are proved on paper, not in Lean.
- Small boards are more crowded relative to their size and use one or two promotion types; error rates do not transfer to 8x8.
- 8x8 component tests used at most two pieces besides the pawns. The macrostate statistics ignore king safety and treat the squares taken by pawns as colour-neutral.
- The assignment of the 17 examples is my reading of Texel's text, not a computation.
