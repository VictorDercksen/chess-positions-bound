# Track "v3": reachable positions WITH PAWNS
Labels: PROVED (paper argument), COMPUTED (program, exhaustive over what is stated), ESTIMATE (sample), CONJECTURED. Nothing in Lean, nothing refereed. Work in progress.

## 0. State (27 December, 19:40)
| item | state |
|---|---|
| **Theorem V3a**: every position of the class V3a (28 men, exactly ONE pawn, no check, either side to move) is reachable | PROVED on paper (sections 3, 4) with the finite checks of section 5 (COMPUTED). Not refereed, not in Lean |
| size of V3a, positions with side to move | at least **4.23e40** (COMPUTED, sum so far, count still running); sampled 1.42e41 |
| V2q (no pawn, 7.4565e40, tracks/check_v2) and V3a are disjoint | the numbers add |
| still running | count (restartable), games |
| goal 1e42 | NOT reached |

**Consequences of the V2 referee report (check_v2).**
(H1) holds in the class: each side has a bishop of each square colour, at most 4 per colour in all, so no side has 4. (H2) holds: each side keeps a queen or rook in reserve on R, a valid partner for every man.
Correction 4 (target inside R): put() refuses a square of R; every shield, new neighbour or tempo square is given up first by settle(), with the room test. Two forms are used: emptied with room n <= |R'| - 8, or lemma B+ with filled squares D. No finished run was affected by this point.
My own review of B+ found a gap of the same kind: when squares are filled, the men needed next must not be among the men left there. Repaired in the engine: while D is not empty one side may draw at most one man (two if one of its men comes back at once); D is kept as small as the room allows. Affected: g1b (graph), connect, the closing test; these were repeated with the repaired engine, and all numbers below come from the repeated runs. Not affected: schedules, cover, fin/finreg.

## 1. Definition of V3a (executable: member3.hpp, function member, and good3.hpp)
28 men: kings a (white), b (black), one pawn on x, 25 officers; either side to move; no king attacked; no castling rights, no en passant target. The text describes a white pawn on files a to d; the class is the union of this set and its images under left-right mirror, exchange of colours (with ranks turned), and both.
1. *Material*: each side at least Q, 2R, 2N, one dark and one light bishop; at most 4 bishops per square colour in all; 12 to 16 white men (king and pawn included); not (16 white men and 3 dark and 3 light black bishops).
2. (a, b, x) is in the table g1_*.txt (5284 triples).
3. F = first men on the lines of both kings (pawn, other king, edge also end a line); *seen* = empty squares before them; the sum of (distance - 1) over F, plus the lengths of empty lines, is at most 16. N* = squares at knight's distance of a king. R0 = largest union of linked free windows (3x4 or 4x3, linked = 9 common squares; the first largest in program order) without kings, pawn, F, seen squares, N*. |R0| >= 16 and 25 - |F| <= |R0| - 8.
4. E = squares that the absorbing flood cannot clear at the start, and the squares of the table column of the triple (men there could be locked), without F and seen squares; |E| <= 5 and all of E is EMPTY.
5. The closing program (skelTest) succeeds. It gives for each side the numbers d, l, o, q, n of closings that accept any own man on a dark or light square, only Q R N, only Q R, only N.
6. *Men at hand*, for each side, nt from the table (0 for most triples): among its men not in F: N >= 1 + n + nt; Q + R >= 1 + q; Q + R + N >= o + q + n + max(0, d - B) + max(0, l - B') + 2 + nt (B, B' its dark and light bishops not in F). Among its men that do not stand next to the hostile king or on a square of the table column: B, B' >= 1 and Q + R + N >= max(A - (min(B,3) - 1) - (min(B',3) - 1), C) + 2 + nt, with A, C from the table (Need, rounded up in setth).
7. w1, w2 = first two disjoint free windows of R0 without squares of E (or the only one). w1, or if its content is not allowed w2, holds an *allowed* content (at most 6 men, a white and a black Q, R or N, not all of these knights, at most 2 dark and 2 light bishops) in a *good* placement (tracks/v2, section 3).

**Theorem V3a.** Every position of V3a is reachable.

## 2. Architecture of the proof
Node(a,b,P) = all quiet positions with these kings and pawns in which every neighbour square of a king (no corner, no pawn) holds an own man, neighbouring corners are empty, and a window of the region is good.
p -> closing -> unknown neutral neighbours become own men -> Node(a,b,x) -> path of king steps and single pawn steps BACK -> Node(a1,a8,H) or Node(h1,h8,H), pawn at home -> fixed final set-up -> connected (region lemma L3 with tempo rooks) with the end of a schedule from the initial position.
The path runs backwards from p with strictly alternating moves; L1 reverses quiet moves, a pawn step back is reversed by a single push.

## 3. Lemmas
**Taken over.** L1 (reversal of a quiet move), L2 (tempo men), L3 (region lemma with tempo men): tracks/lower section 2, confirmed in tracks/check_lower. W1 to W5 and the region theorem: tracks/v2 sections 3 and 4, confirmed in tracks/check_v2 with these hypotheses: **(H1)** no side has 4 bishops of one square colour on R; **(H2)** a valid partner for the man x stands on R. None of them mentions pawns: a free window contains no pawn, all moves in it are quiet moves of officers.
- (A) [H1, H2] any man x of R can be made base man and brought to any window. (B) n <= |R| - 8: a given window ends with the pair and at most 2 others. (C) n + 1 <= |R| - 8: a man outside R with a path into R is absorbed. (D) [H1, H2] a man x of R goes to a square s outside R from which he can go back and forth to another square outside R. If s lies in R it is given up first.
- H1 in V3a: each side has a bishop of each square colour and there are at most 4 per colour. H2: the reserves (below) keep a queen or rook of each side on R; it is a valid partner for every man of the other side.

**L4 (pawn step back). PROVED.** Let q arise from r by a single push of a pawn x- -> x (not to rank 1 or 8), no king attacked in q and r, no rights, no en passant target. Then (r, pusher to move) -> (q, other side to move) is legal. A single push creates no en passant target and no rights are left. So a sequence that starts at (p, other side to move), alternates strictly, and consists of quiet officer and king moves and of single pawn steps back, gives, read backwards, a legal play from its end (with the other side to move) to p.

**B+ (emptying). PROVED from (B), H1 and COMPUTED (bplus.cpp).** R region with n men, good window, X a subset of R, R' a linked union of windows of R minus X with |R'| >= 16, and n <= |R \ X| - 8. Then a state is reached in which X is empty, the good window lies in R' and the men on R' and D = R \ (R' u X) satisfy: either D is full, or R' holds at most 4 men.
Proof. Order the windows w_1, ..., w_K of R, those of R' first, each linked with an earlier one; T_k = squares of w_k that are in no earlier window and not in X. For k = K, ..., 2 fill T_k as in (B). The new point: before going on to k - 1, men on X in w_k have to leave. n minus the parked men is at most |(w_1 u ... u w_{k-1}) \ X| - 8, so by (B) for the first k - 1 windows a state is reached in which the parent window of w_k holds the pair and at most 2 others, at most 2 bishops of each square colour (if four bishops of one colour are left, one is parked first on T_2, which is a full strip and has both square colours).
Then the window goes over to w_k and comes back with one man more; the men that stay on the strip may stand in any prescribed arrangement (both shares of W1 are taken for the worst placement). COMPUTED: 202496 combinations of window content (pair and at most 2 others), strip content and man to be fetched; all pass with a suitable base pair unless the window holds 3 or more bishops of one square colour (3816 cases, excluded above; the exchange of a bishop in the window for a man on T_2: pair2.txt line 4, 552 cases, 0 failures). Squares of D that are not needed for room are treated like X and stay empty, so D is only as large as necessary. Repeat until X n w_k is empty. At the end all men stand on the T_k or in w_1. QED
**Kept men.** The pair (one of them a queen or rook) and a third man x can be kept off D. COMPUTED: x standing on a strip can be fetched by a window with the pair and at most 2 others (keep3.cpp, 0 failures of 26376 per pair; if x is a bishop and two bishops of his colour are in the window, one of them is left instead, 0 failures of 653 to 776); while others are parked, x is never parked (resv.cpp, W2 with a reserved man, 0 failures). So after a shrink the next man to be sent, a further man of his side and a hostile queen or rook are on R'.
*Room.* The engine keeps R, D and the bound: men on R u D at most |R| - 8 + |D|. All operations below keep it.

**Engine operations (eng3.hpp).** A state: kings, pawns, frozen men (colour, class of kinds), region R, locked squares U (perhaps occupied by unknown men), all other squares empty. Invariant (function safe): on each line of a king the first thing after squares known to be empty is a pawn, the other king, the edge or a frozen man known not to attack that king. No pawn attacks a king. *Stops* of a man: empty squares from which he does not attack the hostile king; for knights no knight squares of that king.
- absorb a man from z (C): the flood is done for every kind and colour that he can have.
- put a man on t (D): the flood is done for every kind named, and he has a second square outside R to go back and forth. Types: any own man that fits the square colour (15), Q R N (11), Q R (3), N (8).
- park: any man of R goes to a hidden square that is open to all kinds of both colours; only if |R| >= 20, so that a man who is not needed is there.
- exchange of a neighbour s of a king: line behind s empty, or an own shield on it; the man on s leaves, an own man enters, the shield goes back. If an own man of the other king at the end of the line could attack, he is first exchanged for a knight (or rook, on a diagonal). At most one more own neighbour is taken out meanwhile and put back.
- doors: a locked man leaves while some neighbour is taken out; the door may depend on his kind.
- king step k -> t: knight to t, new neighbours filled, knight leaves, R gives up the knight squares of t (B+), step, k filled, old neighbours absorbed. Distance to the other king so that their neighbour squares stay disjoint; t is not attacked by a pawn.
- pawn step back x -> y: y and the squares that become visible are emptied (B+, absorb), step, x filled if it is next to a king.
**Men left behind.** Squares that leave R and may still hold men are marked (L); at the end of each step none is left, so all men are at hand again (function left in v3a/eng3.hpp).
**Own men (table Need).** Each side keeps in reserve, on R, a knight and a queen or rook (and one more knight for each exchange at a line end, nt); they are used only for types 8 and 3 and come back. For i dark and j light bishops at hand (1 to 3 each) the engine counts the largest number of Q, R, N in use at a moment when one is sent; a slot of type 15 takes a bishop of its colour if one is on R. At the start of each step it is assumed that no bishop stands on a neighbour square, unless every neighbour can be exchanged for every own man without side effects
(then bishops are put there first). So Q + R + N >= Need(i, j) + 2 + nt is enough. The reserves of both sides also give the valid base pair needed in (D).

## 4. Proof of Theorem V3a (white pawn; black pawn: exchange of colours and ranks)
1. *Closing* (cnt3.cpp skelTest, for every skeleton that is counted): from p all empty neighbour squares (corners excepted) are filled; first men further away are absorbed when hidden. Conditions 6 on the rest give the men. End: unknown neutral men on all neighbour squares, region linked with that of the closed state C(a,b,x).
2. *Own men* (g1b.cpp, toOwn): from C(a,b,x), whatever stands on the neighbour squares, to Node(a,b,x). Own men already there stay.
3. *Path* (g1b.cpp): king steps and pawn steps back, each verified from an arbitrary position of the start node to some position of the end node, to (a1,a8,H) or (h1,h8,H), H = home square of the pawn. For the b file only (a1,a8,b2), because a bishop could be locked on a1.
4. *Other corner* (connect.cpp): for a pawn on a, c, d, e, f, g, h the state at (h1,h8,H) is carried on to (a1,a8,H) step by step.
5. *Final set-up* (connect.cpp, finalsetup): b1 N, a2 R, b2 B, a7 R, b7 B, b8 N (a home pawn stays), a rook of each side on h1, h8 with g1, g8 empty. At the final nodes every neighbour can be exchanged for any own Q, R, N or bishop of the right colour (finx.cpp; for c2 the square b1 after a knight has gone to a7), so the wanted kinds can be made free first.
6. *One component* (fin/finreg.cpp): with these six neighbours, the pawn and the tempo rooks fixed, L3 holds on C1 (43 to 48 squares) for the other 17 or 18 men with 16 to 22 start windows; the region of step 5 lies in C1 and contains start windows (checked for all 8 files); by (B) one of them has at most 4 men and at most 3 bishops per colour. By L3 and L2 all positions with this set-up, the same men and either side to move are connected.
7. *Schedule* (sched/): from the initial position to such a position. Case = for each file pair who captures and in which direction; the pair of the home pawn: the pawn stays, the other pawns of the pair capture, are captured or promote. Promoted men are treated as unknown; from the pair of the home pawn only Q, R, N are taken. 1016 schedules; cover.py: for every home pawn, every number x = 0..4 of white captures and every distribution of promoted bishops with at most 2 per square colour there is one, except 16 cases excluded in point 1 of the definition. Cases white a2 and black b7 come from black a7 and white b2 by exchange of colours (allowed, because by L2 a schedule can be walked with either side to move first). QED

## 5. Finite checks (all COMPUTED). Everything is in the folder v3a/ (frozen copy); run the commands there
Compile: g++ -O3 -march=native -std=c++17 -o NAME NAME.cpp (cntall also with -DEXACT for 128 bit integers instead of doubles).
| check | command | result |
|---|---|---|
| B+, fetching a man from X | lemma/bplus.cpp: ./bplus 4 4 0 2 | 202496 cases, 0 failures with at most 2 bishops per square colour in the window (lemma/bplus.txt) |
| exchange of a bishop on a full strip; B+ with a fixed pair | lemma/pair2.cpp: ./pair2 4 4 0 | lines 3 and 4: 26376 and 552 cases, 0 failures. Lines 1 and 2 have failures; they are NOT used |
| kept men: fetch | lemma/keep3.cpp: ./keep3 4 4 0 | 0 failures for the 7 pairs with a queen or rook |
| kept men: never parked | lemma/resv.cpp: ./resv 4 4 8 2 | 0 failures unless the reserved man stands on T; that case is covered by the fetch |
| node graph (steps 2, 3) | ./g1b 0 4 (about 30 min) | good triples (a, b, x): file a 1929 of 7747 nodes, b 617 of 6993, c 1170 of 6406, d 1568 of 7038; table g1_f.txt: a b x, number of locked squares, nt white, nt black, Need 9 + 9 numbers, mask of locked squares |
| same graph with the rule "men left behind" (section 3) | strict/g1s 0 4 (now v3a/g1b) | all four files byte for byte identical to the table used (COMPUTED) |
| other corner, final set-up (steps 4, 5) | ./connect > fin.txt; ./final3 1; ./finx | passes for a, c, d, e, f, g, h from (h1,h8); direct for all except g2. final3 lists d2, g2, g7 as failures: d2 passes in connect with another number of filled squares, g2 is reached from (h1,h8), g7 is the image of b-type cases with exchanged colours and is not used directly |
| L3 at the final nodes (step 6) | fin/finreg a - b - c - ... (reads mywin.txt) | parking of 17 or 18 men OK, 16 to 22 start windows, all 8 files (fin/finreg.log); region of step 5 inside C1, contains start windows (finR.cpp, fin/finR.txt) |
| schedules (step 7) | sched/allsched.py, sched/cover.py | 1016 of 1024 cases; 2864 demands, 16 missing = the ones excluded in 1.1 |
| closing test (step 1) | inside cntall, for every counted skeleton | |

## 6. Count
For each triple all skeletons (F, seen) with length sum <= 16 are enumerated and tested (skelTest). Per skeleton (count3.hpp): labellings of F (kinds allowed at the first men, men next to the hostile king not at hand later), letter strings of the rest with the thresholds of point 6, positions in the windows. The result is a LOWER bound for the set:
(1) hostile knights on N*: all placements minus the sum over the single squares (Bonferroni, with the largest share of good placements in the subtracted part); (2) good placements: smallest share over the contents with the same numbers of white and black Q R N, dark and light bishops (from wt.txt, rounded down to 1/256); windows that could hold only knights are subtracted with one white and one black N fixed, which subtracts too much;
(3) signatures with less than 1e-4 of the rough weight of a triple are left out; (4) triples not yet counted are left out; (5) thresholds rounded up.
Arithmetic: doubles, no fast-math. All sums have non-negative terms except one difference a - b per signature; fewer than 1e6 operations on any path, so the relative error of a and of b is below 1.2e-10, and the error of the total is below 1.2e-10 times the gross sum a + b (printed; about 2.2 times the value): less than 1e-9 of the value. The integer version agrees in 14 digits on five triples (tests/exact.txt, tests/double.txt).
**Factor 8** = both sides to move (2), white or black pawn (2), mirror image (2). The four sets of placements are disjoint (colour of the pawn; files a to d or e to h).
*Independent of the formulas*: mc3.cpp samples the definition directly (window condition by content only, shares set to 1, smax 14): c8a1 d5 formula 4.53e36, sample 5.97(8)e36; g1h5 d2 1.094e36, 1.47(4)e36. The formula is below, as it must be; the gap comes mostly from (2), only-knights part.
Sampled size of V3a without the condition "good placement": 8 * 1.778e40 = **1.42e41** (ESTIMATE, rank.log).
**Running, restartable**: run3.sh starts cntalld (order.txt, 900 s at a time) and appends one line per triple to count3.txt; finished triples are skipped. Sum: python3 sumup.py. To stop: touch stopcount. State: 667 of 4467 triples, 8 * sum = 4.23819e+40.

## 7. Tests
- Labels: label3 on the 500000 positions of bench/public.txt: 38001 with one pawn, 5 members, all L; no member with another label (expected about 8).
- Explicit games: game/games3.py (own quiet play from the member, builder on the schedules, everything replayed from the initial position with rules_own.py). 61 of 117 random members reached so far (window good, random side to move and image; 0 with an illegal game). Failures are failures of the solver ("walk", "no tempo line"), not contradictions.
- Every step of a game is legal by independent rules, so the games do not depend on the lemmas.

## 8. Weak points, for the referee
1. B+ and "kept men" (section 3) are new and have been read by nobody else. The case distinction of what stays on D is an argument by hand.
2. Point 6 of the definition (men at hand) and the table Need: bookkeeping in eng3.hpp (struct BK, bkput, bkrem), argument by hand that it is sufficient.
3. neutral men: a man on a neighbour square is only known not to attack his king; function kinds.
4. Choice points fixed by the program only: first largest region (regrow), order of closings (closeKing: closings that leave no filled square first, then the largest region), fill sizes tried (2, 0, 5) and the order of the kings (skelTest), the pair of windows (twowindows), rounding of Need (setth). Any choice gives a correct set; the numbers belong to this one.
5. No second implementation of the engine, of the graph or of the count.
Counterexamples met on the way: a home pawn on b2 (g2) locks a bishop on a1 (h1), so node (a1..., b2) cannot be entered from (h1,h8); pawns on b2 and d2 lock c1. The first accounting of own men assumed bishops on neighbour squares; repaired. A draw limit was missing while squares are filled; repaired, graph and closing test repeated.

## 9. What limits the size
Capacity. With a position dependent bound (men on R0 at most |R0| - 8, others brought in later) the closing test passed for 85 to 97 percent of the weight in three triples, against 1 to 34 percent with point 3; sampled gain about a factor 2 with availability of men taken into account (samp2.cpp, before the last corrections). Not used.

## 10. Plan for V3b (two to four pawns, at most one per file pair)
Sampled (b/samp4.cpp, 3e6 draws per k, both sides to move; no path test, no demand on men), units 1e41:
| k | no check, material | closed node has room | own neighbours possible | start region has room | closing + own + locked squares empty |
|---|---|---|---|---|---|
| 0 | 14.2 | 7.5 | 3.5 | 3.4 | 1.17 |
| 1 | 71.5 | 33 | 12.2 | 13.8 | 3.56 (V3a itself, all conditions: 1.42) |
| 2 | 126 | 50 | 14 | 18.6 | 3.94 |
| 3 | 92 | 29 | 5.1 | 9.1 | 0.90 |
| 4 | 23 | 5.8 | 0.7 | 1.6 | 0.13 |
With the ratio 0.4 of k = 1 this gives about 1.6e41 for k = 2 and 0.35e41 for k = 3 (CONJECTURED); a counted lower bound is about 0.7 of that. For 1e42 the room condition must become position dependent and the exchange of neighbours must succeed more often.
- *Schedules*: the present builder (sched/try23.py, random sample of the sets) finds a schedule for 31 of 33 tried pairs and 22 of 24 tried triples of home pawns that need no exchange of colours; the 4 failures all contain two pawns of one colour on b, d or on e, g (the bishop c1, f1 is caged; b, d is impossible with these home squares, e, g not decided for Black by the program). Sets with W a or B b in the first pair go through the exchange of colours; W a or B b together with other pawns is covered by it too.
- *Graph*: one node per (a, b, P) is 24^2 * 6 = 3456 pawn sets per king pair for k = 2 (55296 for k = 3): about 100 times the 30 minutes of k = 1, too slow. Instead: fix a zone Z(a, b) of pawn squares and test every pawn step back with ALL other squares of Z blocked. Then the pawns go home independently, and only the king walk between home sets remains (96 and 256 sets, about half a minute each).
- *Closing and count*: the counting tables depend on pawns only through the numbers of dark and light squares and through pawns that end a line. The closing test depends on the pawn squares through the region. A product is possible in the same way: run the test once per skeleton with a zone Z blocked; if it passes, it passes for every pawn set inside Z. The number of pawn sets is then a small sum over file pairs, colours and square colours. Price: |R0| shrinks by |Z| (less room), so Z has to be chosen per skeleton; pawns inside R0 need several zones. One node per pawn set only for the few best king pairs.

## Corrections after the independent check (added by the lead, 27 December; details in tracks/check_v3/REPORT.md)
Verdict: reachability confirmed with corrections, no position removed; count confirmed as a lower bound.
1. First men may stand on locked squares or in a corner next to a king and are still there after the closing. They have to leave later; the engine does this (doors), the text did not say so.
2. The form of lemma B+ with filled squares and "kept men" is not needed: an independent engine settles all 5284 triples with the simple form only.
3. In B+, "R' holds at most 4 men" has to be 6. Harmless.
4. The sampled size of the class as defined here is 1.372e41 +- 0.003e41. The value 1.42e41 belongs to an earlier definition.
5. The closing test was repeated independently for a random sample of 83072 skeletons (0 differences), not for all.
