# Track "lower": rigorous lower bound for the number of reachable chess positions
Labels: PROVED (argument here, not in Lean), COMPUTED (program named; exhaustive over what is stated), CONJECTURED, OPEN. Positions as in ChessBound/Rules.lean
(placement, side to move, castling rights, en passant target).

## 0. State
| version | set | count | state |
|---|---|---|---|
| **V0** | 28 men, no pawns, kings enclosed on a1 and a8 | **1533754377168372960248069446605339072** (1.5338e36) | proof complete, confirmed by a referee (tracks/check_lower/REPORT.md); the five corrections are worked in below |
| **V1** | same class of men, both kings on the edge at distance >= 4, 16 classes of king pairs | lower bound **10578061751927670000000000000000000000000** (1.0578e+40; 31 of 54 configurations summed, count8_all.log; the rest can be added with runcount.sh and sumcount.py); sampled size 1.305e40 | proof in section 6 (given the computations named there), not refereed |

## 1. The sets
**Class F.** 28 men, no pawns, no castling right, no en passant target, either side to move, no king attacked. White has nw men, 12 <= nw <= 16. Each side has at least a queen, two rooks,
two knights, a dark-squared and a light-squared bishop. At most 4 bishops (of both sides together) stand on dark squares, at most 4 on light squares.
These are positions with zero slack: 4 captures, each "pawn takes pawn" inside one of the file pairs ab, cd, ef, gh, and 12 promotions. In bench/public.txt this capture scheme (with pawns allowed) covers
35 percent of all legal positions.

**V0** = positions of class F with: white king a1, black king a8; b1, a2, b2 and b8, a7, b7 are occupied by men that do not attack the neighbouring king (own men, hostile knights,
a hostile bishop on b1, a2 / b8, a7, a hostile rook on b2 / b7); no black knight on b3, c2, no white knight on b6, c7; *tempo men*: a white line piece on b1 (Q, R), a2 (Q, R) or b2 (Q, B) with
an empty square behind it (c1, a3, c3), and the same for Black (c8, a6, c6); one of the windows f1-h4, f5-h8 contains at most 5 men, at most 3 bishops on dark and at most 3 on light squares.

**Theorem V0.** Every position of V0 is reachable. |V0| = 1533754377168372960248069446605339072.

## 2. Tools
**L1 Reversal.** (tracks/exact, T2) If p -> q is a non-capturing move of N, B, R, Q, K without castling, no king is attacked in p and q, and no rights or en passant target exist, then q with the
other side to move -> p with the other side to move is legal. All configurations below have no attacked king.

**L2 Tempo.** A *tempo man* of a side stands on one of two squares u, v and can go to the other one; both squares are used by nobody else. Let H be the graph of configurations of all other
men, edges = single quiet moves that are legal for every state of the tempo men. If X, Y are connected in H, then every (X, tempo states, side to move) is connected with some
(Y, tempo states, side to move): before each wanted move the other side toggles if it has the move. For fixed X the states fall into at most two classes, by the parity of (white tempo state + black tempo state + side
to move), because two toggles in a row change both tempo states. A queen or rook that goes a, b, c, a on three free squares of a line while the other side toggles three times joins both classes. So connection in H gives
connection of all states, if at some X on the way such a triangle exists (it does: in the target configuration of section 3 a queen can be brought to an empty line). PROVED.

**L3 Region lemma.** Let R be a set of squares such that no man standing on R attacks an enclosed king whatever is on R. A *window* is a 3x4 or 4x3 rectangle, its squares outside R are blocked.
(a) COMPUTED (gc.cpp, output gc6b.txt): for each window with at most 4 blocked squares (226 masks up to reflection, all masks), for each multiset of at most 6 men of types Q, R, N, dark B, light B with at most 4 bishops
per colour: G = largest component of the graph of all placements of these (distinguishable) men, moves inside the window. The multiset passes if G has more than half of all placements, more than half of the placements
with any given man on any given square, and for each border strip (outer row or column) and each placement s on the strip more than half of the completions of s are in G. fam(mask) = triples (dark bishops, light
bishops, others) for which all splits of "others" pass. For the free window comp.cpp shows more: with at most 5 men, at most 3 bishops per colour, all placements are connected (no exceptions).
(b) COMPUTED (rl.hpp): a system of windows covering R with families F(w) inside fam such that for all neighbouring windows w, w' (overlap 8 or 9 squares, differences are border strips), every content in F(w), every content
of w' \ w, and every chosen class of man in w, the men can be split into those left on w \ w' and those on the overlap, with the chosen man on the overlap, such that the new content of w' is in F(w').
The two majorities in (a) give one arrangement of the overlap that is good for both windows. So a window with a content in its family ("sparse window") can travel along the system and carry any chosen man.
(c) COMPUTED (rl.hpp, parkOrder): an order s1, s2, ... of squares such that after blocking s1..sk the rest still has such a system, and a chosen man in a sparse window can be put on s(k+1). Rule: on a dark square the next dark
bishop, if none is left the next other man that is not a light bishop, if none is left the square stays empty; same for light squares. The bound on bishops left after k steps is used.
*Conclusion.* If (a)-(c) hold for R and n men, all placements of the same at most n men on R that have a start window (free window of the system with at most 5 men, at most 3 bishops per colour) are connected by moves inside
R: each one leads to the canonical parking that depends only on the multiset. PROVED from (a)-(c).
Independent test (bf.cpp): exact search on R = 4x4 with 6 distinguishable men (12 random multisets, all placements) and 7 men (5 multisets, up to 57.7 million placements): always one component.

**L4 Exchange.** A king is *enclosed* if each neighbour square holds a man that does not attack it, or is the inner square of its own tempo man. Hostile knights never stop at a knight's distance of it. Then no other man can attack it, wherever it stands.
Let c be a neighbour square whose man is not the tempo man. COMPUTED (exch2.hpp, v0ex.cpp): for each pair of kinds of the outgoing man z and the incoming man y there are paths from c into the region and from the region to c
that do not disturb each other, with either an own man as shield on the line king-c or this line free of hostile men, and at least 18 squares more than needed for the other men. So the content of c can be exchanged for any own man (and by reversal
for any man that does not attack the king). PROVED from this check and L3, provided that a spare own man fits the square colours of c and of the shield square. exch2.hpp does not test this (found by the referee). *Colour lemma:* a side has at most 3 bishops of one colour (the other
side has at least one of the at most 4). So if the side has at least 5 free own men (not next to a king, not the tempo man), a man for c can be chosen in at least 2 ways and after that at least one of the other 4 men fits the shield square, whatever man was chosen.
*Shield on a square of S:* such a man goes from C1 to S on the way on which men leave S, reversed, and later comes back the same way (needed for the tempo pairs (a2,b7), (b2,a7), (b2,b7), where a3 to a6 are reserved or in S).

## 3. Proof of Theorem V0
Free squares: all except the kings, the 6 neighbour squares and the reserved tempo squares. C1 = part covered by L3, S = the rest (the four knight squares b3, c2, b6, c7 and a few squares near the reserved ones).
Step 1. Let p be in V0 with tempo men on lines i (white) and j (black). COMPUTED (v0node.cpp) for all 9 pairs (i, j): L3 holds on C1 (42 to 50 squares) for 20 men, both windows named in the definition are start windows,
and the men on S can be brought into C1 one after the other in a fixed order, whatever they are (all four kinds; knights without stopping on S). So all configurations with the same neighbour men are connected (all men go to C1, then L3).
Step 2. Bring a white ROOK to h1 and a black ROOK to h8, with g1, g8 empty (not a queen: a hostile queen on h8 attacks a1 as soon as b2 is opened). Each side has two rooks; at most one is the tempo man; the other one is free or can be exchanged out (L4, checked for all 9 pairs).
With rooks on h1/g1 and h8/g8 the diagonals of b2 and b7 need no shield, only squares free of hostile men; a2 and a7 need a shield, which exists for each class of spare man (referee, exch.py, 1008 cases).
From now on they are the tempo men. The same checks hold with g1, h1, g8, h8 reserved (18 free men). Now all six neighbour squares can be exchanged.
Step 3. So p is connected with every configuration with the same men, enclosed kings, a start window and rooks on h1, h8, in particular with the final position of the schedule below; by L1 and L2 the path can be walked from there to p.
Hostile men next to a king are replaced first. Then a side has at least 11 men besides the king, 1 tempo man and only own men next to its king (3), so at least 7 free men. Before that, in the worst case, 6 of its men stand next to the kings and at least 4 are free: at most 3 have the wrong
colour, one fits and 3 remain for the shield. A wanted man that stands on another neighbour square is first replaced there by another own man.
Step 4, schedule. COMPUTED (sched.py, sched0.pkl .. sched4.pkl) for x = 0..4: a sequence of moves from the initial position in which White makes x and Black 4-x captures, all pawn takes pawn, all 12 other pawns promote,
the kings walk to a1, a8 and are enclosed by R a2, B b2, N b1 and R a7, B b7, N b8; the rooks h1, h8 are tempo men. A promoted man has an UNKNOWN kind: every transfer of such a man is checked for all four kinds
(start and end on the same square colour), and for the test "no king attacked" all other unknown men count as queen plus knight. Tempo men: N g1-f3, N g8-f6, later rooks.
Promotion squares: file pairs ab and ef give dark squares for both sides, cd and gh light ones. Each side promotes at least once per pair, so at least 2 dark and 2 light promotions per side. In class F a side has at most 2 promoted bishops of each
square colour, so the promoted kinds can be distributed to the promotions. nw = 12 + x covers 12..16. Final positions have start windows for all kinds (fincheck.py). QED

## 4. What was computed
gc.cpp/gc6b.txt, comp.cpp/comp5.txt (window tables); rl.hpp, v0node.cpp, v0ex.cpp (region, order, exchange for 9 + 1 reserved sets); sched.py (5 schedules); count0.py, cnt.py (exact integers).
**Count.** Generating function over the 6 neighbour squares, 4 knight squares, tempo squares (inclusion and exclusion), two windows, other squares, with the base material condition. Independent Monte Carlo (mc0.py, 4e7 samples): 1.5349e36 +- 0.0018e36.
**Explicit games.** v0test.py builds a proof game for random members of V0 (random side to move) and replays it with rules.py, a transcription of Rules.lean that gives the known perft numbers 20, 400, 8902; 48, 2039, 97862; 14, 191, 2812, 43238; 6, 264, 9467.
First run 138 of 150 (148 after retries of the failures with an improved search), second run 94 of 100 (games_v0_*.txt, about 470 plies each). 7 of the 243 distinct targets lie outside V0 (both windows hold more than 5 men; they were sampled from an older definition with a third window), so 236 are games for
members of V0. The referee's own programs reached 490 of 490 members. The failures are failures of the simple move search, not of the theorem; no contradiction was found.
A game that ends in a member of V0 is verified move by move, so these games do not depend on L3 or L4.

## 5. Gaps of V0
None known. Not formalised in Lean. The window tables and the region check were reimplemented by the referee with the same result (gc6b.txt lacks 2 triples that pass, mask 280: 0,2,4 and mask 394: 2,1,3; this is on the safe side).

## 6. V1: both kings on the edge
### 6.0 What the referee's points mean for V1
The first proof of V1 used exch2.hpp and had the gap of point 2 (colour of the shield man) and of point 4 (number of spare men; in the worst case 0 were left). Repairs: the exchange test was rewritten with shield colours (exch3.hpp), the king walk was rebuilt on a normal form in which each side has at least
5 free men (phase E), the classes in which this fails were removed, and in the classes with a king on a b1-type square each side must have at least 12 men besides the king. Point 1: a queen as tempo man is allowed for, because reserved squares count as a hostile end of a line; where a queen is needed elsewhere the
tempo man is changed to a rook. Point 3: shields on squares of S are placed as in L4. A counting error was found on the way: count5 dropped some terms of negative weight; all numbers of that program are void, count8 is the corrected one.

### 6.1 Definition
V1 = positions of class F with both kings on the edge that satisfy, after a symmetry of the board and possibly exchange of the colours, the conditions of the first fitting *configuration* in the file classV1.txt for one of the 16 *start classes* of king pairs
a1g1 a1h1 a1h2 a1h4 a1h5 a1h7 a1h8 b1h2 b1h4 b1h5 b1h7 b1b8 b1d8 b1e8 b1g8 d1h5. (No pawns, so nothing depends on the direction of the board; the symmetry is the first one in the order used by mem1.cpp, function member, which is the executable definition.)
In the 8 classes that start with b1 each side has at least 12 men besides the king. For kings a, b a configuration gives:
- *ray limits*: a number L for each line of each king. Box(a) = squares of the lines of a up to their limits. Box(a) and Box(b) are disjoint, and no box contains a neighbour of the other king.
- a region C0 (17 to 36 squares) without squares of the boxes, neighbours or knight squares of the kings, a number A0, and 1 to 3 disjoint free windows inside C0.
- two tables of permitted *ray states*. The state of a line: "0" the first man is next to the king, or is an own line piece within L that can slide next to it; "j" (2..L) the first man stands at distance j, does not attack and is not such a
  line piece; "8" the whole line is empty (only if L is the full length). g = first line with a tempo man (own line piece at distance >= 2, or at distance 1 with an empty square behind it, L >= 2). Each table row has u = number of fillings,
  u1 of them possible only with kinds acc, and a set X of squares.
Conditions: the state of each king is in its table; no hostile knight at knight's distance of a king; the number of men in C0 is at most A0 - |Xa| - |Xb|; one of the windows has at most 5 men, at most 3 dark and 3 light bishops; for each side the queens, rooks and knights in C0 are enough
for the u fillings (u1 of them of kinds acc) with a queen or rook left over. "First fitting" = first configuration whose two tables accept the position.

**Theorem V1.** Every position of V1 is reachable, and |V1| is at least the integer in the state table (more than 1.05e40).

### 6.2 Proof that V1 is reachable
Phase A, contraction. Each own line piece that is first on its line within the limit slides next to its king (the tempo man first, it then toggles between the two squares next to the king). The squares passed are empty. Nothing else changes for
either king: every line of a is closed inside Box(a) by its first man (or is empty to the edge), and Box(a), Box(b) are disjoint, so no moved man was or becomes a man on a line of the other king.
Phase B, region C0. L3 (computed for each C0: rl.hpp, RL, parking order for A0 men) makes all placements of the men in C0 available. No man in C0 can attack a king.
Phase C, fillings (phase.hpp, function fillWith). First the unknown men on X are brought into C0 one after the other (checked for all four kinds, not stopping on lines of the king or on knight squares of a king). Then for each empty neighbour square of a a queen, rook or knight
of its colour goes there from C0, passing only squares known to be empty; checked for each of the three kinds, or for the kinds acc. In the stage for a all of Box(b) is treated as blocked, in the stage for b all neighbours of a and all possible tempo squares of a. A *closed corner* (a corner that touches
only the king and its neighbours, a1 for a king on b1) may stay empty: only a knight could enter it and it is reserved. After this both kings are enclosed.
Phase D, region C1 (COMPUTED, links4.cpp part 3: 54 configurations, 557 pairs of tempo lines, 0 failures). C1 = L3 region outside the kings, their neighbours, their knight squares and the two tempo squares, for all free men, with a start window common with C0. Men on squares from which some kind cannot leave stay there.
Then a rook or queen of each side (left over by the condition) goes to a *tempo domino* (two adjacent squares that stay reserved) of the king-pair node, for which every man can leave every square. Now all men are free except the neighbours of the kings, the tempo men and men in closed corners.
COMPUTED (links4.cpp part 1): at each of the 33 nodes used below all tempo dominoes in use can be changed into each other; (part 2): a tempo queen can be replaced by a rook.
Phase E1, normal form. *Normal form*: all neighbour squares of both kings except closed corners hold own men of that king. COMPUTED (walk4.cpp, allEx, for each start class): each such square can be exchanged for every kind of leaving man (own or hostile) and every kind of entering own man; for each pair of kinds a colour of the shield
square is found, or no shield is needed (exch3.hpp; the shield is never on a knight square of the other king). By the colour lemma of L4 this works whenever the side has at least 5 free men. This is always so: let n be the number of men of a side besides the king, n + n' = 26, at most 10 neighbour squares, so the free men of both sides
together are at least 26 - 2 - 10 = 14 and one side has at least 7. If a hostile man stands next to its king, it makes the exchange. If not, no man of the other side stands next to its king except in a closed corner; then the other side has at least n' - 1 - 4 - 1 free men before each of its own exchanges, which is >= 5 for n' >= 11.
In normal form a side has at least n - 1 - 5 - c free men, c = 1 if one of its men stands in the closed corner of the other king. The class a1h2 has one closed corner (h1), next to it only the king h2, the other king a1 has 3 neighbours: at least 11 - 1 - 3 - 1 = 6 and 11 - 1 - 5 = 5. The other classes with a1 and d1h5 have no closed corner
except a1g1 and a1h7, which are of the same type as a1h2. The classes with b1 have n >= 12, so at least 12 - 1 - 5 - 1 = 5. So all arrangements in normal form are connected with each other.
*Assignment*: from now on each side keeps two knights N1, N2, a rook T (tempo), a queen Q and a rook R2 apart. All other neighbour squares can be filled without N2, Q: a side has at least 11 - 5 = 6 further men, at most two of them in closed corners; with R2 these are 5 men for at most 4 squares on the second row (at most 2 per colour), at most 3 of them have
the wrong colour for a given square, so by Hall's condition they can be assigned. For both kings N1 goes to the edge neighbour in the direction of the walk, Q to the edge neighbour behind (if that is not a closed corner).
Phase E2, king walk (COMPUTED, walk4.cpp, walk4b.cpp, walk4c.cpp: steps4*.txt, 187 steps up to symmetry; used ones: walkplan.txt). Step of king a to the next edge square a2, distance to the other king always >= 4, so no neighbour square of one king is at knight's distance of the other. (i) N2 goes to the next edge square behind a2 and a further man to the new
second-row square (checked: the first can be entered by a knight, the second by every kind). (ii) N1 jumps from a2 into the region; the line from a over a2 is closed by N2 (checked: landing square, common start window of both regions, room). (iii) No hostile knight stands at knight's distance of a2 (arrangement of the region); the king goes to a2. Every line of a2 is closed by a
neighbour or, over the empty square a, by Q behind it. (iv) Q slides to a. If the square behind a is a closed corner (a = b1), Q enters a from the region instead (checked), if a itself is a closed corner it stays empty. The new position has the same form with N1 and N2 exchanged. Into a corner the king goes in the same way, without (i).
A king next to a closed corner that may hold an unknown man never starts towards this corner (path5.py); after its first step the corner is an ordinary square.
Phase E3, plan (path5.py, walkplan.txt): from each of the 16 start classes such steps, with new normal forms where the plan says so (at classes for which E1 is computed), lead to two kings in corners on a common side, that is (a1, a8) up to symmetry, with the tempo domino h1/g1, h8/g8 of section 3 linked.
Phase F. At (a1, a8) section 3 applies. By L1 and L2 the whole path can be walked backwards, with either side to move at the end. QED (given the computations)

### 6.3 Count
count8.cpp. For each configuration the number of positions is a sum over ray states, men on the lines, and distributions of the other men over C0 and the rest. The result is a LOWER bound for the size of the set, for three reasons:
(1) "no hostile knight at knight's distance" is handled by inclusion and exclusion cut after the first order (Bonferroni, lower bound); (2) the condition on queens, rooks and knights in C0 enters by the smallest conditional probability over all material distributions;
(3) a few cases (line man next to the king with an occupied square of C0 behind it) are left out. Positions accepted by an earlier configuration of the same class are excluded. Arithmetic: 64-bit floating point; subtractions occur in the first order term and for "square behind is not empty".
Rounding: with all signs made positive the sum is at most 4.4 times the value (count8abs.cpp, configurations 8 and 12), there are fewer than 1e9 operations on any path, so the a priori relative error is below 4.4 * 1e9 * 1.2e-16 < 1e-6; this is subtracted. Extended precision (count8ld.cpp, configuration 8) agrees to 3e-15.
The integer in the state table is the sum over the configurations counted so far, minus this allowance (sumcount.py). It is a lower bound for |V1|, not its exact value; an exact value of |V1| was not computed.
Result: see count8_all.log (one line per configuration, field value; the sum is the bound).
Independent check of the definition and the size (COMPUTED, mem1.cpp: direct sampling of the definition, 314723653 random placements, 60000 members): |V1| = 1.3054e40 +- 0.0053e40. For each configuration the count is below the sampled value within the error.

### 6.4 Tests
*Labels.* mem1.cpp on the 500000 positions of bench/public.txt: 2 members of V1 (configurations 8 and 48), both with label L. No member with another label. The expected number is about 1, so this test is weak.
*Explicit games.* v1test.py, v1testb.py: random members of V1 (sV1_5.txt, sampled with the final definition), random side to move; the game is built (own simple solver, not the moves of the proof) and replayed from the initial position with rules.py. First run: 11 of 23, second run (fewer tries per target): 104 of 228. So 115 of 251 targets reached,
replayed again by replay.py (115 distinct positions, 400 to 1168 plies). 36 more games of an earlier run (games_v1_1.txt) end in V1 as now defined, 18 of that run do not (older definition). Together 151 games for members of V1. The other targets are failures of the solver (mostly: no man found for a corner next to a king); they say nothing
about the theorem in either direction.

## 7. Status of V1 and gaps
Complete: definition (executable), proof text, all computations named in 6.2 (links4_nodes.log, links4_conf.log, walk4.log, walkplan.txt), count, sampling check, games.
Open points: (1) the programs for V1 (region tables in classV1.txt with phaseD.cpp, exch3, walk4, links4, path5, count8) have no second implementation; only V0 was refereed. (2) The count is in 64-bit floating point with an a priori error allowance, not interval arithmetic; the factor 4.4 was measured for 2 configurations only. The bound is about 0.8 of the sampled size, so a rounding error could not matter for the statement "more than 10^40" unless the program is wrong.
(3) The assignment and colour arguments of phase E1 are done by hand. (4) The converse is not claimed: positions outside V1 are not said to be unreachable. (5) Classes with stuck squares at the start (a1e1, a1f1, a1h3, a1h6, b1h3, b1c8, c1.. and others in classV1.txt) are left out; by the older, slightly too large count they would add about 0.3e40 (estimate).

## 8. Earlier lower bounds (brief search)
Opened: arXiv 2112.09386v2 (Gourion): upper bound 3.7422e37 for positions without promotion, no lower bound. Wikipedia "Shannon number": estimates and upper bounds for positions, no proved lower bound. arXiv 2604.06189 (shogi) cites proved lower bounds for shogi, 4.65e62 (Shinoda) and 2.45e64 (Miyako et al.), obtained by counting patterns of
reachable positions, the same principle as here. No proved lower bound for chess was found; this is a brief search, not a proof that none exists.

## 9. Lean plan
Order by cost. (a) Rules lemmas: L1 (reversal of a quiet move without rights and en passant target) by unfolding the move relation; L2 as a statement on an abstract graph with two toggles. (b) V0 schedule: five explicit games with the promoted kinds as parameters. Simplest form: kernel replay (decide) of one move list per kind class, or a lemma "transfer of an
unknown man" with a finite check over 4 kinds. (c) L3: do not port the window graphs. State the majority property of a window table as a certificate: for each window and content a list of paths would be too large (101474 contents); better a verified checker in Lean (union-find or breadth first search on bit masks, compiled, native_decide or a proved
checker run by the kernel for a reduced family). A cheaper variant for V0: a smaller region argument with 5-man windows only and at most 14 free men, if the set may shrink. (d) L4 and the order for S: finite checks by decide on 64-bit masks. (e) Count of V0: the generating function as a sum over finite types, or an injection from a product set with a simple closed
formula (smaller but easy). Suggested first target: the subset of V0 with rooks a2, a7, bishops b2, b7, knights b1, b8 fixed; it needs only L1, L2, L3 and the schedule, no L4. Its size is not computed here. V1 in Lean only after V0.

## 10. Next step: V2, towards 10^44
Where the mass is (estimates from bench/public.txt, share of samples labelled L; ESTIMATES, not bounds):
| class of positions | size |
|---|---|
| no pawns, 28 men, no check, both kings on the edge | 8.7e41 (V1 covers 1.3e40 of it) |
| same, kings anywhere | 2.8e42 |
| at most 2 (3) pawns, kings on the edge, no check | 1.2e43 (1.9e43) |
| 28 men, pair scheme (pawn takes pawn inside ab, cd, ef, gh), any pawns, no check | 7.0e43 |
| same with checks allowed | 1.67e44 |
| 28 men, full base material | 1.93e44 |
| 27 men | 1.6e44 |
| all legal positions without check / with one checking man | 2.05e44 / 2.58e44 |
So 10^43 needs pawns, 10^44 needs positions in check as well or the 27 men classes. Steps and new lemmas:
1. **Typed windows** (gain up to 60 times inside the no-pawn class). V1 loses most by demanding that no region man can stand on a line of a king. New lemma: L3 for windows in which some squares are forbidden as stops for hostile Q/R, hostile Q/B or hostile knights (they may pass), kinds and colours kept apart. The window tables have to be recomputed with 9 kinds of men
   (5 kinds, 2 colours, bishops only by square colour) and masks per kind. Then no enclosure is needed for quiet positions and most positions without check would be covered if at least one window is sparse. Expected: 3e41 to 8e41 for edge kings.
2. **Interior kings.** The king walk leaves the edge: 8 neighbours, 3 new squares per diagonal step, up to 11 own men needed with tempo man, so the enclosure must use hostile men that do not attack, or typed windows from step 1 (preferred). Expected: 1e42 to 2.5e42 without pawns.
3. **Pawns.** A final pawn is an obstacle that never moves back. Schedule: all promotions first, kings and pieces parked, then the remaining pawns are pushed to their final squares last, in an order found by a search in a macro graph (state = pawn squares, region connected or not). New lemma: L3 regions with pawns as blocked squares; blocked pawn pairs can cut the board, so a region
   certificate per pawn structure is needed (counted by transfer over files). Pawn structures: only those of the pair scheme, one capture per pair, 16 - 4 captured pawns split into promoted ones and remaining ones. Expected: 1e43 with at most 3 pawns, up to 5e43 with any number.
4. **Checks.** Lemma U: if in q the side to move is in check by one man m, and m has a square from which it did not attack the king (a quiet move back, or a promotion or capture undone), and the position before is in V2, then q is reachable. This maps each check position to a member of V2, no new geometry. Expected: factor about 2.4, from 5e43 to about 1.2e44.
5. **27 men** (5 captures, more capture schemes, slack one) and material without the full base set. Expected: another 5e43 to 1e44.
Milestones: 10^41 by step 1 alone, 10^43 by steps 1 to 3, 10^44 only if steps 1 to 4 all succeed with little loss. The expected sizes are CONJECTURED.

## 11. Corrections after the independent check of V1 (added by the lead, 27 December; details in tracks/check_v1/REPORT.md)
Verdict: confirmed with corrections; the set V1 and the number are unchanged.
1. Phases E3 and F: "(a1, a8) up to symmetry" is not enough, because the initial position is not symmetric. Section 3 gives only White's king on a1 and Black's on a8. Repair (COMPUTED by the referee):
   one king walks from a1 to h1 while the other stays on a8. With reversal and the symmetries of the board this connects all 8 ordered pairs of corners on a common side.
2. The definition in 6.1 needs the file format of classV1.txt and the condition that BOTH sides have a tempo man.
3. The empty window (no man in it) was skipped by rl.hpp; the referee's check includes it.
4. After the step b1 to c1 the corner a1 is an ordinary square only when the king has reached d1.
5. Phase D: for tempo lines c3/f5 and d3/f5 with a king on h7 some men have to be parked on squares of S first.
6. The valid log for the tempo links is links4_conf.log.
Exact counts by the referee for 5 of the 31 configurations are above the values used here; for the others only sampling supports the count.
