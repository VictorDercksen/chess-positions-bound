# Track "lower": rigorous lower bound for the number of reachable chess positions
Labels: PROVED (argument here, not in Lean), COMPUTED (program named; exhaustive over what is stated), CONJECTURED, OPEN. Positions as in ChessBound/Rules.lean
(placement, side to move, castling rights, en passant target).

## 0. State
| version | set | count | state |
|---|---|---|---|
| **V0** | 28 men, no pawns, kings enclosed on a1 and a8 | **1533754377168372960248069446605339072** (1.5338e36) | proof complete (sections 1 to 4), computer steps listed in 4 |
| V1 | same class of men, both kings on the edge, 756 ordered pairs of king squares | expected 1e40 to 3e40 | in work, section 6 |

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
for any man that does not attack the king). PROVED from this check and L3.

## 3. Proof of Theorem V0
Free squares: all except the kings, the 6 neighbour squares and the reserved tempo squares. C1 = part covered by L3, S = the rest (the four knight squares b3, c2, b6, c7 and a few squares near the reserved ones).
Step 1. Let p be in V0 with tempo men on lines i (white) and j (black). COMPUTED (v0node.cpp) for all 9 pairs (i, j): L3 holds on C1 (42 to 50 squares) for 20 men, both windows named in the definition are start windows,
and the men on S can be brought into C1 one after the other in a fixed order, whatever they are (all four kinds; knights without stopping on S). So all configurations with the same neighbour men are connected (all men go to C1, then L3).
Step 2. Bring a white rook or queen to h1 and a black one to h8, with g1, g8 empty. White has at least three such men; at most one is the tempo man; one on another neighbour square can be exchanged (L4, checked for all 9 pairs).
From now on they are the tempo men. The same checks hold with g1, h1, g8, h8 reserved (18 free men). Now all six neighbour squares can be exchanged.
Step 3. So p is connected with every configuration with the same men, enclosed kings, a start window and rooks on h1, h8, in particular with the final position of the schedule below; by L1 and L2 the path can be walked from there to p.
A wanted man that stands on another neighbour square is first replaced there by any other own man (at least 3 are free, not on a wrong square colour).
Step 4, schedule. COMPUTED (sched.py, sched0.pkl .. sched4.pkl) for x = 0..4: a sequence of moves from the initial position in which White makes x and Black 4-x captures, all pawn takes pawn, all 12 other pawns promote,
the kings walk to a1, a8 and are enclosed by R a2, B b2, N b1 and R a7, B b7, N b8; the rooks h1, h8 are tempo men. A promoted man has an UNKNOWN kind: every transfer of such a man is checked for all four kinds
(start and end on the same square colour), and for the test "no king attacked" all other unknown men count as queen plus knight. Tempo men: N g1-f3, N g8-f6, later rooks.
Promotion squares: file pairs ab and ef give dark squares for both sides, cd and gh light ones. Each side promotes at least once per pair, so at least 2 dark and 2 light promotions per side. In class F a side has at most 2 promoted bishops of each
square colour, so the promoted kinds can be distributed to the promotions. nw = 12 + x covers 12..16. Final positions have start windows for all kinds (fincheck.py). QED

## 4. What was computed
gc.cpp/gc6b.txt, comp.cpp/comp5.txt (window tables); rl.hpp, v0node.cpp, v0ex.cpp (region, order, exchange for 9 + 1 reserved sets); sched.py (5 schedules); count0.py, cnt.py (exact integers).
**Count.** Generating function over the 6 neighbour squares, 4 knight squares, tempo squares (inclusion and exclusion), two windows, other squares, with the base material condition. Independent Monte Carlo (mc0.py, 4e7 samples): 1.5349e36 +- 0.0018e36.
**Explicit games.** v0test.py builds a proof game for random members of V0 (random side to move) and replays it with rules.py, a transcription of Rules.lean that gives the known perft numbers 20, 400, 8902; 48, 2039, 97862; 14, 191, 2812, 43238; 6, 264, 9467.
First run 148 of 150, second run 94 of 100 members solved (games_v0_*.txt, about 470 plies each). The others are failures of the simple move search, not of the theorem; no contradiction was found.
A game that ends in a member of V0 is verified move by move, so these games do not depend on L3 or L4.

## 5. Gaps of V0
None known. Not formalised in Lean. The window tables and the region check are single programs (tested by bf.cpp, not reimplemented).

## 6. V1 (in work, state 27 Dec 00:50)
Done: king walk (nodes.cpp, steps.txt, graph.py): with the present checks 604 of the 620 ordered pairs of edge squares at distance >= 3 are connected to (a1, a8); the 16 others (classes c1f1, d1e8) are left out.
phaseD.cpp writes classD.txt (up to 4 configurations per class of king pairs: ray limits, region, windows, table of good ray states); classes 1 to 10 of 46 done.
count1.cpp counts one configuration (lower bound, double arithmetic, nonnegative terms); checked against direct sampling mcD.cpp for the class a1h1 (count 1.83e39, sampling 1.98e39).
Open: check of the tempo change per configuration and per node of the walk, the full count, explicit games for V1.
