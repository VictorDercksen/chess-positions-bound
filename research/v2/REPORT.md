# Track "v2": a simpler main lemma and a larger class of reachable positions
Labels: PROVED (argument here plus the finite checks named), COMPUTED (program, exhaustive over what is stated), ESTIMATE (random sample), CONJECTURED. Nothing here is in Lean, nothing was refereed.

## 0. State
| item | value | label |
|---|---|---|
| goal | above 1e42 | **NOT reached** |
| **V2q**: quiet positions, 18 classes of king pairs, both kings on the edge | at least **74565000000000000000000000000000000000000** (7.4565e40) | reachability PROVED (sections 3 to 5; finite checks by program, no second implementation, not refereed); lower bound for the size COMPUTED in double precision with an a priori error bound (section 6) |
| sampled size of V2q (without the condition "good placement") | 8.82e+40 | ESTIMATE |
| explicit games to members of V2q | 353 (of 358 replayed games; 650 random targets tried) | COMPUTED, replayed with two independent rules programs |
| labels of all members in bench/public.txt | V2q: 8 of 8 are L; V2c: 4 of 4 are L | COMPUTED |

Where it stops and why: section 9.

## 1. The two ideas compared
(a) Typed windows on the whole board: if an adversary chooses the men on a strip, men that may not stop on a king's line cannot be unloaded there and the window fills up. With windows of at most 4 men the sampled coverage was 0 of 60 (e1.cpp). Not pursued.
(b) Quiet moves: freeze the FIRST man on each line of each king. Then no other man matters for the kings, and all other men can move on squares that no king sees. In samples 85 / 61 / 40 percent of class F (0 / 1 / 2 kings off the edge) then have a linked region of completely FREE windows
with a sparse window in it (e5.cpp). Chosen: (b), with a new window lemma in place of L2 (tempo) and L3 (region).

## 2. Definition of V2q
Class F as in tracks/lower (28 men, no pawns, no rights, no check, base material, at most 4 bishops per square colour, 12 to 16 white men), and each side has at least 7 queens, rooks and knights, at most 6 of them knights.
1. The king pair is, up to the 8 symmetries and exchange of colours, one of 18 (if several symmetries fit, the first in the order of samp2.cpp counts; this only matters for point 7): a1e1 a1f1 a1g1 a1h1 a1h2 a1h3 a1h4 a1h8 b1f1 b1g1 b1h2 b1h3 b1h4 b1b8 b1c8 c1h3 c1c8 d1h5 (pairs18.txt).
2. G = first men on the lines of both kings. *Seen* squares = empty squares between a king and its first man. N* = squares at knight's distance of a king.
3. *Free window* = 3x4 or 4x3 rectangle without king, man of G, seen square, N* square. Linked = 9 common squares. R = largest linked union (first in program order). Condition: 26 - |G| <= |R| - 8.
4. *Clearing*: a square z (not king, G, seen, R) is cleared if a man on z, of either colour and any kind, has a path into R by single moves over cleared, seen and R squares, never stopping where it attacks the hostile king. Repeat. Z = R + cleared squares at the start.
5. *Closing*: while a neighbour square s of a king is empty (corners excepted): choose an s that an own man from R can reach in the same sense and from which he can shuttle to another square outside R, for each of Q, R, N if possible, otherwise for Q and N, otherwise for Q and R. Freeze s,
   clear first men that are now hidden, recompute R. Condition: this ends with all these neighbours occupied. m, h, o = number of closings of a side, of those of type (Q, N), of those of type (Q, R).
6. For each side, among its men on Z in the given position: Q + R + N >= m + 1, Q + N >= h, Q + R >= o + 1.
7. One of two fixed disjoint windows of R (or the only one) holds at most 6 men, among them a white and a black man of kind Q, R, N, not all of them knights, at most 2 bishops per square colour, in a *good* placement (section 3).
Points 3 to 5 depend only on kings and first men; 6 and 7 are numbers. Executable: goods.hpp and member0 in samp2.cpp. Data: 18 king pairs and the window table. V1 needed 54 configurations with state tables (1.4 MB).

**Theorem V2.** Every position of V2q, with either side to move, is reachable. |V2q| >= 74565000000000000000000000000000000000000.

## 3. Window lemma (COMPUTED, finite). Can be used as a tool elsewhere
**Setting.** A 3x4 or 4x3 window whose 12 squares are free of kings, pawns and frozen men. At most 6 men (Q, R, B, N of both colours) stand in it. Moves are quiet moves that stay inside the window; the colours STRICTLY alternate. Nothing outside matters, provided that (H) no man standing anywhere in the window attacks a king and no man
in the window is needed as a shield. Queens are treated as rooks (type O): more moves only enlarge the components.
A placement is *good* if both states (placement, White to move) and (placement, Black to move) lie in the main strongly connected component of its content, and this component has more than half of the placements. So from a good placement every good placement of the same content can be reached, with either side to move at both ends.
*Outside tempo of White*: White may also pass (he has a man outside the window that can go back and forth without giving check and without opening a line). *Good* for this game is defined in the same way. Black: exchange the colours.
*Base pair*: one white and one black man, NOT two bishops of the same square colour and NOT two knights.
C(pair) = all contents that hold the pair and at most 4 other men, among the others at most 2 dark-squared and at most 2 light-squared bishops (429 contents by type). C'(y) = all contents with a black man y and at most 5 other men, among the others at most 2 + 2 bishops (981).
The programs compute the greatest families closed under W1; the results have 429 and 981 members, which is the number of ALL contents of this description, so the families need no list. (Pair of two knights: the same holds for the 414 contents that also hold a man that is no knight.)
**W1 travel.** Let w, w' be windows with 9 common squares, w in a good placement with content in C(pair). Let the 3 squares of w' \ w hold any men (any kinds, any number of bishops in the whole position). Then moves inside w lead to a placement in which some men besides the pair stand on w \ w', and the men on w' form a content in C(pair) in a good placement
for w'. The same with C'(y) and outside tempo, y staying in the window. *Test*: for each content, strip type and strip content there is a set L of men to be left such that (largest share of good completions over the placements of L on w \ w') + (smallest share over the placements of the given men on w' \ w) > 1; both shares refer to the placements of the same men
on the 9 common squares, so one placement is good for both windows. The two strips always have the same colours (2 + 1 or 1 + 2). 0 failures.
**W2 parking.** Let T be a set of squares of w' \ w, T' the men on T, and let w hold, besides the pair, a man e such that T' and e together fit on squares of T by square colour. Then moves inside w, then w', then w lead to a state with window w, content in C(pair), and one man more on T. While travelling (W1), the window can always keep some man that fits on a dark square (or: on a light square), if it has one
besides the pair. 187566 cases per pair, 0 failures.
**W3 entering.** Content c with at most 4 men, a base pair, others at most 2 + 2 bishops; x a man of any kind that enters from outside on a cell l of the window (right colour for a bishop); at most 3 bishops of one square colour in c + x. Then there is a good placement of c with l empty in which the base man of the colour opposite to x can go back and forth between two cells (not l), such that
with x on l both placements are good for c + x; and c + x lies in C(pair') for some base pair in it. 41688 cases, 0 failures.
**W4 leaving.** Content c with at most 6 men and base pair (x, y) as in C(pair) (or x, y knights and a man that is no knight); x any of Q, R, N, B; e any cell (right colour for a bishop). Then there is a good placement with x on e that is, after x has left, good for the game with outside tempo of x's colour. 12636 cases for O and N, 6318 for B; all failures have an invalid pair or knights only.
**W5 new partner.** Outside tempo of White, window with black y, content in C'(y). If it moves (W1) to a window where a white man w stands such that (w, y) is a base pair, a content of C(w, y) is reached at once, in a placement good for the alternating game. 209934 cases per kind of y; 0 failures among those with a valid partner (rt_ext_final.txt).

| file | content | made by |
|---|---|---|
| wt.txt | alternating game: line "content, placements, good placements, n", then n lines "strip (0 left column, 1 right column, 2 bottom row), men on the strip, number of completions, least and largest number of good completions". Content = numbers of wO wD wL wN bO bD bL bN (D dark, L light bishop), cell (0,0) dark; one representative under exchange of colours and mirror image | wl2.cpp (arguments 2 6) |
| wtx.txt | the same with outside tempo of White, one representative under the mirror image | wlx.cpp (1 6) |
| fam_final.txt | the families C(pair): pair (two digits, place in the list above), content, placements, good placements | famexp.cpp (9 9 0 2) |
| gamma.txt | least share of good placements for a window with given numbers of white, black Q/R/N and bishops | python part in mkgamma.py |
Checks: W1 and W2 rt_pk2.cpp (arguments 9 9 0 2; the last one is the bound 2 for bishops), log rt_pk_final.txt, W1 with outside tempo and W5 clx5.cpp (9 9; log rt_ext_final.txt), W3 e1chk2.cpp (4; log e1chk2.txt), W4 e1y.cpp (6 0, 6 3, 6 1). All together below 20 minutes on one core. No second implementation exists.
W1 to W5 replace the tempo lemma L2 and the region lemma L3 of V0: no tempo men, no blocked windows, no parking order per region.

## 4. Region theorem (PROVED from section 3). Can be used as a tool elsewhere
**Hypotheses.** (R1) R is the union of windows w_1, ..., w_K as in section 3, connected through pairs with 9 common squares. (R2) Frozen men, kings and pawns stand outside R and do not move. (R3) No man of any kind and colour attacks a king from any square of R, and no king line that is open up to its first frozen man passes through R. (R4) All men on R are Q, R, B, N; n is their number.
(R5) One window is in a good placement with a content in C(pair). In (B), (C): R holds, with the entering man, at most 4 bishops of each square colour. There are no castling rights and no en passant target.
**(A)** *Any man x of R can be brought as a base man into any window.* Travel (W1) to a window that contains x; form a base pair from x and one of the two base men of the other colour, or keep the knights pair with the third man; travel on. No condition on n or on bishops.
**(B)** *If n <= |R| - 8, then for every window w a state is reached in which w holds a base pair and at most 2 other men. If n <= |R| - 9, then at most 1 other man, or only bishops of one square colour, at most 2 of them, and at most 1 if R holds at most 3 bishops of this colour.* Order the windows w_1 = w, ..., w_K so that each is linked with an earlier one. For k = K, ..., 2 let T_k be the
squares of w_k that lie in no earlier window; they lie in the strip between w_k and its parent. While T_k has room for one more of the men of w_1 + ... + w_k besides the pair (after rearranging the men on T_k), bring one (W1, W2). If every T_k gets full, |R| - 12 men are parked and n - 2 - (|R| - 12) <= 2 are left. Otherwise from some point on only bishops of one square colour are left besides the pair. If R has 3 or 4 bishops of
that colour, one of them is made a base man first by (A); so at most 3 (2 if R has only 3) are left. T_2 is a full strip of 3 squares and has squares of both colours, so it takes at least one of them: at most 2 (1) are left. QED
**(C)** *Absorbing.* Let n + 1 <= |R| - 8 and let a man x stand outside R, not needed as a shield. If x has a sequence of quiet moves over squares known to be empty, never attacking the hostile king, whose last move ends on R (the first square of R on its way), then x can be taken into R and (R5) holds again. Proof: (B) for a window that contains the landing square; before the move at most n <= |R| - 9, so if all T_k are full only 1 man is left
besides the pair, otherwise see (B); W3. The other side goes back and forth inside the window while x moves.
**(D)** *Sending out.* Let x be a man on R and let x have a sequence of quiet moves, starting on some square of R, over squares outside R known to be empty, never attacking the hostile king, to a square s; let there be a square s' outside R so that x can also go back and forth between s and s' without attacking the hostile king. If R without x still holds two men that form a base pair (or two knights and a third man that is no knight), then x can be sent to s and (R5)
holds again for the men left on R. Proof: (A), W4; the moves of x are the outside tempo; then travel with the other base man (W1 for C'), if needed exchange him for another man of his colour in the window, and W5. No condition on n.
In (C) and (D) x may be of unknown kind: then the path must exist for every kind it can have. A slide never needs to pass R: x enters on the first R square of the line and starts from the last one.
**Use.** Everything is an alternating sequence of quiet legal moves without check. By L1 (tracks/lower): if p with the other side to move leads in this way to h, and h is reachable with either side to move, then p with side s to move is reachable.

## 5. Proof of Theorem V2
*Controlled state* (eng.hpp): frozen men, seen squares, unknown squares (perhaps occupied by a man of unknown kind), region R. Invariant, tested after each step (function safe): each line of a king meets, after squares known to be empty, a frozen man known not to attack that king, or the other king, or the edge. A first man of
the hostile colour is no Q, R (no Q, B on diagonals). Every absorption is checked for each colour and kind the man can have, every sending out for each kind named.
**Stage 1, closing** (goodS, run for every skeleton). Uses only (C) and (D). Point 6 gives the men: demands o + 1 from {Q, R}, h from {Q, N}, the rest from {Q, R, N}; by Hall's condition they can be met together, and one queen or rook of each side stays on R, so a valid pair always exists.
**Stage 2, own men** (enc, exchange in ops.hpp; subs2.cpp, subs2.txt). Now all neighbours (corners excepted) are occupied by men that do not attack their king; nothing else is known. All other squares are absorbed, or their men are *locked* but hidden. *Exchange* of a neighbour s: an own Q, R or N goes to a shield square on the line behind s (not needed if this
line is known to be empty), the man on s leaves, the shield steps back to s or a second own man fills s. An own Q, R, N already on s counts as own. A locked man leaves through a door opened by an exchange; the door may depend on his kind.
COMPUTED: from every state (every subset of own neighbours, up to 1156 states per class) each colour with unknown neighbours has a feasible exchange or door, and in the end every locked man can leave. *Enough men*: an exchange needs two own men of kind Q, R, N on R. F has at most 8 bishops, so at least 18 men are Q, R, N. If neither colour had two on R,
at least 16 of them would be frozen or locked; there are at most 12 (subs2.txt). If only one colour has unknown neighbours, its own frozen men + all locked men are at most 5 (subs2.txt), so two of its 7 are on R. A partner for the pair: at least 13 men stay on R and there are at most 12 knights, so R holds a man that is no knight. If a colour has no man left on R besides
the one that is sent, then at least 10 of its men are frozen or locked, the other colour has at most 2 there and goes on instead.
**Stage 3, king walk** (walkraw.cpp, walkraw.log). Step of a king from k to t, distance to the other king >= 4, both kings on the edge: a knight is exchanged to t; the new neighbours get own men; the knight leaves t; R gives up the knight squares of t; the king steps; the knight fills k; the old neighbours are absorbed. If the condition on n fails, up to 4 bishops
(each side has one per square colour) are first sent to squares outside R. Own men Q, R, N needed: 5 + 2 = 7. COMPUTED: these steps connect 436 ordered king pairs with white a1, black a8, among them ALL images of the 18 classes under the 8 symmetries and the exchange of colours (stages 1 and 2 have these symmetries, stage 4 needs white a1, black a8).
This matters, because the initial position is not symmetric; "(a1, a8) up to symmetry" (V1, phase F) is not enough. The referee of V1 found the same gap and closed it with a walk a1 to h1 (tracks/check_v1, plan.log); that repair is not used here.
**Stage 4** (final.cpp). Kings a1, a8, neighbours own Q, R, N: a queen or rook goes to a2 and to a7, a3 and a6 are emptied; |R| = 44, at most 20 men on it, window f1-h4 belongs to R and by (B) gets at most 4 men with at most 3 bishops per square colour. All squares outside R are empty. This is a member of V0, whose reachability was refereed. QED for V2q.

## 6. Count
enumX.cpp runs over all skeletons (kings and first men) of each class, 84568 to 2.5 million, applies points 3 to 5, and groups the verified ones by the numbers that matter: allowed kinds and square colours of the first men, uncleared squares, dark and light squares of Z, N* squares in Z, m, h, o. v2countX.cpp counts the labelled placements of a group: sum over the
labels of the first men (state: base men seen, knights, bishops, whites), a closed formula for the men on Z, and strings over {Q, R, N} that satisfy point 6. The result is a LOWER bound, not the exact size:
(1) hostile knights on N* squares: all placements minus the sum over the single squares (Bonferroni); (2) good placements: smallest share over the possible kinds (gamma.txt, 0.8406 to 1), and the case "only knights in the window" is over-subtracted; (3) light groups (V2q: 0 to 5 percent of the skeleton weight, 49 percent in d1h5) and groups with more than 2 uncleared squares are left out.
Double precision. All terms are positive except in one formula 2A - B with 0 <= B <= A (so at least A) and in the final difference (negative part at most 0.4 of the positive part). Fewer than 1e8 operations on any path, so the relative error is below 1e8 * 3 * 3 * 1.2e-16 < 2e-7; the bound is the sum 7.45651471e40 rounded down to 5 digits (relative margin 1.9e-6). This is an a priori bound, not interval arithmetic.
| class | V2q, lower bound | V2c, lower bound | V2q sampled | V2c sampled |
|---|---|---|---|---|
| a1e1 | 5.141e+39 | 1.157e+39 | 6.07e+39 +- 2e+38 | 1.28e+39 +- 7e+37 |
| a1f1 | 5.858e+39 | 1.405e+39 | 7.23e+39 +- 2e+38 | 1.6e+39 +- 7e+37 |
| a1g1 | 8.237e+39 | 1.892e+39 | 9.22e+39 +- 2e+38 | 2.32e+39 +- 9e+37 |
| a1h1 | 5.852e+39 | 1.264e+39 | 6.6e+39 +- 2e+38 | 1.43e+39 +- 5e+37 |
| a1h2 | 9.437e+39 | 2.328e+39 | 1.1e+40 +- 3e+38 | 2.73e+39 +- 1e+38 |
| a1h3 | 6.234e+39 | 1.64e+39 | 7.25e+39 +- 2e+38 | 2.1e+39 +- 8e+37 |
| a1h4 | 2.101e+39 | 5.202e+38 | 2.49e+39 +- 1e+38 | 5.11e+38 +- 4e+37 |
| b1f1 | 4.096e+39 | 1.868e+38 | 4.9e+39 +- 2e+38 | 1.21e+39 +- 6e+37 |
| b1g1 | 2.904e+39 | 5.172e+38 | 3.22e+39 +- 1e+38 | 9.11e+38 +- 4e+37 |
| b1h2 | 7.094e+39 | 2.966e+38 | 8.41e+39 +- 2e+38 | 2.09e+39 +- 8e+37 |
| b1h3 | 4.419e+39 | pending (0 used) | 5.38e+39 +- 2e+38 | 1.78e+39 +- 8e+37 |
| b1h4 | 1.524e+39 | pending (0 used) | 1.68e+39 +- 1e+38 | 5.95e+38 +- 4e+37 |
| b1b8 | 2.632e+39 | 4.71e+38 | 3.04e+39 +- 1e+38 | 7.32e+38 +- 4e+37 |
| b1c8 | 3.432e+39 | pending (0 used) | 4.5e+39 +- 2e+38 | 1.24e+39 +- 6e+37 |
| c1h3 | 3.341e+39 | pending (0 used) | 4.42e+39 +- 2e+38 | 1.29e+39 +- 7e+37 |
| c1c8 | 5.123e+38 | pending (0 used) | 5.88e+38 +- 4e+37 | 1.74e+38 +- 2e+37 |
| a1h8 | 1.646e+39 | 2.865e+38 | 2e+39 +- 6e+37 | 3.46e+38 +- 2e+37 |
| d1h5 | 1.045e+38 | pending (0 used) | 1.83e+38 +- 2e+37 | 4.4e+37 +- 9e+36 |
| sum | 7.45651e+40 | 1.19633e+40 | 8.817e+40 | 2.239e+40 |
*Independent check* (ESTIMATE, samp3.cpp): random labelled placements, definition evaluated directly without groups or formulas (the good-placement condition replaced by its content condition). See the last columns.

## 6b. Remark: positions in check (not part of the theorem)
V2c = the side to move is in check by exactly one man m on o, the other king is not attacked, and the position with m put back on t is in V2q (good placements included). t is fixed by a rule: the first cleared square, not in N* and not in the windows of point 7, that m reaches from o over seen squares
(directions in fixed order); if m is a knight, o is a cleared N* square and t the lowest such square at knight's distance (function retreat in samp3.cpp).
Argument: Let p be the position with m on t; it is in V2q, so it is reachable with the checking side to move. m goes to o over empty squares; his own king stays safe, because m was not a first man. QED So every position of V2c is reachable. The count (last run: runall7.sh, restartable, time limit 330 s per class, countB.log lines c...) is incomplete; the classes summed so far give at least **1.19e40** (12 of 18 classes summed). The sampled size of V2c is 2.24e+40. Not verified further, except for the two classes in section 7.

## 7. Tests
**Explicit games** (games2.py; games_final.txt). Targets: 500 random members for start windows with at most 5 men (an earlier, smaller version of point 7) and 150 for at most 6 men (games_in.txt, games_in6.txt; random symmetry and side to move). A greedy quiet play from the target, the game builder of the lower track and the reversed quiet play give a game from the initial position.
358 of 650 targets were reached (280 + 78), all different, 421 to 1193 plies. All 358 games were replayed by two rules programs written by different authors (replay.py with rules.py, replay2.py with rules_own.py): legal, and the final position is the target. 355 of the targets satisfy all points of section 2 except "good placement", 353 also that one (samp2w.cpp, good1.cpp); the other 5 are
positions of the same kind for another symmetry or an unlucky start placement. The 292 targets without a game are failures of the search heuristics (mostly "nobody for square ..."); they say nothing about the theorem in either direction. No contradiction was found. These games do not use sections 3 to 5, so they are an independent test of the claim, not of the proof steps.
**Labels** (label.log). bench/public.txt has 500000 positions. 8 are members of V2q, all 8 have label L. 4 are members of V2c, all 4 have label L. Three more have the shape of V2c with the wrong side to move (the side not to move is in check); they are no members and have label "basic". 11 more quiet positions of class F with these kings do not satisfy points 3 to 7.
The test is weak: 8 + 4 positions.
**Count program against direct sampling** (chkcount2.cpp: both parts of the sum, 1.5 million random placements per class, no groups, no formulas):

| class | quantity | count program | direct sampling |
|---|---|---|---|
| a1h1 | V2q, positive / subtracted part | 8.291e39 / 2.150e39 | 8.248e39 +- 0.074e39 / 2.122e39 +- 0.039e39 |
| a1f1 | V2q, positive / subtracted part | 9.440e39 / 3.399e39 | 9.380e39 +- 0.11e39 / 3.398e39 +- 0.074e39 |
| a1h1 | V2c, positive / subtracted part | 1.755e39 / 4.292e38 | 1.740e39 +- 0.031e39 / 4.319e38 +- 0.16e38 |
| a1f1 | V2c, positive / subtracted part | 2.236e39 / 7.675e38 | 2.245e39 +- 0.053e39 / 7.556e38 +- 0.32e38 |

All 8 numbers agree within 1.1 standard deviations. In section 6 every lower bound is below the sampled size of the set.
**Finite checks**: logs rt_pk_final.txt, rt_ext_final.txt, e1chk2.txt, walkraw.log, subs2.txt; final.cpp prints its result.
**Failures found on the way**: a man reserved for later cannot always be taken off a full strip when three bishops of one colour stand in two neighbouring windows (so (B) has no reserved man); king class b1a6 has a man on a1 that can stay locked (class left out); c1a5 has states without a move for one colour (left out).


## 7b. All finite checks
Working directory tracks/v2, compiler g++ -O2 -march=native, one core. "Program" is compiled from the .cpp file of the same name.
| nr | statement | command | result |
|---|---|---|---|
| K1 | table of the alternating game | ./wl2 2 6 > wt.txt | 75 s |
| K2 | table with outside tempo of White | ./wlx 1 6 > wtx.txt | 165 s |
| K3 | W1, W2 (13 valid pairs) | ./rt_pk2 9 9 0 2 | rt_pk_final.txt: families 429, 0 failures |
| K4 | W1 with outside tempo, W5 | ./clx5 9 9 | rt_ext_final.txt: families 981, no failure with a valid partner |
| K5 | W3 | ./e1chk2 4 | e1chk2.txt: 41688 cases, 0 failures |
| K6 | W4 for O, N, B | ./e1y 6 0; ./e1y 6 3; ./e1y 6 1 | e1y.log: 0; 180 (15 contents, knights only); 126 (21 contents, no valid pair within the bound 2 + 2) |
| K7 | families as a list, gamma | ./famexp 9 9 0 2; python3 mkgamma.py | fam_final.txt, gamma.txt (160 lines) |
| K8 | stage 1 for every skeleton | ./enumX i for i = 0..18 without 12 | vecB_i.txt; enumX.log (number of skeletons, verified ones, reasons of failure) |
| K9 | stage 2: every order of exchanges, locked men, numbers of men | ./subs2 | subs2.txt: ok 18 of 18; own + locked <= 5, frozen + locked <= 12 |
| K10 | stages 2 and 3: own men, king steps, all images connected with (a1, a8) | ./walkraw 4 -1 0 | walkraw.log: 18 of 18, 436 ordered pairs |
| K11 | stage 4 | ./final | final.log |
| K12 | count | ./v2countX i 1e9 b .98 2 | countB.log |
| K13 | games, labels, sampling | games2.py, samp2w + good1, samp3, chkcount2 | section 7 |

## 7c. Open points for a referee
1. **No second implementation** of K1 to K12. Highest value: K1 to K6 (12 cells, easy to rewrite) and the rule "at most 2 bishops of a colour besides the pair".
2. **The criterion of W1** (sum of shares > 1) is applied to types of men. To be checked: both shares count placements of the same men on the same 9 squares; mirror image of the window when cell (0,0) is light; rotation of 3x4 to 4x3.
3. **(B)**: the tree order, the case where only bishops of one colour are left, and the use of (B) in (C) for the bound of 3 bishops after entering. The parking check K3 uses the worst placement on the strip when men are left there.
4. **(D)**: the shuttle of x during the search for a partner; the change of the black base man on the way.
5. **Stage 1, point 6**: Hall's condition for the three demands, and that squares of Z are cleared before the first closing. An own man of type "Q, R, N each possible" may be any of the three.
6. **Stage 2**: the kinds an unknown neighbour can have (kindsOf in eng.hpp); own men that stand there already; doors that depend on the kind of a locked man; the counting argument "two own men on R". The case of a colour with only one man on R is done by hand.
7. **Stage 3**: number of own men (5 + 2) and the random choice of storage squares (fixed seed 7, so the run is reproducible).
8. **Symmetry**: the definition uses the first symmetry that maps the king pair to its class; the two windows of point 7 depend on it. Count: number of ordered king pairs of the class (16, 8 or 4) times the count for the representative.
9. **Count**: floating point with an a priori error bound, no interval arithmetic. The exact size of V2q was not computed; the bound is about 0.85 of the sampled size.
10. The proof ends in V0 (refereed, not in Lean) and uses L1.

## 8. Extension to pawns and to Lean
**Pawns** (not done, CONJECTURED). The window lemma needs no change, because free windows have no obstacles: pawn squares and squares where a man would be in the way are simply not in a free window. What changes: |R| gets smaller; a pawn is never cleared; pawns guard squares next to a king; the final pawns are placed by the schedule before the walk, so stages 2 to 4
must be verified around each pawn skeleton, and R may fall into parts. With at most 3 pawns this looks like the same programs with more cases.
**Lean.** (1) L1 and alternating play. (2) Section 3 as finite statements on 12 cells: certificate = one bit per placement and a parent pointer per good state, plus the counting inequalities for the strips. The largest contents have 6 men (at most 665280 placements each, about 1000 contents without symmetry), too much for kernel reduction, so a verified checker or a reduced
version with at most 5 men per window. (3) Section 4 is a short induction over a tree of windows. (4) Stages 2 to 4 are floods on 64-bit masks for 18 classes and a few hundred steps. (5) Stage 1 and the count run over about 17 million skeletons: only as a compiled checker, or for a subclass with few open lines. Good first target: V0 with W1 to W5 in place of L2 and L3.

## 9. Where it stops, and what a class above 1e42 needs (ESTIMATES: mc2.cpp, e6.cpp, b1n.cpp, walkraw.log)
Class F has 1.37e42 members: both kings on the edge 5.2e41 (distance >= 4: 4.2e41), one king off the edge 6.7e41, both 1.8e41. With any number of bishops 2.45e42.
1. **The step that fails is the condition n <= |R| - 8 in stage 2.** N* squares are not allowed in free windows; when the kings face each other or stand off the edge they cut the board and R is too small for 16 to 20 unknown men. This excludes 22 of the 40 edge classes and all 78 classes with one king off the edge. Stage 3 does not fail there: with known men it works for many of them.
2. In stage 1 all long lines can be closed for 74 / 46 / 26 percent of the positions with distance >= 4 (0 / 1 / 2 kings off the edge). With N* squares allowed in windows and forbidden only to hostile knights the regions exist in 71 instead of 61 percent (one king off the edge).
   So the next lemma is section 3 for windows with 1 to 4 cells forbidden to the knights of one colour: about 6 masks for one king and about 40 pairs of masks, 75 s each, then W1 to W5 for pairs of neighbouring masks.
3. More than 4 bishops of a square colour: section 3 already allows it; (B) needs one more argument, and the V0 schedules need other promotion squares. Factor up to 1.8.
4. V2c gains only about 25 percent of V2q, because the rule for t gives one retreat square outside the windows. All checks would give a factor of about 2.
5. A king off the edge needs 8 + 3 own men in stage 3, more than the 7 guaranteed Q, R, N: bishops or neutral hostile men must be used.
With 1, 2 and 5 repaired about 4e41 quiet positions can be expected, with 3 about 6e41 to 7e41, with 4 about 1e42. All repairs are needed for 1e42 without pawns, with nothing to spare (CONJECTURED).

## 10. Files
Tables wl2.cpp wlx.cpp; finite checks rt_pk2.cpp clx5.cpp e1chk2.cpp e1y.cpp famexp.cpp; states sa.hpp eng.hpp ops.hpp goods.hpp; stages walkraw.cpp subs2.cpp final.cpp; count enumX.cpp v2countX.cpp runall7.sh countB.log; tests samp2.cpp samp2w.cpp good1.cpp samp3.cpp chkcount2.cpp games2.py replay.py replay2.py games_all.txt games_in6.txt. Working notes: notes_old.md; earlier experiments e1 to e7, b1 to b3, clo*, pk*, bf*.

## 11. Corrections after the independent check (added by the lead, 27 December; details in tracks/check_v2/REPORT.md)
Verdict: reachability confirmed with corrections, count confirmed. The set and the number do not change.
1. Section 4, (A) is false as stated ("any man", no condition on bishops), and (D) uses it. Both hold under two hypotheses: (H1) no side has 4 bishops of one square colour on R; (H2) a valid partner for x stands on R.
   V2q satisfies both.
2. When a man is sent to a square t inside R, t has to be given up first, with the room test for the region without t. With this stricter rule all stages still pass (referee's own engine).
3. The text of section 2 does not fix the set completely: the order of the closings, the square given up in class a1h8, and the choice of the two windows are defined only by the program (member0, with good placement as in the count).
4. The number counts positions WITH side to move, as the definition in ChessBound/Rules.lean does. Placements alone: at least 3.728e40.
5. The count was confirmed by an independent Monte Carlo estimate, 8.7354e40 +- 0.0033e40, not by a second exact count.
