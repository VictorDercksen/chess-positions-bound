# Track cegar: a complete description of reachable positions on small boards

Labels: PROVED (argument here, not in Lean), COMPUTED (program and output file named), CONJECTURED.
"Error" = position accepted by the hypothesis and not reachable. False rejections were 0 in every run (the program stops on one).

## 0. Answer

1. One scheme H(k,B) describes reachability exactly on 12 of 13 development boards with k = 2, B = 1000. COMPUTED.
2. On four boards not looked at before, this frozen H was exact on two (x1, x3) and FAILED on two: x4 (4008 errors, 8471800
   reachable) and x5 (22780 errors, 87995784 reachable). COMPUTED.
3. The parameters do not stabilise. The bound B that is needed grows with crowding: at most 8 on eight boards, 84 to 573 on seven,
   1471 on x5, 1675 on x4, 11090 on d1 (10 men on 15 squares). So: the FORM of the rules looks finite, the size of the rules does not.
4. One rule does most of the work wherever bishops can be caged: the set D of frozen men, carried along the quotient path.
   d5: 2405820 -> 0; a1: 211817 -> 0; d3: 12568932 -> 26130 (same B = 1000 with and without D).
5. H is not a countable description of 8x8. Only relaxations of it are. The new countable one (permanent cages) is worth 1.4 to
   2.9 percent of the surviving set. 0 of 106307 legal positions rejected.

## 1. The hypothesis H(k,B)

**Macrostate M**: pawn squares, material with bishops split by square colour, castling rights, en passant target.

**Frozen set D(p)**: the greatest set of men that contains all pawns and in which every other man has all its first-step squares (one
step along each ray, each knight jump, each king step) occupied by men of D. For a king, a square attacked by an enemy man of D
at first-step distance (or by an enemy pawn) also counts as closed.

**k-men game**: for k mobile men (not in D), the graph on (their squares, side to move) in which these men move by the rules, D is a
wall, other men are ignored, a side with a further mobile man may pass, and a king may not be left in a check that nobody can
block. Its strongly connected components (SCC) are numbered. (For k = 1 this is the "pocket" the man is in.)

**Class** alpha_k(p) = (M, D, for all k-subsets of mobile men the SCC number, as a multiset).

**Quotient path**: accepted positions A and accepted classes are the smallest sets such that the start is accepted, and if p is
accepted and p -> q is a legal move then the class of q is accepted.

**H(k,B)**: p is accepted if and only if
 (i) its class is accepted;
 (ii) p has a backward path inside the accepted classes that never dies out, or that reaches an entry (a position made by an
      irreversible move from an accepted position);
 (iii) the set of all accepted reversible ancestors of p contains an entry or has more than B positions.
Frozen before the test: H = H(2,1000).

**Relation to the four types asked for**: (a) class level = M on the quotient path; (b) last moves = (ii), (iii); (c) cages and pockets
with order = D and its occupants on the path; (d) separation = the k-men games.

### 1.1 Soundness for every k and B (PROVED)

Claim: every reachable p is accepted. Induction over the macrostates in their acyclic order (T0 of the exact track).
Let p be reachable in M and take a game to p. After its last irreversible move it is at an entry e, made from a reachable position, which
is accepted by induction; for M of the start take e = start. So the class of e is accepted. The rest e -> ... -> p consists of
reversible moves. Each position on it is an ancestor-chain member that ends in the entry e, so it is never removed by
(ii) or (iii); hence it is accepted, and then the class of the next one is accepted. So p is accepted. ∎
The proof uses nothing about alpha. Any function of the position may be used; a bad choice makes H weak, never wrong. This is why
false rejections are impossible in principle, and the test for them only checks the program.

### 1.2 Why D is the right invariant (PROVED)

If p -> q is reversible then D(p) is contained in D(q): no man of D(p) can move, so all of them keep their closed squares. Hence D is
constant on every SCC. An irreversible move is the only way to open a cage. So "who is inside" is decided when the cage closes,
and the pair (M, D) carries exactly this order information. No separate "before or after" bit is needed on the path.

### 1.3 When H is exact

- If k is at least the number of mobile men, the game is the real one, a class is one SCC, and H = R. PROVED (T1 of the exact track).
- If B is at least the largest unreached ancestor set, H = R. PROVED (T7). This holds even without D and without games.
So both ends are trivially exact. The content of an experiment is how SMALL k and B can be.

## 2. Results (COMPUTED; cegar.cpp, alpha.hpp, static.hpp)

"mask" in the output files: 0 = M only, 1 = D, 9 = D + pairs, 25 = D + pairs + triples, 32 = rule P, 129 = independent slots.
Columns: LIVE = M and (ii) only; the others as H with the named class and B. Test boards were fixed in boards.txt at the start.

| board | men/squares | reachable | LIVE | M, B=12 | D, B=12 | D+pairs, B=12 | D+pairs, B=1000 |
|---|---|---|---|---|---|---|---|
| t1 3x4 | 6/12 | 216554 | 1442 | 1263 | 1182 | 987 | 0 |
| t2 3x5 | 6/15 | 320208 | 46764 | 46736 | 1598 | 0 | 0 |
| t4 4x4 | 6/16 | 2859647 | 31345 | 31335 | 0 | 0 | 0 |
| t5 3x6 dbl | 5/18 | 1265560 | 247 | 0 | 0 | 0 | 0 |
| a1 4x5 | 6/20 | 3550093 | 211817 | 211817 | 0 | 0 | 0 |
| c1 5x5 castle | 6/25 | 11668916 | 220 | 0 | 0 | 0 | 0 |
| c2 5x6 castle dbl | 5/30 | 13831548 | 94 | 0 | 0 | 0 | 0 |
| d6 4x6 dbl | 6/24 | 55547271 | 162 | 0 | 0 | 0 | 0 |
| d5 4x6 dbl | 7/24 | 40907558 | 2410138 | 2410126 | 0 | 0 | 0 |
| b2 3x5 | 8/15 | 50502364 | not run | 1058218 | 6550 | 6550 | 0 |
| d4 4x4 | 8/16 | 36503844 | 252566 | 247413 | 246965 | 6268 | 0 |
| d3 4x5 | 8/20 | 66568446 | 13095416 | 13094542 | 83690 | 640 | 0 |
| d1 3x5 | 10/15 | 99500237 | 27520169 | 27149830 | 11933283 | 902930 | **550964** |
| **test x1** 3x5 | 8/15 | 84511314 | 6217214 | 6212970 | 107642 | 2232 | **0** |
| **test x3** 5x5 castle | 7/25 | 145533130 | 1904165 | 1904070 | 870407 | 5054 | **0** |
| **test x4** 4x4 | 8/16 | 8471800 | 1105242 | 1100605 | 384346 | 5797 | **4008** |
| **test x5** 3x6 dbl | 8/18 | 87995784 | 18408074 | 18405357 | 685235 | 51867 | **22780** |

LIVE for d3, d1 and d6 is taken from the exact track. The counts for B = 12 differ by a few percent between runs, because the class
graph is computed once per run from the weakest hypothesis in it. This is on the safe side and cannot affect a zero.

### 2.1 After the test

- x5 becomes exact with triples (k = 3, B = 1000). x4 does not (4008); it needs B >= 1675. d1 needs B >= 11090 for k = 2 and 3.
- Revised H' = H(3,2000), fixed before two new boards were run (final.txt). y2 (3x5, knights): 0 errors, also with the old H.
  y1 (4x4, bishops): 0 errors, but this is NOT independent evidence: y1 has the same reachable count as x4, so it
  lives in the same macrostates.
- H' is already known to fail on d1. I stopped here: more rounds would only raise k or B.

### 2.2 How much comes from the backward search alone? (control)

Same B = 1000 in both columns. "Tree needed" = the largest ancestor set that had to be searched for zero errors.

| board | M only | D | D + pairs | tree needed, M only | tree needed, D + pairs | valid positions |
|---|---|---|---|---|---|---|
| t1 | 0 | 0 | 0 | 204 | 204 | 273008 |
| t2 | 7624 | - | 0 | 2598 | 0 | 400556 |
| t4 | 31011 | 0 | 0 | 17374 | 4 | 3042836 |
| a1 | 211817 | 0 | 0 | 42593 | 0 | 4063187 |
| d5 | 2405820 | 0 | 0 | 154674 | 4 | 46443526 |
| b2 | 1053236 | - | 0 | 180255 | 159 | 63256876 |
| d4 | 208374 | 208374 | 0 | 18422 | 317 | 49418842 |
| d3 | 12568932 | 26130 | 0 | 763838 | 267 | 89277648 |
| x1 | 6186342 | - | 0 | - | 84 | 104981568 |
| x3 | 1899016 | - | 0 | - | 265 | 159488504 |
| x4 | 801731 | 244125 | 4008 | - | 1675 | 11274260 |
| x5 | 17932130 | 325916 | 22780 | - | 1471 | 120760190 |
| y2 | 626816 | - | 0 | - | at most 573 | 40075484 |

- The search alone does almost nothing on boards with cages (from B = 12 to B = 1000: d3 -4 percent, x5 -3 percent, a1 none). The
  quotient is what removes the errors there. A tree of 1000 is 0.4 percent of the valid
  positions on t1, 0.25 percent on t2, and below 0.01 percent on every board with more than 10 million positions.
- On t1 the opposite holds: the search does all the work. On t5, c1, c2, d6 a tree of 8 is enough and D is not needed.
- On d4, b2, d3 the bound B = 1000 is really used (needed 159 to 317), so it is not only a "one or two last moves" rule.
- No quotient at all (all classes allowed by pawn and material budgets, B = 1000; r9.txt): t1 223482, t2 1864414, t4 3840025,
  a1 12417589 errors, that is 1.0, 5.8, 1.3 and 3.5 times the reachable set.

**Hidden cost, important.** The quotient path asks "is there an accepted position of this class with a move into that class".
My program answers it by listing all positions. So on the small boards evaluating H costs as much as the complete search. What is
small is the description, not the computation. Number of accepted classes: with D only 211 (a1), 1836 (d5), 4488 (d3), 13251 (x5);
with pairs 46465, 751674, 1194220, 2314379, i.e. only about 40 to 80 positions per class. D is a compact description, pairs are not.

### 2.3 Which rules depend on order?

Order-free version of D (rule P, section 3), B = 1000, against D on the path:

| board | M only | rule P | D on the path |
|---|---|---|---|
| a1 | 211817 | 29737 | 0 |
| d5 | 2405820 | 475891 | 0 |
| d3 | 12568932 | 4131228 | 26130 |
| b2 | 1053236 | 0 | - (6550 at B = 12) |
| d4 | 208374 | 121898 | 208374 |

So about 80 to 86 percent of the cage errors (a1, d5) need no order and the rest needs it. Typical case (a1): a bishop behind an enemy pawn, no
captures made; it could only have promoted there, but its pawn promotes on another file.
**Encoding by one bit per slot** ("this man is frozen here or not", slots treated as independent; mask 129): exact on a1, d5, t4; 26130 on
d3 (same as D); but 1053236 errors on b2, as many as without D. There the slots are correlated. So one bit per pocket is sometimes
enough, but a product of independent bits is not a complete encoding.

## 3. The rules with a direct 8x8 version

**Rule P, permanent regions (PROVED).** Let W contain the white pawns on rank 2, the black pawns on rank 7, kings and rooks with a live
castling right, and, repeatedly, every man that stands on its start square (same kind and colour) with all first-step squares in W.
(1) Men of W never moved and stood there during the whole game. A pawn on its home rank never moved. A piece added
to W had all exits occupied throughout, so it never left; and nobody could have replaced it, because a replacement needs a first-step
square too, or a promotion on its own home rank.
(2) So every other man of kind t and colour c stays in one component of the squares outside W under the moves of t (with the
castling jumps as extra edges; a king cannot stand on a square attacked by a permanent enemy pawn).
(3) In each component, men of that kind above the number that started there are promoted men, and need a usable promotion square in it.
(4) So `excess` in Inv may be replaced by the sum over components of max(0, present - started there). This contains T6. ∎
**Rule O, last closing move (PROVED).** Let X be a non-pawn man whose closure C under "occupied first-step squares" is closed and contains no
king. If C is not a part of the start position, then some last event placed a man of C, and it is a pawn move, a pawn capture or a promotion
(a piece cannot enter a square whose first-step squares are occupied). So C must contain a pawn or promoted piece whose origin
square is outside C, and a capture needs a missing enemy man. ∎
On the small boards P and O were checked against the truth inside the complete searches: no reachable position violates them.
O adds nothing to P on any board, and one position on 8x8.
**Backward tree (PROVED, it is (iii) of H).** back8.cpp: reject if the tree of reversible un-moves has at most B positions and no
irreversible un-move leads to a position satisfying Inv.

### 3.1 Scores (public data, score.txt; +- 0.06 to 0.08e44, differences are paired and more precise; 0 of 106307 legal rejected by all)

| condition | size | condition | size |
|---|---|---|---|
| Inv | 1.2020e45 | C (double checks, lastmove track) | 8.067e44 |
| Inv + T6 | 1.1947e45 | C + P + O | 7.882e44 |
| Inv + 4 corner prohibitions | 1.1908e45 | backward tree B = 1 | 6.953e44 |
| Inv + T6 + corners | 1.1840e45 | backward tree B = 12 or 100 | 6.949e44 |
| Inv + P for bishops only | 1.1792e45 | TB + C | 5.834e44 |
| Inv + P | 1.1671e45 | TB + C + P + O | 5.731e44 |
| | | TB + C + tree 100 | 5.038e44 |
| | | TB + C + P + O + tree 100 | **4.967e44** |

Corner prohibition: no white bishop on a1 (h1) if a white pawn is on b2 (g2); mirrored for Black on a8, h8. PROVED (special case of P).
- P removes 600 of 2072 positions labelled `other`; together with TB + C only 34 of them are left (345 without P).
- Left after everything: kernel 974, lastmove 160, other 33, lossy 3 sample positions. The ledger's value for the legal set is 4.82e44.
- Trees with more than one position hardly matter on 8x8 (0.06 percent). The micro-cycles and crowding effects that decide the small boards
  are almost absent from random 8x8 positions. This is good for bounds and irrelevant for exactness.
- Of the 17 illegal positions that Texel's tests missed, P + O rejects 3 (numbers 4, 5, 11). TB, C and the tree reject none.

## 4. In what sense can H be counted, and what does it cost on 8x8?

- **As it stands: it cannot.** H is a sum over accepted classes of a number of positions. There are up to 5.6e20 macrostates (exact track)
  before D and games are added, and acceptance of a class is itself a reachability question in the quotient graph.
- **As a test for one position**: D is cheap. The pair games have 2 x 64^2 = 8192 states for each of at most 78 pairs of kinds, about 6.4e5 states per
  frozen set; triples 2 x 64^3 = 524288 for each of 364, about 1.9e8. The backward tree is cheap (20000 legal positions in 1.2 s). The expensive
  part is the quotient path, a proof game search over pawn moves and captures; I did not build it for 8x8.
- **What can be added to the present transfer matrix** (arithmetic and design, NOT implemented or timed):
  - corner prohibitions and T6: they concern four pawn pairs and eight squares on the back ranks. The scan by files would need a flag for "home pawn on the last
    file" per colour and one for each home cage that is closed, until the bishop budget is applied; or up to 16 separate runs with
    forced squares. Expected gain about 1.5 percent of Inv.
  - full P: the components of queens, rooks and kings depend on the whole home rank, so more states; 2.9 percent of Inv.
  - backward tree with B = 1: this is the exact last-move layer (E3), known not to fit the present matrix.
  - pair games and trees above 1: no local form known.

## 5. Assessment

- Does the list become finite and stable? In form yes: cages, pockets, k-men games and a bounded backward tree gave a zero on every board when
  k or B was large enough. In size no: two of four unseen boards needed larger values than all twelve solved development boards.
- What is missing on x4, by inspection of the largest error class (not proved): `..../.p../B.b./KBkB w`: the white king on a1 is held by its own bishops on a2 and b1 and by
  the black king next to b2; the bishops are held by the king, the pawn b3 and the black bishop. The men hold each other
  although not all are frozen in the sense of D. COMPUTED: games with up to three men leave the same 4008 errors, so four or more men interact.
- CONJECTURED: no fixed (k,B) is exact on all boards. Support: the values above, and PSPACE-completeness of reachability on n x n boards (exact track, [1]).
  Neither is a proof for this family.
- Transfer to 8x8 exactness: milestone M4 is NOT reached for a fixed condition. For better bounds, the useful result is that rule P plus the known
  TB, C and last-move conditions come within about 3 percent of the estimated legal set.
  This is the size of a set defined by a filter. The last-move part of it has no known count.

## 6. Checks and limits

- Reachable counts agree with macro3.cpp on all shared boards and on x4 and y2 (run again). The LIVE column agrees with the exact track on t1, t2, t4, t5,
  a1, c1, c2, d4, d5. The rules core (core.hpp) is copied from macro3.cpp, so this is not independent; the exact track compared that core with naive.py.
- Board b1 of the exact track starts from an invalid position (Black's king is attacked with White to move). I replaced it by b2.
- Class identity uses 64-bit hashes. A collision can only add errors, not false rejections.
- Small boards are more crowded than 8x8, use one or two promotion types and mostly bishops. Error rates do not transfer.
- Two short deviations from the run rules: the first cage8 scoring ran while a board run was active, and the last cross-check used an address limit of
  1 GiB (the program needs far less real memory).
- The hidden set was not opened; I only checked that its directory exists. Theorems are paper proofs, not Lean.

Files: boards.txt; cegar.cpp (binary cegar5 is current); r1 to r12.txt development runs, test.txt, final.txt; cage8.cpp (P = `cage8 1`, P + O = `cage8 3`),
back8.cpp, t6.cpp, corner.cpp, cage8b.cpp (`cage8b 5` = bishops only); score.txt; run.sh and q*.sh are restartable.
