# Track "last move and check conditions": report

Notation: Q the position, M the side that just moved, D the side to move, k the square of D's king.
Labels: PROVED (argument given, not in Lean), COMPUTED (program named), CONJECTURED.
All sizes "score" are from `bench/score.py` on the public set; the hidden set was not used by this track.

## 0. Result

| Condition (always together with `Inv`) | score | bound for the whole set, COMPUTED |
|---|---|---|
| L1: at most one attacker of k on the 8 neighbours and 8 knight squares | 9.569e44 | 1.226e45 with one weight term, 1.155e45 with two |
| C: at most one checker, or a double check of a possible form (section 1) | 8.067e44 | 1.081e45 with one weight term, 1.012e45 with two |

Both conditions are PROVED by hand and reject 0 of 106307 legal positions. The bounds include castling and en passant positions.
L1 needs no open lines of k and has a proof of a few lines.

## 1. Which sets of checkers are possible after a legal move

Setting. P is a position that satisfies `Inv`, m is legal in P, Q = apply P m. M is the side that moved
(`P.turn`), D the other side, k the square of D's king (the same in P and Q: D did not move, and a king is
never captured because `Inv` for Q demands one king per side). A *checker* is an M man in Q that attacks k.
For M = white, "up" is +1 rank; for M = black flip the ranks. Write squares relative to k as (file, rank) offsets.

Fact 0 (PROVED). In P no M man attacks k. This is `Inv.safe` for P: `kingSafe P.board P.turn.opp`.

Lemma 1, old checkers are discovered (PROVED). Let x be a checker in Q which stood on the same square in P.
Then x is a rook, bishop or queen, it is at distance at least 2 from k on a line of k, and the move emptied a
square strictly between k and x.
Proof. Attacks by knights, pawns and kings depend only on the two squares, so such an x would attack k in P,
against Fact 0. For a slider, all squares strictly between are empty in Q. If all of them were empty in P, x would
attack k in P. So one of them was occupied in P and is empty in Q. In particular one exists, so the distance is >= 2.

Lemma 2, emptied squares (PROVED, by cases of `moveBoard`).
- ordinary move, promotion, capture: only src is emptied; only dst receives a man.
- en passant: src and cs = (file dst, rank src) are emptied; only dst receives a man.
- castling: e and the rook corner are emptied; the king and the rook receive new squares.

Lemma 3, castling (PROVED). After castling the only possible checker is the castled rook.
Proof. The king cannot check: Q has M's king safe, so the kings are not adjacent. Any other checker x is
discovered through e1 or the corner (Lemma 1, M = white). The corner is not strictly between two squares. e1 is on the first
rank, so a line that passes strictly through e1 is the first rank itself. One of k, x is then to the right of e1 and the
other to the left. After kingside castling f1 is occupied by the rook, so the line from the left ends there. After
queenside castling d1 is occupied by the rook, so the line from the right ends there. So x is the castled rook, which did move.

Theorem A, number of checkers (PROVED). Q has at most two checkers. If there are two and the move is not en passant,
one is the man on dst and the other is a slider at distance >= 2 discovered through src.
Proof. Castling: Lemma 3. Otherwise an old checker x has an emptied square strictly between k and x.
Two different old checkers cannot be discovered through the same square, because a square s != k lies on one line from k
and only the first man on it can attack. Without en passant there is one emptied square, so at most one
old checker, plus the man on dst. With en passant there are at most two old checkers, and if the pawn on dst checks,
then dst = (+-1, -1), so cs = (+-1, -2) is on no line of k, and only src can discover. So again at most two.

Theorem B, form of the double checks (PROVED). Let Q have two checkers. Let s be the source square.
1. Ordinary move of a knight, bishop, rook (y on dst, x discovered through s): s is strictly between k and x, and s to
   dst is a move of y. If y is a bishop then x is on a rank or file line and s = (2d,0)-like: if dst = (d a, d b), a,b = +-1,
   then s = (2d a, 0) or (0, 2d b). If y is a rook then x is on a diagonal and if dst = (d a, 0), then s = (d a, +-d)
   (same with files and ranks exchanged). A queen or a king is impossible.
   Proof. In P the man y stood on s with the squares between k and s empty (they are empty in Q, and dst is not one of them,
   since x is seen through them in Q). So y on s must not attack k along the line of x (Fact 0): this excludes the queen, the bishop
   on a diagonal and the rook on a rank or file. For the bishop, dst is on a diagonal of k and s on a rank or file line, say
   s = (j,0), j != 0, dst = (d a, d b): s and dst are on one diagonal iff |j - d a| = d, so j = 2 d a. For the rook, s = (j a, j b), j > 0,
   and dst = (e,0) or (0,e); sharing a file or rank with s gives e = j a or e = j b. The king does not check.
2. Pawn without promotion: dst = (+-1,-1), it was a capture, s = (0,-2), and x is a rook or queen on the file below k at distance >= 3.
   Proof. A checking pawn is on (+-1,-1). Sources by one or two steps forward are (+-1,-2) and (+-1,-3), on no line of k.
   Sources of a capture are (0,-2) and (+-2,-2). The latter has dst strictly between it and k, so x behind it is not seen.
3. Promotion: s is on the seventh rank of M, dst on the eighth with |file s - file dst| <= 1, x any slider with s strictly between k and x.
4. En passant with two old checkers: s and cs are neighbours on the fifth rank of M, each strictly between k and its checker, on different
   lines. Then k is on the fourth or sixth rank of M, and the two lines are the file and a diagonal of k, neighbours of each other.
   Proof. With t = rank of s minus rank of k: t = 0 puts s and cs on the same ray (k is not between neighbours), one line, one checker.
   If t != 0, the file offsets of s and cs are in {0, t, -t} and differ by 1, so |t| = 1.
   En passant with the pawn on dst checking is case 2 (then cs discovers nothing by Theorem A).

Theorem C, condition C (PROVED, from B by forgetting occupied squares). Call a checker *far* if it is a slider at distance >= 2.
Q has at most one checker, or exactly two, {x, y}, with x far and one of:
- y knight, and some square s strictly between k and a possible place of x further out on the same line is a knight's move from y;
- y bishop at distance d on a diagonal, x rook or queen on one of the two neighbouring rank/file lines, room for distance 2d+1;
- y rook at distance d, x bishop or queen on a neighbouring diagonal, room for distance d+1;
- y pawn, x rook or queen on the file on the side of the pawn;
- y any officer on the last rank of M, and a square s of x's line on the seventh rank within one file of y;
- both far, king on the fourth or sixth rank of M, lines = file and neighbouring diagonal, towards the fifth rank.
In the program the distance d of a far y is relaxed to its smallest value 2. `dray.h` is the executable form.
For a set of checkers in which sliders beyond a distance DK are ignored, the same statement holds (a subset of a permitted set is
permitted), so the conditions C(DK), DK = 1..7, are all necessary, and C(1) is weakest.

Corollary L1 (PROVED). At most one M man on the 8 neighbours and 8 knight squares of k attacks k.
Direct proof: a second attacker there would be an old checker, or both would be; an old checker is at distance >= 2 on a line, but neighbours
are at distance 1 and knight squares are on no line. Castling: Lemma 3. So only the man on dst can be such an attacker.
This needs neither the double-check cases nor open lines, and is the natural first Lean target.

The initial position has no checker, so all conditions hold for every `Reachable` position.

## 2. The un-move condition U

U(Q): Q is the initial position or there are P and a pseudo-legal m with Q = apply P m, `BoardInv P.board` and k not attacked in P (PROVED necessary:
take the last step of the derivation of `Reachable Q` and `reachable_inv` for P). `lm.h` enumerates all candidates.
Without the test `BoardInv P` it is called U0. U^2, U^3 apply U again to P.

## 3. Scores (public set, 0 legal positions rejected in every row except the last)

| Condition | score (e44) | program |
|---|---|---|
| `Inv` | 12.020 | `filt 0` |
| at most two checkers | 10.485 | `filt 1` |
| L1 = C(1) | 9.569 | `filt3 1` |
| C(2), sliders to distance 2 | 8.688 | `filt3 2` |
| C(3) | 8.302 | `filt3 3` |
| C = C(7) | 8.067 | `filt3 7` |
| C with exact source squares | 7.834 | `filt2 7 1` |
| at most two checkers, and a double check has an un-move ("level 2") | 7.804 | `filt 2` |
| U0: an un-move with k safe before it, any position | 7.473 | `filt 3` |
| U: the same and `BoardInv` before it | 6.953 | `filt 4` |
| U^2, U^3 | 6.948, 6.948 | `filt 5`, `filt 6` |
| at most one checker | 7.532, FALSE, rejects 1849 legal positions | `filt 9` |

The rows from "at most two checkers" to U^3 other than L1, C(2), C(3) are increasing in strength, so differences are the gain on top of
the previous row. Going back more than one move gains 0.1 percent. Reported by the coordinator, not by this track: level 2 scores 7.84e44
on the hidden set with 0 of 106447 legal positions rejected, and 6.17e44 together with "men + K1 <= 32".
The public sample is low: it gives 1.1878e45 for the plain part of `Inv`, whose exact value is 1.19767e45 (2.3 standard errors).

## 4. Counting method

1. *Coloured shapes.* Fix both king squares. Every other square is empty, a pawn of either side, an M officer or a D officer
   (officer = N, B, R, Q). A D officer that is first on a line of M's king loses two letters (R,Q or B,Q), on a knight square one. The same for M officers seen
   by k, except that one of them (or two, for a permitted double check) may be the checker and then has exactly the letters lost.
   Since the colour is part of the shape, the letters of the two sides are independent and crossing lines cause no difficulty.
2. *Letters.* For one side with m officers, W(classes; E) is the number of letterings with excess <= E. It is computed exactly for every
   class vector, including the colours of the squares (`side.h`, `wtab2.cpp`). A table c is chosen with
   W(classes; E) <= sum over t of c_t(m, E) o_t^(orth) g_t^(diag) h_t^(knight) for ALL class vectors (each inequality is checked), t = 1 or 1, 2.
   There is one table per kind of check (none or pawn, R/Q, B/Q, N, and six kinds of double check). The coefficients of the second term may be negative.
   Cumulative tables suffice, because the budget region is closed downwards (summation by parts). This needs the
   bound of side D to be nondecreasing in E. With one term it is automatic. With two terms it is NOT: a first fit violated it for 1297 pairs of class vector and E,
   so it is now an extra constraint of the fit, checked for all class vectors (no violation left, bound changed by less than 0.001 percent).
3. *Transfer matrix.* For product weights the sum over shapes is computed square by square, file by file (`dp3.h`). State: 3 bits for
   the lines of M's king that cross the frontier and 1 vertical bit; the same 4 bits for k; the check status (none, 4 kinds of single check,
   6 kinds of double check, 26 waiting for the second checker); the number of unmatched white pawns in the file.
   On the left of a king a bit means "the nearest man so far is an officer of the enemy", on the right "the line is still open".
   Each state carries a polynomial in (pawns of M, pawns of D, facing pairs, officers of M, officers of D): 32152 valid cells.
4. *Symmetry.* Left-right mirror and colour flip leave `BoardInv` and C invariant, so 1806 king pairs with M = white, times 4.
   This is a symmetry of the conditions, not of reachability (ledger S1).
5. *Castling.* A right forces the king square and a rook on the corner: 351 runs, tables with one or two forced rooks. *En passant:* pairs (shape, target)
   are counted by a pattern flag, with condition L1 only.

Validation, COMPUTED. (a) `dptest3` compares every coefficient with brute force from the definitions, with random weights, on boards
3x3, 4x3, 3x4, 5x2, 2x5, 2x6, 6x2 (all symbols) and 3x5, 3x6 (pawns only, en passant), with ranks shifted so that promotion cases occur: largest relative
difference 8e-14. Diagonal and rank lines longer than 5 squares are not covered by brute force. (b) Independent estimate from the bench sample
(size times mean of bound/exact over the sample): L1 1.2066e45 against 1.2197e45 from the matrix with the same tables; after the correction of the
known sample bias (0.8 percent) the difference is 0.25 percent.
Arithmetic is in 32-bit floating point with positive terms (relative error below 1e-4), not exact.

Cost, COMPUTED, for all 1806 pairs and one pair of weight terms:

| Run | largest number of states | operations | time, one core |
|---|---|---|---|
| L1 | 280 | 4.3e11 | 150 s |
| C, at most one checker | 2240 | 1.7e12 | 10 min |
| C with double checks | 8096 | 5.7e12 | 45 min |

Where the loss comes from, COMPUTED on the sample: with one term, 1.32 for C (1.163 from M, 1.135 from D); the unknown split of the officers
between light and dark squares alone costs 5 to 7 percent per side. With 15 terms per side the loss for L1 falls to 1.08, at 225 times the cost.

Contributions, COMPUTED (`total.py`, `final2.py`), all four symmetric copies:

| Part | L1, one term | L1, two terms | C, one term | C, two terms |
|---|---|---|---|---|
| plain, at most one checker | 1.21127e45 | 1.13994e45 | 9.8788e44 | 9.1892e44 |
| plain, double checks | none | none | 7.838e43 | 7.838e43 (one term) |
| castling right, no en passant | 4.714e42 | 4.714e42 | 4.228e42 | 4.228e42 |
| en passant target (condition L1) | 1.024e43 | 1.024e43 | 1.024e43 | 1.024e43 |
| both (condition L1) | 4.3e40 | 4.3e40 | 4.3e40 | 4.3e40 |
| **total** | **1.2263e45** | **1.1549e45** | **1.0808e45** | **1.0118e45** |

"Two terms" costs four matrix runs without double checks (about 45 minutes for C, 10 for L1), plus the run with double checks. More terms were not
tried on the matrix: the sample predicts 1 to 2 percent for a third term.

## 5. Running it together with "men + K1(pawn columns) <= 32"

Taken from the coordinator's message (automaton over files, at most 63 states, 49 in a weaker version, 15 classes of pawn columns); I have not seen the
automaton. Items marked (?) are estimates, CONJECTURED.
- What it touches. It is a function of the pawns only, so it is independent of king lines and check status. It does not replace the facing count f: the budget
  of `Inv` uses f and the excess, and K1 does not see the excess. It refines two things: (i) the cell index gets the automaton state A, updated
  once per file; (ii) inside a file the number u of unmatched white pawns must be refined to a prefix automaton that ends in one of the 15 classes.
  At the end the condition only cuts the range of officers: mM + mD <= 30 - pM - pD - K1.
- Factor. At most 63 (49) in cells, for storage and operations. Really the number of triples (pM,pD,f) with A that occur, divided by 285; please
  compute this number, it decides everything. The prefix refinement acts inside files only, factor about 2 to 4 (?).
- L1, one pair of terms: at most 4.3e11 x 63 x 4 = 1.1e14 operations, 10 hours at the measured 2.9e9 per second, and 280 x 140 KB x 63 = 2.5 GB. With 15 occurring
  values of A per triple (?): 2 hours and 0.6 GB. Feasible here.
- C, at most one checker: 1.7e12 x 63 x 4 = 4e14, 44 hours, 20 GB in the worst case; with 15 values (?) 10 hours and 4.7 GB. Not feasible here as written.
  With double checks: 8096 states, about three times more. Not feasible here.
- Ways to make C feasible, in the order I would try them: (a) drop f from the cells and keep A: 11044 cells instead of 32152, so the factor becomes 0.34 times the
  number of A per (pM,pD). This gives up the budget; first score "C + K1 + pawns + excess <= 8 without budget" to see the loss, which needs no counting.
  (b) C(2) or C(3) instead of C. (c) Merge automaton states that have the same K1 for all continuations within the allowed number of pawns.
- Expected size of the bound: the letter tables are unchanged, so the loss factor should stay near 1.3 (one term) (?). With the coordinator's 6.17e44
  for level 2 this points to 0.8e45 to 0.85e45 (?).

## 6. Lean plan

1. `moveBoard` lemma: a square t with t != src, dst (and != cs, rook squares) keeps its man. Then Lemma 1 (old checkers are discovered), stated with
   `firstMan` and `ray`. This is the main work.
2. L1 from Lemma 1 and castling: only the new man on dst, or the castled rook, can attack from the 16 near squares. Induction step: `Reachable (apply P m)`
   and `reachable_inv P` for Fact 0; the initial position by `decide`. No history is needed beyond one step.
3. C afterwards: the case list of Theorem B is finite in (k, s, dst, line), so the geometry is a `decide` over squares; only the reduction to it is written by hand.
4. Counting. Existing pieces that carry over: product weights, packed polynomials, masks, side symmetry. New: colours in the shape, the second king, the check mark,
   a polynomial with two officer counts. Use one weight term with small denominators (o = g = 17/32, h = 49/64 are close to the optimum).
   The table inequalities are finite checks: 139150 class vectors for all kinds together, 9 values of E.
5. Cost in the kernel, CONJECTURED: L1 has 4.3e11 cell operations, that is about 1.2e7 additions of packed numbers with 34909 digits. At 20 bytes per digit
   and a few GB per second this is of the order of hours, not minutes, and splits into 32 independent modules. C with double checks is 13 times more.
   I have not timed a single kernel evaluation; do this for one king pair before committing.
   The mirror and colour symmetries must be proved for the shape sum, otherwise the cost is 4 times larger.

## 7. Failed ideas and limits

- "At most one checker": false (1849 counterexamples). "At most two checkers" alone: 10.49e44, too weak.
- One weight term is not enough for 1.05e45, even with C (1.081e45). L1 does not get below 1.05e45 with any tried number of terms at acceptable cost.
- Colour tilts as second term: 1.12 for D against 1.094 with a second term of the same shape. A pair of tilts with a third term gains only 1 to 2 percent.
- U0 and U cannot be counted by this state: they need the source squares of all possible moves and, for U, the second man behind the checker on the same line.
  They would be worth 0.6e44 and 1.1e44 beyond C. No countable form found.
- Cauchy-Schwarz over the two kings was rejected on paper: it squares weights below 1 and loses the correlation.
- A joint sum over pairs of checkers instead of statuses was rejected on paper: about 20 to 100 pairs per king pair.

## 8. Risks

- The proof of Theorem B is by hand, and `dray.h` was compared with it only by reading. Test evidence: 0 of 106307 legal positions rejected.
- The bound is floating point and depends on `dp3.h`; no exact-integer run was made, and the fitted two-term tables are floating point too. A certified version needs rational tables rounded upwards.
- On two occasions this track's work was disturbed on the shared machine: a reboot at 16:39 (cause unknown), and at about 17:28 (48 minutes after the reboot) the kernel killed a 4.5 GB `lean`
  process that was not mine, while my run held 1.7 GB (inside its 2 GB limit).

## 9. Files (all in /home/claude/r3/tracks/lastmove)

`lm.h`, `filt.cpp` un-moves; `dbl.h`, `filt2.cpp` exact double checks; `dray.h`, `filt3.cpp` condition C; `side.h`, `wtab2.cpp` letters; `dp3.h`, `main3b.cpp` transfer matrix;
`dptest3.cpp` brute force; `dump2.cpp`, `lp4.py`, `opt4.py` loss estimates; `total.py`, `final2.py` bounds; `out/` results by king square (restartable).
