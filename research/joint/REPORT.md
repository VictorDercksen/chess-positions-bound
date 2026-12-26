# Track: joint count of `Inv`, K and the check conditions

Labels: PROVED (argument here, not Lean), COMPUTED (program named), CONJECTURED. All numbers count both sides to move. "Plain" = no castling right, no en
passant target. K = "men + K1(pawn columns) <= 32", cap 5. Conditions were not changed, so nothing new was scored for truth; hidden set not opened.

## 0. Result

| Variant (with `Inv`) | plain | castling right | en passant | total, ALL positions | arithmetic |
|---|---|---|---|---|---|
| **K + L1, two weight terms per side** | 8.7476e44 | 3.62e42 | 8.94e42 | **8.874e44** | floating point |

Castling and en passant positions use the same conditions K and L1 with one weight term. Positions with both a right and a target (4.3e40) use L1 only.
With castling and en passant bounded by `Inv` alone (exact 1.7427e43, kernel track) the total is 8.922e44.
Size of the sets: K + L1 plain 7.525e44 +- 0.031e44 (own Monte Carlo), 7.50e44 (bench); all positions 7.59e44. The bound is 16 percent above the set.
K + C (all distances) with two terms is still running (section 7). No value for it yet.

## 1. Number of automaton states (COMPUTED, step1.cpp)

State at a file boundary = (white pawns a, black pawns b, facing pairs f, automaton state), after merging states with equal limits for every completion.
Limits of a final state: m + d <= T = 30 - a - b - K1, cut to the largest value that `Inv` allows. No state dies: with K1 <= 6 there is always room for two kings.

| after file | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| reachable, cap 5 | 1 | 50 | 388 | 3569 | 6896 | 12639 | 13607 | 12946 | 1002 |
| merged, cap 5 | 1 | 50 | 384 | 1992 | 3249 | 4333 | 4465 | 5077 | 987 |
| per triple (a,b,f), mean / max | 1 | 1 | 1.8 / 5 | 7.0 / 17 | 11.4 / 32 | 15.2 / 44 | 15.7 / 50 | 17.8 / 52 | 3.5 / 6 |
| merged, cap 4 | 1 | 50 | 337 | 1214 | 1939 | 2630 | 2780 | 2962 | 738 |
| lumped, cap 5, eps 2e-5 (section 2.5) | 1 | 23 | 109 | 541 | 1011 | 1681 | 2498 | 3575 | 663 |

The word classes give only 50 groups (class, white, black, facing) per file.

## 2. Method (jdp.h, pst.h)

1. *Colour-blind files* (PROVED). Within a file, king lines and the check status depend on occupation, not on the colour of a pawn, except on at most two squares:
   next to M's king (black pawn forbidden) and next to D's king (white pawn gives check). So the sweep of a file keeps only the NUMBER of pawns (0 to 6) and the letters on these
   squares. At the end of the file each word of that length is added through the 50 groups. No prefix automaton is needed inside a file.
2. *The sweep of a file does not depend on the pawn state.* One list of operations (source, target, shift, weight) is made per file and king pair and run for each pawn state
   on a block of at most 16 x 16 numbers (officers of M, officers of D).
3. *Windows.* D's king matters only in the files kf-w..kf+w, w = max(2, DK). For fixed M king the files before the window are shared by all D kings, and behind it
   all D kings are added into one vector per (lines of M's king, status).
4. *Mirror.* D's king on files a to d, M's king anywhere, times 2; colours times 2. This uses that K1, `Inv` and L1/C are symmetric (a statement on the conditions, not on reachability).
5. *Dominating lumps* (lump.h; PROVED: limits compared on all completions by induction from the last file). A pawn state may be replaced by one whose limits are at least as
   large for every completion. The count can only grow. Pointwise test: 1.9e7 random column vectors, no violation. Estimated losses are too small by a factor of about 7:
   eps 5e-4 per depth was estimated at 0.4 percent and cost 2.8 percent.
6. *Merged statuses* (MERGE=2). Tables for a checker are nearly multiples of each other: pawn : R/Q : B/Q = 1 : 1/2 : 1/2. One table for "no checker, pawn, R/Q, B/Q" and one for a
   knight cost 1.1 percent; one table for everything (knight 18/64) costs 4.1 percent. Behind the window there are then 2 (or 1) statuses instead of 5.
7. *Letters* as in the lastmove track: tables c with W(v;E) <= sum c_t(m,E) X_t(v), checked for all class vectors, D's bound nondecreasing in E (fit.py, fit2.py).

Cost of one K+L1 run (one pair of weight terms, all king pairs): 9 to 11 minutes with cap 5, 2.5 minutes with lumps 5e-4, below 400 MB.

## 3. Checks (COMPUTED)

- Brute force from the definitions on 14 small boards (3x3 to 2x6, with en passant, forced rooks, double checks; constants of K and `Inv` lowered so that both cut):
  largest relative difference 4e-7 (test.log, test2.log, test3.log). The version in modular arithmetic agrees exactly on 5 boards (testmod.log).
- K off, plain L1: all 149719 coefficients equal those of lastmove (1.4e-7), bound 1.21127e45 as there. K off, castling 4.714e42, en passant 1.024e43, both 4.3e40: as there.
- L1 off, pawns on the full board: distribution of (f, T) against direct sampling with `KAuto.eval` for 3 king pairs: chi2 185, 162, 153 for 177, 177, 178 cells (jcheck.cpp).
- Monte Carlo on the full board from the definitions, with exact letter counts (mc.cpp), one-term K+L1: 1.0712e45 +- 0.0052e45 against 1.0730e45 from the DP. With K off 1.2122e45 +- 0.0050e45
  against 1.21127e45.
- Letter counts of mc.cpp and of the sample file agree on all 43991 plain bench positions in K+L1.
- Prediction from the bench sample for two terms: 8.70e44 +- 0.08e44 against 8.7476e44.
- Signed coefficients: the sum of absolute values is 2.2 times the result, so float rounding (below 1e-5 per coefficient) is harmless.

## 4. Failed ideas and mistakes

- Dropping the facing count f (K without the budget of `Inv`): the set grows from 9.56e44 to 1.38e45. Cap 3: K+L1 9.24e44.
- Basis of pawn numbers (k1..k4) instead of pawn states: smaller only up to file 3, the cost is in the last files. Not used.
- Evaluation at points instead of polynomials in the officer numbers: no gain on paper, because the cut m + d <= T is sharp.
- My first weight selection filtered D's class table as if D had no men on far lines. The bounds were valid but the weights poor; found because DP and sample prediction differed by 5.6 percent.
- Double checks at full distance together with K: 344 s for one of 64 kings (cap 4), about 6 hours. Not run.

## 5. Lean candidate

### 5.1 How the times were projected
MEASURED here (lrun.sh, Lean 4.37.1, `decide +kernel`, steps of 5 `Nat` operations): 3.3 us per operation on 1 kB numbers, 64 us on 100 kB, 0.59 ms on 1 MB, that is
about 1.65e9 bytes per second and operation plus about 3 us overhead. The kernel refuses numerals above a limit between 1 and 4 MB (LEAN_NAT_MAX_SIZE).
CONJECTURED model: 2.5 operations per term of an in-file step, 5 per term of a file-end transition. "Terms" are counted by the C++ programs, not estimated. "Steps" are the entries of the operation
lists, each acting on the whole packed vector of pawn states. Every time below except (a) is such a projection; no joint step has been run in Lean.

### 5.2 Comparison (values: plain positions; "exact table" = the letter table was checked for all class vectors)

| Variant | plain bound | steps in files / at file ends | digits processed | digit | kernel time | literals |
|---|---|---|---|---|---|---|
| (a) K alone, prototype of LEAN_R3.md | 1.0715e45 | not counted | | 120 bit | 39 min + 13 min tables (MEASURED there) | 7 GB |
| (b) K+L1, one term, 17/32, 17/32, 3/4 for both sides | about 9.45e44 (sample, not run) | 1.5e7 / 6.2e6 | 3.6e12 | 240 bit | 54 h | over 100 GB |
| (c) K+L1, two terms per side | 8.748e44 (COMPUTED, exact table, float) | 6.1e7 / 2.5e7 | 1.4e13 | 240 bit or more | 9 days | |
| (d1) = (b), lumps 5e-4, five statuses | 9.723e44 (COMPUTED, exact table, float) | 1.5e7 / 6.2e6 | 9.9e11 | 240 bit | 15 h | |
| (d2) = (b), lumps 5e-4, one status, factors 1/2, 1/2, 9/32 | 9.853e44 (COMPUTED, exact table, float) | 7.8e6 / 3.2e6 | 4.1e11 | 240 bit | 6.3 h, up to 9.5 h | tens of GB |
| (d3) = (c), lumps 5e-4, two statuses | about 9.1e44 (not run) | 4.2e7 / 1.7e7 | 2.4e12 | 240 bit | 1.5 days | |
| **(e) K+L1, officers without colour, one weight point, no status, lumps 2e-5** | **about 8.66e44 (NOT rigorous, see 5.3)** | 3.1e6 / 1.8e6 | 3.4e10 | 240 bit | **0.6 to 2.6 h** | 5 to 10 GB |

Of the variants with a checked table, only (a) fits safely into 6 hours; (d2) is at or above the limit. **Candidate: (e).** It is the best and the cheapest joint
variant, but its table of constants still has to be proved. Reason: (b) to (d) store up to 16 x 16 digits (officers of M, officers of D) per pawn state, (e) stores one number of officers.

### 5.3 Variant (e) (jmainbl.cpp with BLIND=1, blind.cpp, blindfit.py, blval.py)
Shape u: both kings, coloured pawns, n uncoloured officers. No check status. Weight of u, a product over squares:
- officer first on a line of M's king: 3/4; a knight's move from M's king: 7/8;
- officer next to D's king: 29/32; a knight's move from D's king: 61/64 (an officer can have one weight of each king);
- white pawn that checks D's king: 7/8.
N(u) = number of ways to give the officers colours and letters such that `Inv`, L1 and M's king is safe. Needed: N(u) <= c(n, a, b, cap) * weight(u), cap = min(38 + f - 2a - 2b - n, 16 - a - b).
Then the plain count is at most 4 * sum over (n,a,b,f,T), n <= T, of P * c, with P from the packed sum. P without scaling has 104 bits, the common denominator 134 bits, so 240-bit digits suffice.
- COMPUTED: P for all king pairs in 50 s (float). Loss with exact N(u) on 80 bench positions for each of the 30 commonest (n,a,b,cap): 1.152.
- COMPUTED: DP bound on these 30 tuples 5.463e44 against 4.749e44 +- 0.056e44 positions there (bench), ratio 1.150. They hold 63 percent of the set. The value 8.66e44 is this ratio times 7.525e44.
- NOT proved: c was the maximum over about 290 class vectors per tuple, not over all. The true c can only be larger, so 8.66e44 is a LOW estimate of the final bound.
- Without lumps about twice the time and about 0.1 percent (estimate) better. Two weight points: loss 1.122 on the sample, twice the time. Simpler weights 7/8, 15/16 (and 7/8 for the pawn): loss 1.183, 205 bits.
- With castling and en passant: + 9.42e43 as now in Lean gives about 9.60e44; with `Inv` including king safety (+ 1.74e43) about 8.83e44. That second step is worth as much as the choice of variant.

First thing to do: a rigorous c. Full enumeration of class vectors is too large (CONJECTURED: over 100 hours in C++). Safe fallback, PROVED idea: use the one-side tables, W_M(v;E) <= sum c_t X_t(v)
and the same for D; then the sum over colourings is a coefficient of the product over officers of (z x_M + x_D), which depends only on the numbers of flagged officers. That is a small
finite check, but its loss is that of the one-side tables first (1.16 with two terms, 1.25 with one), so expect 9e44 to 9.5e44 instead of 8.66e44.

### 5.4 Modules
One module per square of M's king (64), one theorem per square of D's king on files a to d (about 1800): input literal = vector before the window, output literal = contribution behind
the window. By the counts above a theorem creates 1 to 2 GB of intermediate numbers, which the kernel keeps, so do not put two D squares into one theorem. Split vectors into parts below 1 MB.
At a file end pack all line states and pawn numbers of one pawn state together; without that packing the overhead of 3 us per operation dominates (the 2.6 h case).

### 5.5 Lemmas, in the order in which they are needed
1. *Uncoloured shapes.* Board -> (kings, pawns, officer squares); number of boards over a shape with `Inv`, L1, king safe = N(u). From `NearCheck.unique`, `atkFrom_iff`, `attacked_iff`.
2. *Table.* N(u) <= c * weight(u) (5.3). The hard one; settle it in C++ before any Lean work on 4 to 8.
3. *K as a limit.* From `KInv.accepts5`: n + a + b + 2 + value <= 32.
4. *Lumps.* Order on pawn states, map rep_d with p <= rep_d p, transitions monotone (finite check: states x 50 groups), limits at the end monotone. Hence the count with lumps is not smaller.
5. *Files.* For fixed occupation of a file only the letters at the two special squares matter; the number of words with given letters there by group (class, a, b, f) is a finite table.
6. *Transfer step.* Weight of a shape = product over files with the line states of both kings; sum over shapes = matrix product (as CountGeo, second king and window added).
7. *Window.* Outside kf-2..kf+2 the D king has no influence, so vectors behind the window may be added.
8. *Packing.* Digit bounds (sum of all digits below 2^240) and the packed step = the step on coefficients.
9. *Symmetry.* Mirror and colour flip leave `Inv`, L1, K invariant: X w l r = X w (flip r) (flip l), and reversal with exchange of colours. Without them 4 times the time.
10. *Evaluation* by `decide +kernel`, then the sum with the bound for castling and en passant.

## 6. Risks
- (e): the table c (item 2). The projected kernel times rest on a throughput test, not on a prototype of the joint step.
- 8.874e44 is floating point (32 bit) with tables from a linear program checked in 64 bit; no exact integer was computed. A program for exact values in modular arithmetic exists and is tested on small boards
  (jmainmod.cpp, exact.py), but its full run was not finished.
- Castling: a rook on the corner that gives check is not counted as a checker (only makes the bound larger).

## 7. Background runs
`queueE.sh` (restartable by `bash queueE.sh`, finished units in out/ are skipped): K + C(7), at most one checker, terms 11 and 21, five modular runs, terms 12 and 22. Evaluate with
`python3 fit2.py 7 5L.00002 2 2 .5352,.5254,.7542 .4132,.4421,.7399 .5026,.5022,.7634 .4402,.4596,.7907 C7_11 C7_12 C7_21 C7_22`, then add the double checks (7.838e43, lastmove, K not used) and 1.26e43
for castling and en passant. That adds a bound from another track; it is valid because "at most one checker" and "double check" are disjoint cases.
