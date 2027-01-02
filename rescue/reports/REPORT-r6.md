# Track r6: the next upper bound (design and computation, no Lean theorem)

Labels: PROVED (argument here or in the named report, on paper), PROVED IN LEAN, COMPUTED (program named), SAMPLED (bench data, not a bound), PROJECTED (calculated from measurements).
All values count both sides to move. 28 December 2026. The hidden data were not opened.

## 0. Result

| | value | rests on |
|---|---|---|
| bound now in Lean | 9.896e44 | PROVED IN LEAN |
| **chosen combination, all positions** | **8.86e44** | COMPUTED, 32-bit floating point with nonnegative terms, relative rounding error below 1e-4 (section 4.3) |
| the same with a wider double check run | 8.76e44 | COMPUTED the same way, kernel time not covered by the estimate |
| chosen combination plus further steps of section 2 | about 7.6e44 to 8.2e44 | NOT computed: product of single gains, partly SAMPLED |
| kernel time of the chosen combination | 7 to 9.5 h at load 3 on 2 cores | PROJECTED from kernel measurements on numbers of the right size and shape (section 5) |

The gain is 10.5 percent. It is smaller than the change of the sets suggests (7.59 to 6.38, 16 percent), because the count of the new set is looser.
The main new tool is a compression of the pawn states (section 3): about 20 times fewer value functions at the large depths for 0.8 percent of loss (1.2 to 2.4 percent on the real evaluation). It pays for everything else.

## 1. Where the 30 percent go (present bound, 9.896e44 against a set of 7.59e44)
Plain good shapes: bound 9.545e44, set 7.50e44 (SAMPLED, 43991 positions), ratio 1.27.

| cause | factor | in 1e44 | basis |
|---|---|---|---|
| (a) uncoloured officers, colours of the squares maximised separately for each side and number (Table A against exact constants) | 1.063 | 0.5 | COMPUTED by the table track |
| constants fixed by rare class vectors that hardly occur | about 1.024 | 0.2 | SAMPLED |
| (b) constants do not know dark minus light officers and the colours of the kings' squares | about 1.033 | 0.3 | SAMPLED (an2.py, 12 largest tuples) |
| weights in use are not the best | 1.018 | 0.15 | SAMPLED |
| (c) product weights at all (what is left with best weights and the constants of (b)) | 1.103 | 0.8 | SAMPLED |
| checking pawn has weight 1 | 1.005 | 0.04 | COMPUTED (R5) |
| (e) bad shapes | | 0.015 | PROVED IN LEAN |
| (f) castling 0.18, en passant 0.155 | | 0.34 | PROVED IN LEAN; 0.04 and 0.06 are possible (section 4) |

(d) The lines of the king to move are not a loss against this set, but they define a smaller set. SAMPLED, plain, K included, with double checks of a possible form:
distance 1: 7.50, 2: 6.79, 3: 6.48, all: 6.28; at most one checker alone: 7.50, 6.56, 6.14, 5.86. With exact forms of the double checks (Lemma 4) distance 3 gives 6.14 + 0.165 = 6.30.

## 2. Improvements: gain and cost
Gain in percent of the total. "Digits" = factor on the length of the numbers.

| improvement | gain | cost | status |
|---|---|---|---|
| lines of the king to move to distance 2 / 3 / 7, one product weight, no status | main part 9.55 -> 8.58 / 8.06 / 7.72 (double checks 0.4 to 0.5 extra) | digits x8 at 2 / 4 / all file borders; distance 7 needs all 8 files for every pair | COMPUTED; 3 CHOSEN |
| double checks by exact patterns | makes the row above valid | a second run with 6.7 pattern states on average instead of 8 line states | COMPUTED; CHOSEN |
| compression of the pawn states | -0.75 (a loss) | number of functions divided by about 8 for a pair of kings, 20 at the large depths | COMPUTED; CHOSEN |
| castling with K, L1 and king safety | 1.6 | about 380 pairs of kings with narrow numbers, 0.35 h | COMPUTED; CHOSEN |
| en passant with K and lines | 0.8 to 0.9 | 3 pattern states, pass with exact pawn states (the compressed one gives only 1.25e43) | COMPUTED 6.37e42 (lines to 3), 7.32e42 (to 1); not chosen |
| exact constants with real square colours for about 100 tuples | about 6 | 180 times more class vectors; 2 to 5 h (guess); squares seen by both kings need an extra argument when no free officer of that colour exists | not computed here |
| T: captures of the two sides and captured pawns counted separately | set -5.2 | new automaton (10^5 states or more), constants depend on the officers of each side; the evaluation itself does not grow | SAMPLED |
| TB: T with the colours of the promotion squares | set -8.2 | as T | SAMPLED |
| T2: only "captures by Black <= missing white men" and the reverse, not their sum | set -2.5 | small change of K and of its Lean proof | SAMPLED (filtT2.cpp) |
| dark minus light officers in the state | about 3 | digits x4 to x6, larger table | SAMPLED |
| own weights for squares seen by both kings | about 4 | table with doubly flagged officers, 80 times larger; no cheap proof found | SAMPLED |
| status digit (no checker / one checker) | 0, or a loss | digits x2 | SAMPLED: useless, 1.194 against 1.144 |
| weight 3/4 for a checking pawn | 0.7 | position of white pawns also on the files beside kd | COMPUTED; not chosen |
| T6 and the corner prohibitions / rule P | set -1.2 / -1.9 | bits for home pawns and corner squares; coloured bishops, which this count does not have | SAMPLED |
| correlation of the two kings | included | squares seen by both kings carry both weights in every pair of kings; what is missing is the row "own weights" | |
| colour factors in Table A | 0 | | dropped (mktabS.cpp) |

## 3. Rules and proofs
### 3.1 Definitions
M = side that just moved (king km), D = side to move (king kd). DK = 3. A square s is *seen* by kd on a line if it is at distance 1..3 on an orthogonal or diagonal line of kd and all squares between
are empty. Checkers are counted in this sense only (knights and pawns as usual).
S1 = plain positions with BoardInv, K, M's king safe, at most one checker of kd within distance 3.
S2 = plain positions with BoardInv, K, M's king safe, exactly two checkers within distance 3, of a form in the list of condition C.

**Rule 0 (from PROVED IN LEAN).** Every reachable plain position is in S1 or S2. `reachable_double 3` with `reachable_kinv` and `reachable_inv`.
Nothing else about legality is used for plain positions.

**Lemma 1 (table for S1, PROVED).** Take a shape u (kings, coloured pawns, n officer squares). Flags of km as now. Flags of kd: o' (g') = officer that is the first man on an orthogonal (diagonal)
line of kd, at distance at most 3; h' = officer a knight's move from kd. Then the number of letterings of u in S1 is at most N(u) of the table report (Lemma 1 there), with these flags.
Proof. A checker within distance 3 on a line is the first man on it, so it has flag o' or g', and it attacks iff its letter is R, Q or B, Q. At most one of the flagged M officers attacks. The rest is
word for word the old proof. QED
Differences for the table: there are still at most 4, 4, 8 flags. An o' square at distance 2 has the colour of the king, so the o' squares may have any split of colours
(side.hpp now takes the maximum over the split; knight and diagonal squares as before). P2 holds by construction, P3 was recomputed: 0 violations of the cumulative inequalities in 37800 cases (chkmono).
Lemma 2 (summation by parts) and Lemma 3 (exchange step for squares with two flags) do not use where the flags come from. So N(u) <= c * weight(u) for good shapes, c = tabN1.txt (exact integers, mktab).

**Lemma 2 (bad shapes, PROVED).** Bad = more doubly flagged than free officers; e = (doubly flagged) - (free) >= 1. Drop the flag of kd on e of the doubly flagged officers. N does not get smaller (a rule less),
the new shape is good, and the weight grows by at most (8/7)^e. So N(u) <= c weight(u) (8/7)^e. The good bound c weight(u) is already in the sum over ALL shapes, so only
c weight(u) ((8/7)^e - 1) <= (1/7) c weight(u) z^(e-1) has to be added, z = 2.2 (e = 1, 2, 3: 1 <= 1, 2.143 <= 2.2, 3.45 <= 4.84, then clear by growth). Now z^e = z^(-n) z^(km flags) z^(kd flags) is a product
weight, so the same pass computes the sum over all shapes. COMPUTED with the final machine: 7.7e40, that is 0.01 percent (S2: 2.3e39 with z = 2.4). QED
This replaces Lemma 4 of the table report (disjoint sets of squares), which does not work when lines of both kings are followed.

**Lemma 3 (compression, PROVED).** Fix the kings. For a file d let the types t be: 0..6 = that many pawns of any colours, 7, 8, 9 = one white pawn; two pawns, the lower white; two pawns, the upper white.
The value function satisfies G^d_i = sum over t of S_(d,t)( sum over (m,i') in tr_d(i,t) of m G^(d+1)_i' ), where S_(d,t) (sum over the contents of the cells) is additive and monotone and does not depend on the
pawn state i. (On the files beside km, one or two pawns with one on the square from which a black pawn attacks km use types 7 to 9; for three or more pawns in the file this exclusion is dropped, which only adds shapes.)
For kappa = (t_d,...,t_7) and N define U^8_i(N) = c(N, i) and U^d_i(t kappa, N) = sum of m U^(d+1)_i'(kappa, N). Then G^d_i = sum over kappa, N of U^d_i(kappa,N) Phi_(kappa,N) with Phi >= 0 independent of i.
Let C^d_j be functions with C^d_j(t kappa, N) = sum over r of b_(j,t,r) C^(d+1)_r(kappa,N), b >= 0, C^8_r(N) = [r = N], and let U^d_i <= sum_j a_ij C^d_j at EVERY (kappa, N), a >= 0.
Then G^d_i <= sum_j a_ij H^d_j, where H is computed by the same recursion as G with the few functions j instead of the states i. Proof: expand both sides in Phi. QED
The inequality is checked once, on small numbers, for all pairs of kings. The specials (types 7 to 9) occur on files F-1 and F+1 only, so patterns with them on other combinations need no check.

**Lemma 4 (double checks, PROVED on paper, not in Lean).** Let Q be reachable, plain, with two checkers within distance 3. By Theorems A and B of the last move track Q contains one of these patterns (jpat.cpp lists them):
x = slider at distance 2 or 3 on a line of kd, all squares between empty, among them the source square s of the last move, and
- y = knight on dst, s to dst a knight's move; or y = BISHOP on a diagonal, x on a rank or file, s and dst on one diagonal; or y = ROOK on a rank or file, x on a diagonal, s and dst on one rank or file
  (squares between k and dst empty, distance at most 3);
- y = pawn beside and below kd, s two squares below kd, x on that file; or promotion: s on the seventh rank, dst on the eighth, files differ by at most 1, y any officer;
- both discovered by en passant: s and the captured pawn's square are neighbours on the fifth rank, x on the file, y on the diagonal.
990 patterns for the 32 squares of kd, 31 on average. The set S2 is replaced by: K, BoardInv, M's king safe, and one pattern, x and y the only checkers.
In Lean `reachable_double` has the weaker condition C (any place of x further out, distance of y relaxed). What has to be added is that s is empty and lies before the real x; the case analysis is the same.
Table: letterings with marks x, y <= 0.0305 c(n,a,b,cap) r(type) * product over the other officers of the weights (km flags as before; next to kd 49/64, a knight's move from kd 7/8, no flag at distance 2 and 3),
r = 1, 1.03, 1.22, 1.01 (x orth y N; x diag y N; x orth y B; x diag y R), 7.4 (pawn), 1.82, 1.86 (promotion), 1.82 (en passant). Proof as Lemma 1, the side table of M starts with the marked letters
(mktab5.cpp: one table with the maximum over the types). c is raised where needed (tabF.txt, +0.27 percent), so that the SAME compressed machine serves both runs. QED

**Lemma 5 (special positions, PROVED).** (a) En passant target: the last move was a double step of a pawn. By Theorem B.2 of the last move track a pawn move without capture and promotion gives no double check,
so there is at most one checker and the table of S1 applies. (b) Castling right: king and rook squares are forced; the forced rooks are counted in the excess: table with rM, rD fixed rooks (mktab3.cpp).

**Test on public data.** `python3 /home/claude/r3/bench/score.py ./rule3x.sh` (Inv, K, and at most one checker within distance 3 or an exact pattern): 0 of 106307 legal positions rejected, set 6.378e44 +- 0.063e44.
With condition C instead of the patterns (rule3.sh): 0 rejected, 6.554e44. En passant: 182 legal positions with a target, none with two checkers.

## 4. The chosen combination

### 4.1 Design
- Kings, coloured pawns, uncoloured officers, table times one product weight, exactly as in R5. New weights near kd: 7/8 (lines, distance 1 to 3), 15/16 (knight square); near km unchanged 3/4, 7/8. Checking pawn: weight 1.
- Lines of kd are followed to distance 3. The value function gets 3 more bits inside the window of 7 files round kd.
- S2: a second run whose state is the part of a double check pattern already seen, others of M near kd do not check. S1 and S2 use the same table up to the factor 0.0305 and therefore the same compressed machine.
- Pawn part: K (cap 5) and the budget of Inv, compressed. Functions before files 0 to 7: 1, 50, 79, 139, 159, 179, 179, 169 (states now: 1, 50, 359, 1653, 2651, 3635, 3762, 4388).

### 4.2 The compressed machine (kx_f.txt; kx.cpp, every pattern checked in 64-bit floating point, violations repaired with a covering function)
| depth | states | functions | loss | patterns (kappa, N) | terms per function (types 0 to 6) | nonzero a_ij per state |
|---|---|---|---|---|---|---|
| 7 | 4388 | 169 | 0.200 % | 310 | 130 (numbers of depth 8, trivial) | 3.5 |
| 6 | 3762 | 179 | 0.196 % | 2821 | 58 | 2.9 |
| 5 | 3635 | 179 | 0.132 % | 26133 | 54 | 2.4 |
| 4 | 2651 | 159 | 0.088 % | 213063 | 44 | 2.4 |
| 3 | 1653 | 139 | 0.134 % | 1.42e6 | 50 | 2.2 |
| 2 | 359 | 79 | 0.036 % | 7.58e6 | 39 | 2.1 |
Total loss 0.79 percent with typical weights. On the real evaluation the ratio to the exact pawn states is 1.012 to 1.024 per king square (measured with an earlier machine with 1.11 percent; cmpu.py); 0.5 to 1 percent of
that comes from dropping the exclusion of black pawns next to km in files with three or more pawns.

### 4.3 Values (COMPUTED)
| part | value | program |
|---|---|---|
| S1, good weight sum | 8.1827e44 | kxn, jm3, val8.py |
| S2, double check patterns | 4.687e43 | mktab5, jpatc |
| bad shapes, S1 and S2 (Lemma 2) | 7.7e40 + 2.3e39 | jm3, jpatz, valz.py |
| castling right, no target (distance 1; factor per N for the tables with forced rooks) | 4.03e42 | mktab3, jm3, valc.py |
| en passant target 1.547e43, target and right 4.5e41 | 1.592e43 | PROVED IN LEAN (LEAN_R5S) |
| **all positions** | **8.852e44**, with the allowance for rounding 8.86e44 | |

Not included: the bad shapes of the castling part (expected below 1e40). Variant with lines to distance 2 for the officers that do not take part in the double check: S2 = 3.78e43, total 8.76e44.
Rounding: every sum has nonnegative terms, at most about 1500 operations lie on one path, 32-bit numbers: relative error below 1e-4, that is 1e41. The table is in exact integers for S1 (mktab) and in 64-bit numbers raised by
1e-9 for the marks and rooks. No exact integer run of the complete bound was made. The bound is about 1.39 times its own set (6.38e44).

### 4.4 Checks
- Present bound reproduced: 9.5494e44 with lumped pawn states against 9.54477e44 in Lean (+0.05 percent, the lumps).
- Pass against brute force from the definitions on small boards: distance 1, 2, 3, double check statuses, king ranks shifted: largest relative difference 2.3e-7 (jtestb, jtestb2; 3x4 and 4x3, all king pairs). The pattern run of S2
  against enumeration on the full board for up to 3 officers and 1 pawn, about 13 random pairs of kings: 4e-8 (jpt.cpp). Its value is 2.8 times the set (0.165e44, SAMPLED), mostly because lines of kd are not followed there.
- Compressed against uncompressed: 64 of 64 king squares larger, by 1.1 to 2.3 percent, never smaller.
- Number of letterings N(u): exact formula against enumeration of all letterings on about 3900 random shapes (tN.cpp): never too small. Table against exact N(u) on 11175 real shapes: largest N/bound 0.993; marked pairs slider + knight on 1939 shapes: 0.76 (chkT.cpp).
- Rules: 0 of 106307 legal positions rejected (section 3).
- A wrong turn: lumps with a large tolerance (eps 0.002 to 0.008) multiply the value by up to 2.7 when the weights change. All values above use the compressed machine or eps 2e-5.

## 5. Kernel time
MEASURED with Lean 4.37.1, `Eq.refl`, one process, load 2.9 on 2 cores (lean/T4.lean): one complete step of a file, all functions, the real combinations of kx_f.txt, random digits of 128 bits, 292 cell operations (three
lines of each king). A wrong value is refused (T1, T2).
| step | digits | time | per function | memory above the start |
|---|---|---|---|---|
| file 5, 179 functions, lines of both kings | 1792 (28 kB) | 2.05 s | 11 ms | 1.1 GB |
| file 2, 79 functions, lines of both kings | 1088 | 0.46 s | 5 ms | 0.23 GB |
| file 6, 179 functions, lines of km only | 224 | 0.38 s | 2 ms | 0.12 GB |

PROJECTED from these (work per square of km: 686 shared functions, 8 x (269 + 428 + 607 + 786) = 16720 functions for the pairs, 8 percent fewer because of adjacent kings; mean 7 ms):
| part | hours |
|---|---|
| S1, 64 squares | 1.9 (up to 3 if every function needs 11 ms) |
| S2 (6.7 pattern states on average, up to 20, instead of 8 line states) | 1.9 to 3 |
| certificate of the compression: depths 7 to 2, 297000 patterns kappa, numbers up to 60 MB in blocks | 0.4 to 1 |
| table for S1 (R5T: 42 min) and for the marks | 1.4 |
| castling, about 380 pairs of kings, narrow numbers | 0.3 |
| bad shapes: one more run with a coarse machine (its value is tiny) | 0.5 |
| en passant as now | 0.25 |
| sum | about 6.7 to 9.5 |
The digit width of 128 bits is an assumption: R5 needs 176 bits because digits of different n differ in size; a factor x^n per officer should make 128 enough. With 176 bits add about a third to S1 and S2.
A pair with kd on file d needs two or three theorems (3 GB otherwise). No stored vectors except the shared ones (2 to 3 MB per square).
A real pair with real cells has NOT been run in the kernel. The certificate has not been timed.

## 6. Plan for Lean, with intermediate theorems
1. *Compression on the present evaluation.* Lemma 3 for the present `VF`: linearity of a file in the functions behind it (`S_vp`, `fileVal_eq` exist), certificate as a finite check per depth, integers rounded up.
   Theorem: the present bound with a loss of 1 to 2 percent (about 1.00e45), but the squares need minutes instead of 2.8 h. This tests the riskiest new part against a known value. DECISION POINT: time and memory of the certificate.
2. *Table with new classes.* `TableOK2` without the fact that adjacent orthogonal squares have one colour (any split for o'), new weights. The generators and checks of R5Table* stay. Kernel 42 min.
3. *Lines of kd.* New cells (line of kd open or blocked, both kings), `fileAt`, `Bix` with 3 more bits, `few_ofl` for flags up to distance 3. Theorem: number of positions in S1 at most 8.19e44 (with step 1).
4. *Exact double check patterns.* From the proof of `reachable_double`: keep the source square. Finite geometry by `decide`. Theorem `reachable_S1_or_S2`.
5. *S2*: marked table, pattern states, evaluation. Theorem: plain positions at most 8.66e44.
6. *Bad shapes* by Lemma 2, one more run with z = 2.2.
7. *Castling* with forced squares (new) in place of R5SpecialCastle; en passant stays. Final theorem: at most 8.86e44.
If S2 is late: S1 with condition L1 for a second checker is no replacement (7.50 against 6.30), so steps 3 to 5 pay only together.
After that, in the order of gain per work: T2 (small change of K), exact colours in the table for the 100 largest tuples, T or TB.

## 7. Failed or dropped
- Certificate of the compression in the coordinates (pawns of the file, function of the next depth): losses of 7 to 50 percent per depth, also with exchange relations (chain*.py, lr.cpp, lr2.cpp).
- Signed coefficients: fewer functions (80 instead of 140) but dense combinations; no gain in time.
- En passant with the compressed machine: 1.25e43, because it does not know the position of black pawns.
- Status digit, colour factors in Table A, counting bad shapes with constants without flags (1.1e43 instead of 1.3e41).

## 8. Files (/home/claude/r3/tracks/r6)
nx.hpp, tN.cpp, split1.cpp, aug*.cpp (exact letterings, samples); gp*.py, an*.py (loss fits); side.hpp, mktab*.cpp (tables: tabN1 S1, t5a, t5p marks, tabF final, t10 .. t22 rooks); kx.cpp (binary kxn), kx_f.txt (final machine), g8f.txt;
jb2.h, jb3.h, jb4.h, jm2.cpp, jm3.cpp, jpat.cpp, jpatc.cpp (passes); val*.py; rule3x.sh, patrule.cpp (rules for score.py); lean/T1 to T4 (timing). q*.sh are the restartable queues.
Final machine: `G8=g8f.txt J0=.5 ./kxn 160,170,170,150,130,70 0 3 kx_f.txt 2` (about 25 min of CPU time), then `bash q16.sh`, `bash q17.sh`.

## 9. Follow-up: how far does the compression carry (finished 28 December; older notes in 9.4 and REPORT2.md)
### 9.1 Candidates, all positions, in units of 1e44
S1 + S2 + castling 0.0416 + bad shapes 0.0010 + en passant (0.1592 as in Lean, or 0.0981 with its own machine, both with 0.0045 for target and right). All parts COMPUTED in floating point with the compressed machines, unless marked.
S2: exact patterns, other lines of kd to distance 1. Castling is the value of A2 in all rows; bad shapes that of A2 at distance 4 (at 5: 0.00098 for S1).
| candidate | lines | S1 | S2 | total, ep as now | total, own ep machine | kernel h, ep as now (PROJECTED) |
|---|---|---|---|---|---|---|
| A1: one table, one machine kx_h | 3 | 8.140 | 0.474 | 8.816 | 8.755 | 11 to 13 |
| | 4 | 7.936 | 0.592 | 8.730 | 8.669 | 14 to 16 |
| | 5 | 7.858 | 0.653 | 8.713 | 8.652 | 16 to 19 |
| A2: one table each for kd near the edge and inside, two machines, same form | 3 | 8.064 | 0.480 | 8.746 | 8.685 | 12 to 14 |
| **target** | **4** | **7.861** | **0.601** | **8.663** | **8.602** | **15 to 17** |
| | 5 | 7.784 | 0.663 | 8.649 | 8.587 | 17 to 20 |
| B: three tables in one machine, 13 types, certificate only at depth 3 | 3 | 7.994 | 0.468 | 8.664 | 8.603 | 17 to 20 |
| | 4 | 7.793 | 0.585 | 8.580 | 8.519 | 20 to 23 |
| | 5 | 7.717 | 0.645 | 8.563 | 8.502 | 23 to 26 |
| C: B with exact constants for all 459 tuples, S2 from B | 4 | 7.310 | 0.585 | 8.097 | 8.036 | B + 9 to 30 |
| | 5 | 7.238 | 0.645 | 8.085 | 8.024 | B + 9 to 30 |
| C30: A2 with exact constants for 30 tuples, S1 PROJECTED | 4 | 7.489 | 0.601 | 8.292 | 8.231 | A2 + 8 to 25 |
| C60: the same for 60 tuples, S1 PROJECTED | 4 | 7.416 | 0.601 | 8.218 | 8.157 | A2 + 8 to 25 |
C30 and C60: value with exact pawn states at distance 5 (7.317, 7.245, COMPUTED) times 1.0135 (measured compression loss of A2) times 1.0099 (distance 4 against 5).
S2 with other lines to 3 (B): 0.432 at distance 4, 0.479 at 5. The best value of all, C at 5 with these, is 7.920, with own ep machine 7.859. **7.7 is not reached by anything computed here.**
The own ep machine costs about 2.4 h more (certificate 1.2, evaluation 0.7, start 0.5).

### 9.2 Kernel time, from the measurements in LEAN_R6.md
MEASURED there: certificate 1.0 h; square 48 s, of this 20 s evaluation with one state for the lines of kd; 28 s start. PROJECTED: digits of 192 bits, factor 1.09; the time grows with the mean number of states behind kd (cntS.cpp):
| | 3 | 4 | 5 |
|---|---|---|---|
| states S1 | 3.14 | 3.57 | 3.84 |
| hours S1 with start | 1.7 | 1.9 | 2.0 |
| states S2, other lines to 1 | 11.7 | 18.7 | 24.8 |
| hours S2 with start | 5.0 | 7.7 | 10.1 |
| states S2, other lines to 3 | 42 | 67 | 84 |
Other parts: table S1 0.7 to 1.5 (R5T: 42 min), marks 0.7 to 1.5, certificate 1.0 per machine (B: 5.8, three tables and 471897 patterns), castling 0.3, bad shapes 1 to 2, en passant as now 0.25.
S2 is now the largest part, not the table (except in C). CORRECTION to section 5: 6.7 pattern states on average was too low, so the 1.9 to 3 h given there for S2 were too low as well.

### 9.3 Table for exact constants (C)
Formulation: for every class vector whose colour-free bound is above the constant, one check for each split of its flagged officers by colour, all splits of the free officers in one product. For 30 tuples 598992 coloured vectors, for 60 tuples 606172
(COMPUTED, constants 1 percent larger). At the price of R5T, 50 ms for each vector, this is 8.3 h; numbers with one more index (dark free officers) make it up to three times as much. So the number of tuples hardly matters: take 60 or all.
No cheaper formulation found: a relaxation that forgets the colours of the officers seen by the other king keeps only 1 to 2 of the 9 to 15 percent. New theory: coloured class formula, exchange lemma per colour, bad shapes per colour.
Exact constants come from a search with a stopping rule (exC.cpp), not from a complete enumeration. They replace the table and the factors, so also the machines (new certificate, 1 h each).

### 9.4 Notes and first values, in the order of the work (some were later corrected above)
**Form of the compressed machine: unchanged so far** (types 0 to 9, coefficients >= 0, functions of (patterns, N)). It is sufficient to check the certificate at ONE depth, the smallest compressed one (2):
U^2_i <= sum_j a_ij C^2_j at every (kappa, N). The files behind it only define the functions C. Possible extensions, not decided: more types (three pawns with a white one next to km); a second index beside N for the
type of kd's square (several tables of constants, the same machine).

Values, COMPUTED unless marked:
- Coloured officers: average loss (bound / set, exact tables for ALL class vectors, SAMPLED average over 36063 positions of S1, lines to 3): one number per side 1.347; with a status 1.323; with dark and light numbers of each side
  1.270; two weight terms per side 1.264, with dark and light numbers 1.218. Uncoloured, one number (chosen design): 1.302. The numbers of the coloured forms are 7 to 60 times longer, two terms need 4 runs. Not worth it.
- S1 with lines to distance 4 / 5 / 7: 7.964e44 / 7.877e44 / 7.837e44 (3: 8.183e44).
- T2: -1.7 percent, T: -2.8 percent (count with the present kind of table, kingless model; less than the sets suggest).
- Constants and weights by the type of the two king squares: about -2.9 percent, the evaluation does not grow.
- **Certificate in exact integers at depth 2, COMPLETE** (cert.cpp, `./cert kx_f.txt g8f.txt 24 56 64 2`): 359 states x 244593 patterns x 31 numbers of officers, 0 violations. Coefficients of 24 bits rounded up (functions scaled by
  powers of two), digits of the functions 56 bits rounded DOWN, true sums rounded UP (40 bits + 20), margin 64/2^20 = 6e-5 on the coefficients a. With 30 / 64 bits the margin 4/2^20 is enough at depth 5. So the compression survives rounding;
  the cost is below 1e-4. The whole check takes 106 s in C++.
- S1 with constants and weights by the type of the kings' squares, exact pawn states: distance 3: 7.831e44 (one table: 8.058e44), distance 5: 7.559e44.
- Exact constants with real square colours by types of the kings' squares (exC.cpp, branch and bound on the colour-free table for all tuples with share above 2e-6, n = 16 to 26): S1 to distance 5 = 7.103e44 (exact pawn states; colour-free 7.559e44).
  Three quarters of the gain come from 30 tuples, those with the smallest budget for their n (cap 7 at n = 21, 8 at 22, 9 at 23, 10 at 24, 11 at 25), where the constant falls by 9 to 15 percent. A cheaper table that forgets the colours of the
  officers seen by the other side's king keeps only 1 to 2 of these percent (exR.cpp).
- A compressed machine for three basis tables (index N x 3) with exact constants is being built (kx2.cpp). THIS WOULD CHANGE THE FORM: index (N, g) in place of N, 13 instead of 10 types (one white pawn among three). Everything else in Lemma 3 stays.
- Number of tuples behind the gain of the exact constants, corrected: 30 tuples give 75 percent, 60 give 89, 100 give 96 percent (ngain.py). For the first 60 tuples the colour-free bound is not enough for 32047 of the
  50625 class vectors; with the splits of the colours these are 648364 vectors (cntC.cpp; 606172 if the constants may be 1 percent larger, 517176 for 3 percent). The table of R5T needs 42 minutes for 50625 vectors, that is 50 ms each.
  At the same price per coloured vector the exact constants need 9 hours, with the longer numbers (two numbers of free officers) more like 10 to 35 hours. PROJECTED. The earlier guess of 3 to 8 hours was too low.
- **Three basis tables with exact constants, compressed (kx_g.txt, 13 types, index (N, g), certificate at depth 3 instead of 2), COMPUTED:** S1 to distance 3 / 5 = 7.499e44 / 7.238e44 (exact pawn states and all 18 tables: 7.374e44 / 7.103e44).
- **The same with colour-free typed constants (kx_c.txt), COMPUTED:** S1 to distance 3 / 4 / 5 = 7.994e44 / 7.793e44 / 7.717e44 (exact pawn states, three basis tables, distance 5: 7.641e44; all 18 tables 7.559e44).
- **Double checks (S2) for the compressed machines, exact patterns, marks with typed colour-free constants, COMPUTED:** with lines to 5 for the checkers S2 = 6.449e43 (other lines of kd to distance 1) and 4.794e43 (to 3).
  It GROWS with the distance of the checkers, because more pairs of old checkers must be allowed. My expectation of 0.33 to 0.38e44 at distance 5 was wrong.
- En passant with the types of a black pawn (kx3.cpp, own machine with 99 to 129 functions, certificate for the pair of adjacent files): 8.871e42 (lines to 1), 7.447e42 (to 3), COMPUTED, against 1.547e43 in Lean.
- S1 to distance 7: 7.685e44 (colour-free), 7.208e44 (exact constants); exact, distance 4: 7.310e44.
- Set with the rules to distance 4 / 5 (score.py): 6.234e44 / 6.186e44 (+- 0.062), 0 of 106307 legal positions rejected.
- S2 with checkers to 4, other lines to 3: 4.315e43; to 5 with the machine for exact constants (marks colour-free): 4.997e43. So the exact constants give S1 + S2 = 7.738e44 at distance 5, total 7.87e44 (7.85e44 if S2 uses the other machine): **7.7e44 is not reached.**
- The types 10 to 12 (three pawns) gain only 0.35 percent and double the number of patterns (471897 instead of 244593). One table with factors by type and number of officers costs 1.5 percent against three tables, two tables 0.13 percent.
  So a run with the UNCHANGED form (10 types, one table, kxs.cpp of the Lean agent for the range of the digits) is under way: kx_h.txt.
- **One table, 10 types, form of the Lean theorem unchanged (kx_h.txt, bC1.g8, certificate at depth 2), COMPUTED:** S1 to distance 3 / 4 / 5 = 8.140e44 / 7.936e44 / 7.858e44.

## 10. Second step after r6final2 (29 December, ranking finished 03:10, data NOT frozen; programs in s2/)
Loss = mean of bound / number of letterings over 35009 public positions of S1 (SAMPLED mean, tables exact where known: 142 of 393 tuples, 88 percent of the positions). S1 to distance 4.
- S1 now: 1.1878. With the complete class vector known 1.1202, with dark minus light in addition 1.1176. So dark minus light in the state gives 0.2 percent: DROPPED. Number of line classes at km: 1.1608 (nine times longer digits). Free weights at both kings: 0.1 percent, the frozen weights are optimal.
- Shapes with a CHECKING PAWN: 2.1 percent of the positions, 5.1 percent of the bound (bound 2.7 times too large). Without them the loss is 1.1534.
- Doubly classified officers: every one adds about 5 percent loss (line and line), 2.7 (line and knight), 1.2 (knight and knight). Own factors (.96, .98, .99) would give 1.1209 instead of 1.1534, but the maximum over all vectors is not checked; the ratio is 1.000 for some shapes, so no local lemma.
- S2: set 2.01e43 (SAMPLED, 1171 positions), bound 5.6e43. Following the other lines of kd (3 squares of km, old constants, relative S2): vertical to 4: 0.910 with no more states; vertical and horizontal to 4: 0.817 with 1.59 times the states; all lines to 4: 0.720, 3.6 times.
  Own table for S2 instead of a factor times the S1 table: about 0.89 (exact maxima, weights of S1).
- Rules for a single checker (score.py, all with 0 of 106307 legal rejected, set 6.234e44): slider in contact needs an empty source square 6.092; checking pawn not on its home rank or blocked 6.205; knight 6.218; far slider 6.193; all together 6.007.
- T2: up to 295000 raw pawn states against 4388. The certificate would grow about in that ratio: DROPPED for this step.
- Types with a black pawn (exclude checking pawns, needed for an own en passant machine too): 1069735 patterns instead of 244593.
- Status (no attacker / one attacker, own constants, COMPUTED maxima for n >= 20): 1.1723 against 1.1819 for the frozen design on the same positions, for twice the states: DROPPED. But shapes with a checking pawn alone fall to 1.197 with the constants "no attacker".
- More one-table machines (4 or 6 groups of kd types instead of 2): loss of the factor form 1.0106 -> 1.0085 / 1.0075, so at most 0.3 percent for two to four more certificates: DROPPED.
- **Checking pawns apart, COMPUTED on the full board** (exact pawn states, constants r6final2, distance 4, s2/jm8.cpp, val8b.py): S1 now 7.2487e44 (E 3.7751, I 3.4735); with no white pawn on the two squares from which it attacks kd: 6.8767e44 (E 3.6560, I 3.2208).
  The shapes with one checking pawn come back as an own run with the constants "no attacker" (value follows).
- One checking pawn as an own run (weights .7656, .875 at kd, all lines to 4, constants "no attacker", factor for n < 20 taken from n = 20 with 5 percent more): 1.800e43. So S1 = 6.8767 + 0.1800 = **7.057e44 instead of 7.249e44, gain 0.192e44** (COMPUTED, exact pawn states).
- S2, own table for each of the two S2 machines instead of factor times S1 table: two marked men: machine I 1.189 -> 1.007, E 1.071 -> 1.011 (exact maxima, distribution of the tuples as in S1). Gain about 11 percent of S2, 0.06e44.
- MEASURED so far in the running job: certificates 3700 to 5500 s each with three jobs on two cores (about 1 h of CPU); S1 28 s per pair, S2 about 50 s per pair for the corner king, both under that load.
- Own S2 table: ONE table for all types of both kings of a machine is enough (factors 0.997 to 1.000 for n = 20 to 25; exact marks for n >= 19, colour-free below). Files s2/S2I.g8, S2E.g8; machines and full S2 value are running (runS2.sh, 100,104,104,90,74,50 functions).
- With the rule that a pawn on its home rank gives no check: the pawn run falls from 1.800e43 to 1.484e43 (gain 0.032e44, COMPUTED).
- S1 without checking pawns, distance 5: 6.8044e44 (distance 4: 6.8767e44), gain 0.072e44 before the growth of S2. COMPUTED.
- Own factors for doubly classified officers (.96 line-line, .98 line-knight, .99 knight-knight): local search with exact letterings on 8 tuples and 2 pairs of types (s2/hill.cpp, 2 starts each, so only a weak test) finds no shape above the bound (largest 0.9999). Mean gain 2.8 percent of S1 (SAMPLED), 0.2e44.
  The proof needs rows for every combination of doubly classified officers, by a rough guess 100 times the present rows: too much before 2 January.
- COMPUTED (exact pawn states): out/u1_pc1.bin 2.72831e+43 E 9.5515e+42 I 1.7732e+43
- COMPUTED (exact pawn states): out/u5_ck1.bin 7.17298e+44 E 3.7338e+44 I 3.4392e+44
- COMPUTED (exact pawn states): out/u_m2.bin 6.92435e+44 E 3.6761e+44 I 3.2482e+44
  (u1_pc1: pawn run with lines to 1 only; u5_ck1: S1 now with distance 5; u_m2: S1 without checking pawns, marks only in files with at most two pawns, one mark per file, as the compressed machine would have it)
- COMPUTED, marks up to three pawns in a file (3782273 patterns instead of 1089851): out/u_m3.bin 6.88077e+44 E 3.6577e+44 I 3.2231e+44
- En passant, own run, lines of kd to 1, constants r6final2, exact pawn states (COMPUTED): out/uep.bin 6.62374e+42 E 3.4752e+42 I 3.1485e+42
- En passant as above with marks in files with at most two pawns only (as the compressed machine with the types for a black pawn): 7.307e42 (COMPUTED), against 1.547e43 in Lean: gain 0.08e44.
- Pawn run with the home rank rule and marks up to two pawns, all lines to 4 (COMPUTED): out/u_pc2m2.bin 1.65239e+43 E 6.9960e+42 I 9.5279e+42
- Pawn run, only files with at most two pawns (the others stay in the main run), home rank rule (COMPUTED, about 1 percent too small because of a shortcut): out/u_pc2d.bin 1.41240e+43 E 5.9456e+42 I 8.1784e+42
- Expected total of the package (before the S2 value; compression factor 1.0138 of the present S1 machines and 1.0025 for the surplus taken over): S1 7.03 + pawn run 0.17 (an earlier version of this line said 0.016, a factor 10 too small) + S2 (running) + castling 0.042 + en passant 0.080.
- Incident: at 02:20 the memory limit of the common group was exceeded and the kernel killed nanoda_bin (pid 8839) of another job. A stopped process of mine from 28 December (exB, 0.79 GB, forgotten) was part of the load; ended now.
- **S2 with an own table and vertical and horizontal lines followed to 4, full board, compressed machines kS_I, kS_E (COMPUTED): 3.989e43 (I 2.2321, E 1.7568), against 5.60e43 of r6final2.**
- S2 with an own table, lines as now (distance 1): 4.910e43 (COMPUTED). Checking pawn in the S2 machinery (one table, vertical and horizontal lines): 2.019e43 with files of three and more pawns counted twice; without them about 1.73e43 (PROJECTED with the ratio 1.412 / 1.652).

### 10.1 Ranking (units 1e44, all positions; now 8.16 = S1 7.383 + S2 0.58 + castling 0.042 + en passant 0.159)
Gains from floating point runs on the full board. S1 and en passant: exact pawn states, carried over to the compressed machine with 1.0138 (loss of the present machines without the part that the runs contain already) and 1.0012 (Lean / C++ so far).
S2: compressed machines kS_*, plus 2 percent for bad shapes and rounding (ASSUMED). Hours = one process on a free core, PROJECTED. Work in days of one agent, my estimate.
| step | gain | value after | hours | work | risk |
|---|---|---|---|---|---|
| 1. own table for S2 (two new machines, old pattern family) | 0.075 | 8.09 | 2 certificates 2, rows 1 | 0.3 | low |
| 2. S2: follow vertical and horizontal lines of kd to 4 | 0.094 | 7.99 | S2 26 to 28 instead of 12 | 0.5 | medium: states, memory, disk |
| 3. checking pawns apart: main run without them, one pawn pattern in the S2 run, home rank rule | 0.18 | 7.81 | certificates E', I' 9 (1089851 patterns), S1 again 9 to 11, pawn run in S2 | 1.5 | medium: three new word types |
| 4. en passant as own run, with the types of step 3 | 0.080 | 7.73 | 5 to 9 | 0.6 | medium |
| 5. all lines to distance 5 | 0.032 | 7.70 | 9 more | 0.1 | low, only time |
Not in the package: marks for three pawns 0.044 (certificates 3.5 times longer); all lines in S2 0.05 (30 h more); doubly classified officers about 0.2 (rows explode); contact checks need a source square, set -0.14 (states); T2; dark minus light; status; more tables.
Package 1 to 4: 7.028 + 0.173 + 0.407 + 0.042 + 0.079 = 7.73. With step 5: 7.70. Hours 52 to 61, with step 5 61 to 70.
- FROZEN 29 December 04:00: /home/claude/r3/r7data/s2 (S2 with own tables and vertical and horizontal lines, 4.013e43 COMPUTED, machines with 51 to 93 functions) and /home/claude/r3/r7data/ep (copy of the data of the evaluation agent). Stage B: 7.383 + 0.409 + 0.042 + 0.095 = 7.93e44 PROJECTED. Data for stage C are running (s2/runC.sh).
- FROZEN 29 December 05:40: r7data/stagec/h_*, hB_* ("no attacker") with the table of r6final2 (not d). CORRECTION: d is 0 for 81 tuples, all of them n = 0 (I had written 45).
- Stage C machines: s2/runD.sh (detached, restartable) makes kB_I, kB_E with kxsb, the integer machines and the certificate (p13/), and freezes r7data/stagec/mach_I3, u8_I3, then mach_E3, u8_E3 (names agreed with the evaluation agent, 13 lists per function).
  The chain gen, fin, evg13 was tested with a machine that has the plain types in place of 10 to 12: same values as evg for two pairs. evg13 = evg of the evaluation agent with black marks (white mark first on a file next to km).
- Pawn run with Es, It, h, c6N (8 squares of km COMPUTED, whole board PROJECTED): 0.143e44 with marks of km only at distance 2 from the pawn, 0.136 with all marks (not certified), 0.145 with none. If files with three or more pawns and files next to km are taken into the pawn run as well: 0.238. So the split is worth 0.095e44.
