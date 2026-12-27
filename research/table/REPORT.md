# Track: rigorous table for variant (e) (uncoloured officers)

Labels: PROVED (argument here, not Lean), COMPUTED (program named), CONJECTURED. All numbers count both sides to move. Hidden set not opened.

## 0. Result

| Version | plain positions | total, castling and en passant as now in Lean (9.4229e43) | total with king safety there (1.7427e43) | status |
|---|---|---|---|---|
| **Table A** (colour-free, 3103 constants) | **9.4979e44** | 1.0440e45 | **9.6722e44** | exact integers; proof in section 2; kernel check minutes |
| Table B (exact maximum for the 149 largest tuples, Table A for the others) | 8.9342e44 | 9.8765e44 | 9.1084e44 | COMPUTED in 64-bit floating point, rounded up; no cheap kernel certificate |
| joint track, sampled | 8.66e44 | | | a lower estimate, now superseded |

**Table A alone gives less than 1e45 only together with a better bound for castling and en passant positions.** With the bound that is in Lean now (9.4229e43) the total is 1.044e45.
The improved value 1.7427e43 is COMPUTED by the kernel track (`Inv` with king safety); it still has to be proved in Lean. Any bound below 5.02e43 for these positions is enough.

## 1. Definitions

M = side that just moved (king km), D = side to move (king kd). A shape u = both king squares, coloured pawns, squares of n officers. Shapes with a D pawn that attacks km are not counted.
a, b = pawns of M, D. f = facing pairs. cap = min(38 + f - 2a - 2b - n, 16 - a - b).
excess(side) = (N-2)+ + (R-2)+ + (Q-1)+ + (dark B - 1)+ + (light B - 1)+.

Flags of an officer square s (they depend on u only):
- km flag: o (first man on an orthogonal line of km), g (first man on a diagonal line), h (a knight's move from km), or none.
- kd flag: o', g' (next to kd, orthogonal or diagonal), h' (a knight's move from kd), or none.
pc = number of M pawns that attack kd. "Free" = no flag. "Double" = both flags.

**Lemma 1 (PROVED).** N(u) is the number of ways to give the n officers colours and letters such that
1. no D officer attacks km: on o no R, Q; on g no B, Q; on h no N;
2. pc + (number of M officers that attack kd from a kd flag, with the same three rules) <= 1;
3. excess(M) <= 8 - a, excess(D) <= 8 - b, excess(M) + excess(D) <= cap.

*Proof.* A line attack on km comes from the first man on the line, and only a slider of the right kind attacks. This is 1. L1 speaks only of the 16 near squares; adjacency needs no line condition. This is 2.
`BoardInv` gives excess <= 8 - pawns for each side and men + a + excess(M) + b + excess(D) <= 40 + f with men = 2 + a + b + n. This is 3. (The bound 16 - a - b follows from the first two.) QED
So N(u) depends only on (n, a, b, cap, pc) and the class vector: the number of officers in each of the 4 x 4 x 2 = 32 classes (km flag, kd flag, square colour).

Number of class vectors: without doubles and colours there are 5 x 5 x 9 = 225 vectors v' = (o', g', h') and 225 vectors v = (o, g, h), so 50625 pairs, and 101250 with pc = 0, 1 (for pc >= 2, N = 0).
With real colours (o split in two, equal or different colours of the king squares, free squares split) up to 225 x 675 x 2 x 31 = 9.4e6 per tuple and pc. Doubles would multiply this again; sections 2.3 and 2.4 remove them.

Weight: w(u) = product over officers of 3/4 (o, g), 7/8 (h), times 29/32 (o', g'), 61/64 (h'), times (7/8)^pc. A double has both factors.

## 2. Table A: colour-free bound

### 2.1 Side tables
W_D(X; E) = number of letterings of a list X of k officers of D with rule 1 and excess <= E. W_M(X; E) the same for M with rule 2 (at most 1 - pc attackers).
They depend on k, the flags in X and the colours of its squares. Define the maxima over the colours, COMPUTED exactly for all patterns (side.hpp):
- C_D(k; j; E), j = (o, g, h) inside X. Patterns: every split of the o squares and of the unflagged squares into dark and light; h squares of one colour; g squares in any colour (no D bishop may stand there).
- C_M(k; i; E), i = (o', g', h'). Patterns: every split of the unflagged squares; o' and h' of one colour, g' of the other.
These patterns contain all real ones: h, o', h' squares have the colour opposite to their king, g' squares the colour of their king. Exchange of the two colours changes nothing.
k <= 15, because k - 7 <= excess <= 8. E = 0..8.

w_D(k; j; e): start with C_D(k; j; e) - C_D(k; j; e-1), then, from the largest j downwards, raise it to the maximum over w_D(k; j + one flag; e). So
(P1) sum over e <= E of w_D(k; j; e) >= C_D(k; j; E); (P2) w_D(k; j; e) >= w_D(k; j + flag; e); (P3) C_M(k; i; E) >= C_M(k; i + flag; E), C_M nondecreasing in E. P3 is COMPUTED (chkmono.cpp, 0 violations in
37800 cases) and P2 holds by construction. Without the raising P2 fails in 210 of 37800 cases.

### 2.2 The bound
For a set X of officer squares let i(X) be the kd flags in X and j(X) the km flags in X. Define
Nbar(u) = sum over X (squares of M) of sum over e <= min(8-b, cap) of w_D(n-|X|; j(complement of X); e) * C_M(|X|; i(X); min(8-a, cap-e)).

**Lemma 2 (PROVED).** N(u) <= Nbar(u).
*Proof.* Fix X. The number of letterings is the sum over e of [W_D(e) - W_D(e-1)] * phi(e), phi(e) = W_M(X; min(8-a, cap-e)) <= C_M(..) =: psi(e). psi does not grow with e. By summation by parts,
sum [W_D(e) - W_D(e-1)] psi(e) = sum W_D(e) [psi(e) - psi(e+1)] with psi = 0 behind the end, and W_D(e) <= C_D(e) <= sum of w_D up to e. Sum back. QED

Nbar depends only on the numbers of officers by (km flag, kd flag), not on colours.

### 2.3 Exchange step: doubles
**Lemma 3 (PROVED).** Let s be a double with flags (f, g') and t a free officer of u. Let u' be the class vector in which s keeps only f and t gets g'. Then Nbar(u) <= Nbar(u') and w(u) = w(u').
*Proof.* Fix the sides of all other officers. If s, t go to the same side, both sums agree. The two mixed terms are, with B(x, y) = sum over e of w_D(.. + x) C_M(.. + y): for u: B(f, 0) + B(0, g'); for u': B(f, g') + B(0, 0).
The difference u' - u is the sum over e of [w_D(j) - w_D(j + f)] * [C_M(i) - C_M(i + g')] >= 0 by P2 and P3. QED
So a shape with d doubles and F >= d free officers ("good") satisfies N(u) <= Nbar(v', v) with single flags only, where v', v count all kd and km flags of u, p + q <= n (p = |v'|, q = |v|), and the weight is unchanged.

For single flags, with F = n - p - q (table.hpp, tabx.hpp):
Nbar(v', v) = sum over k, s, r of C(F, k-s-r) * sum over e of QM[k][v'][s][min(8-a, cap-e)] * QD[n-k][v][r][e],
QM[k][v'][s][E] = sum over i <= v', |i| = s of binomials(v', i) * C_M(k; i; E); QD[k][v][r][e] = sum over j <= v, |v| - |j| = r of binomials(v, j) * w_D(k; j; e).

**Table A.** c_A(n, a, b, cap) = least integer with Nbar(v', v) <= c * w for all 101250 vectors with p + q <= n. File `tabA.txt`: "n a b cap c  pc v' v" (last three: where the maximum is). 3103 tuples (2066 have P > 0).
COMPUTED by full enumeration in exact integers (mktab.cpp, 128 bit sums, 256 bit comparisons), 24 s. So N(u) <= c_A * w(u) for every good shape: PROVED given that computation.

### 2.4 Bad shapes (more doubles than free officers, that is p + q >= n + 1)
The naive repair (drop one flag of a double, factor up to 32/29 each) fails: it would almost double the bound. Such shapes are counted instead.
**Lemma 4 (PROVED).** The number of positions over bad shapes is at most 2 * sum over n of S(n) * sum over (a, b, f) of F(a, b, f) * N0(n, a, b, cap), where N0 = Nbar without flags and pc = 0,
F(a, b, f) = number of pawn placements on ranks 2 to 7 with these numbers, and S(n) = number of (km, kd, set of n officer squares) with p + q >= n + 1 on a board without pawns.
*Proof.* Removing flags or pawn checkers does not lower N, so N(u) <= N0. A pawn on a line of km can only take away the flag of an officer behind it and gives none, so p + q for the same officers without pawns is at least as large. QED
S(n) is a coefficient of a product over disjoint sets: the 8 lines of km (cut at kd) and the other squares, 62 factors or fewer per pair of kings.
COMPUTED in exact integers (badx.cpp, bad.txt, 3 s): **867980508485637569916970419314750343602000 = 8.680e41**, that is 0.1 percent.

### 2.5 Exact value
P(n, a, b, cap) = sum of w(u) over shapes in K (cap 5, lumps 2e-5), D's king on files a to d. COMPUTED exactly modulo eight 48-bit primes in one run of 112 s (jmodbl.h, jmainx.cpp; value.py: CRT, modulus 2^384, largest scaled value 2^232.8,
common denominator 2^131, sum of all digits 2^234.2, so 240-bit digits suffice).

| | exact integer |
|---|---|
| good shapes, 4 * sum P * c_A | 948919844269132326344868084355811220329093083 |
| bad shapes | 867980508485637569916970419314750343602000 |
| **plain positions, Table A** | **949787824777617963914785054775125970672695083 = 9.4979e44** |
| + castling and en passant as now in Lean (9.4229e43) | 1.0440e45, NOT below 1e45 |
| + castling and en passant with king safety, 17427192505372142320513527550850706115703061 (not yet in Lean) | **967215017282990106235298582325976676788398144 = 9.6722e44** |

The value 8.66e44 of the joint track was too low by 9.7 percent: 8.93e44 is the value with exact maxima (section 3), the rest is the loss of the colour-free step.

## 3. Table B: exact maximum with real colours

The same class vectors, now with the real colour of every square, N(u) computed exactly instead of Nbar.
- Doubles: Lemma 3 holds for N itself if s and t have the same colour (then L_fg L_00 = L_f0 L_0g minus a nonnegative term). What is left: shapes in which a colour X has doubles but no free officer.
- run2.cpp: branch and bound. Vectors are visited in the order of Nbar/w; the search stops when Nbar/w is not above the best exact value. This covers all vectors because N <= Nbar. All colour splits and both relations of the king colours
  are tried. 149 tuples (97 percent of the bound), about 20 min. File exactc.txt: "n a b cap c_A c_B ratio ..".
- left.cpp: the leftover shapes for the same 149 tuples, N from L_fg = L_f0 + L_0g - L_00. File left.txt. Largest N/(c_B w) = 0.9898, so they do not change c_B.
- All sums in run2 have nonnegative terms, 64-bit floating point; c_B is raised by 1e-9 (relative), far above the rounding error. No exact integer run was made for Table B.

| exact c for the k largest tuples | plain (with bad shapes) | total with 9.4229e43 | total with 1.7427e43 |
|---|---|---|---|
| 0 (Table A) | 9.4979e44 | 1.0440e45 | 9.6722e44 |
| 20 | 9.1668e44 | 1.0109e45 | 9.3411e44 |
| 40 | 9.0374e44 | 9.9797e44 | 9.2117e44 |
| 100 | 8.9532e44 | 9.8955e44 | 9.1275e44 |
| 149 | 8.9342e44 | 9.8765e44 | 9.1084e44 |

The gain is 5.9 percent, less than the 8 to 9 percent seen on the three largest tuples: c_A/c_B is 1.09 to 1.11 there but 1.01 to 1.07 for most others.

**Kernel certificate for Table B: I found no cheap one.** Table A leaves up to about 10000 of 101250 vectors open per tuple (median 2400 on the 40 largest), in up to about 90 rows (pc, v'), and each stands for about 100 colourings. The natural check is the packed one
of 5.1 with columns (o dark, o light, g, h, free dark). CONJECTURED 1 to several hours for 100 tuples, after a harder packing of the column vectors that I did not design in detail. Relaxing the constants does not help
enough: with c_A/1.07 on 100 tuples the total with 9.4229e43 is 1.0000e45, not below the target. So at least 40 tuples with their exact constants are needed for that route.

## 4. Validation (COMPUTED)
- brute.cpp: 1200 random shapes on the 8x8 board with 0 to 7 officers, all 8^n colourings and letterings, attacks found by scanning the board, material limits chosen so that they cut (920 shapes). 382 with the kings at distance 2,
  311 with an officer seen by both kings, 118 bad ones. N(u) equals the class formula 1200 of 1200 times (program of the joint track) and the coloured evaluator of this track 889 of 889 times (shapes without doubles, pc <= 1);
  N(u) <= Nbar on all 1082 good shapes with pc <= 1. No failure.
- N(u) <= c_A * w on all 8612 entries of the joint track's blind.txt (n 20 to 26, exact N); largest ratio 0.974.
- chkP.py: P against an independent enumeration in rational numbers for two squares of M's king, up to 2 officers and up to 2 pawns: 34 of 34 coefficients equal exactly (run without lumps).
- P is also consistent with the bench sample within 1 percent (joint report, 5.3).
- 9.498e44 is larger than the size of the set, 7.525e44 plain. Ratio 1.262, as predicted from the sample (1.260, opt.py).

## 5. Lean plan for Table A

### 5.1 What the kernel checks, with counts
1. *Side tables.* For every colour pattern: 15 x 5 x 9 patterns of flags for D and 225 for M (two values of pc), each with all splits of the free squares, k <= 15: about 5e4 patterns. One step per pattern: a packed state
   (72 letter states x 9 excess x 2) gets one more square, 10 to 20 `Nat` operations. About 1e6 small operations, CONJECTURED 5 to 10 s.
2. *P2, P3*: 37800 comparisons each, or 9 packed ones per (k, class).
3. *QM, QD*: 10125 pairs i <= v per table; pack k and e into one number: about 3e4 products each.
4. *Main check.* Row v' fixed, one number with 225 digits of 224 bits (index v) as in CountLVFast.lean. Multiply the digits by den(v) * num(max - v), then all 225 comparisons are one `cmpD` with L = c * 3^8 * 7^8 * 29^8 * 61^8.
   The left side is sum over (k, s, e) of scalar(v', k, s, E) * vector(p, k, s, e), where the vector contains C(n-p-q, k-s-r) and is shared by all rows with |v'| = p.
   MEASURED with real data and `decide +kernel`, all 225 rows (50625 inequalities) of one tuple and one pc: (24,1,1,10): 9627 products, 0.8 s; (20,3,3,8): 20866 products, 0.5 s (lean/A24.lean, lean/A20.lean, made by mklean.py;
   loading of the numbers subtracted). A control with c lowered by 2e-6 is refused by `decide`. L has at most 194 bits there, so 224-bit digits are enough.
   Every tuple by itself: 2066 x 2 x 0.6 s = 41 min. With the sums for each pair (E, e) computed once per (n, pc) and then added per tuple: about 62 x 25 x 8700 products + 2066 x 2 x 225 rows, CONJECTURED 5 to 10 min.
5. *Bad shapes*: 3612 pairs of kings, about 70 factors each, packed in (n, p+q): CONJECTURED under 1 min; F(a,b,f) and N0 are small.

### 5.2 Lemmas, in order
1. Lemma 1 for a board: from `atkFrom_iff`, `attacked_iff`, `NearCheck.unique` (as in 5.5 of the joint report).
2. Letterings of a list of officers = sum over the sublist X given to M of letterings of X times letterings of the rest. `asg` and `subs` of CountLetter.lean do this.
3. Letterings of a list do not depend on its order; so W depends on the numbers per class, and the packed state after adding squares one by one is the generating function. No balancing lemma (`bal_le`) is needed: colours are enumerated.
4. Lemma 2 (summation by parts), Lemma 3 (four cases), Lemma 4. All short.
5. Sum over X by numbers per class = QM, QD formula (`bin`, `S_subs3` extended to 7 classes).
6. Checks 5.1.

## 6. Recommendation and comparison

**Use Table A.** Then prove the castling and en passant bound with king safety.

| Way to less than 1e45 | total | extra kernel time for the table | extra proof work |
|---|---|---|---|
| **Table A + castling and en passant with king safety** | 9.6722e44 | about 5 to 10 min (41 min without sharing) | bound for special positions: 1.74e43 instead of 9.42e43 |
| Table B on 40 tuples + special positions as now | 9.9797e44 (margin 0.2 percent) | hours (CONJECTURED) | coloured class vectors, leftover shapes, exact integers |
| Coloured officers, two weight terms (joint report, (c)) | 8.922e44 | 9 days projected | |
| Coloured, lumps, one status (d2) | 9.853e44 plain | 6 to 10 h projected | |

Against the target "about 9.5e44 in total": Table A is worse (9.67e44); Table B with king safety is better (9.11e44).
The plain bound of Table A lies between (c) and (d2) of section 5.2 of the joint report and is much cheaper than both.

Files for Lean in `forlean/`:
- `TableA.lean` (compiles in 6 s, data only, core Lean): `cA[n][a][b][f]`, `badS[n]`, `badN0[n][a][b][f]`, `pawnF[a][b][f]`, and `badTotal_eq`, the total of 2.4 evaluated by the kernel. Index f, not cap; entry 0 = impossible tuple.
  a counts the pawns of the side that just moved. `pawnF` agrees with `pawn0` of CountTab.lean in all entries, so `pawn0` can be used directly.
- `tableA.json`: the same data.
The constants themselves are NOT proved there: `cA`, `badS` and `badN0` still need the checks of 5.1.

Open points: (1) the packed sum P has not been run in the Lean kernel (0.6 to 2.6 h projected by the joint track); (2) the special positions; (3) the sharing across tuples in 5.1 is an estimate, only single tuples were timed;
(4) the validity of the pawn lumps is taken from the joint track.

## 7. Failed ideas
- Worst colours for the flagged squares only, exact colours for the free ones (run3.cpp): gains 1 to 2 percent of the 9.
- Removing doubles by dropping a flag, or by adding fictitious free squares (gam.cpp): loses more than the available slack of 10 to 15 percent.
- N is not always largest at balanced colours when flags are present, so no simple balancing lemma for both sides at once.
- kd weight only on officers without km flag (makes doubles trivial): costs 6.1 percent on the sample (dbls.py).
- Better weights for Table A: 115/128 and 121/128 for the squares near D's king, 27/32 for the pawn: predicted loss 1.2523 instead of 1.2602, about 9.43e44, but 16 more bits per digit. Free real weights: 1.2427. Not worth it now.

## 8. Files and reproduction
side.hpp, tabx.hpp (tables), mktab.cpp -> tabA.txt, jmainx.cpp + value.py -> P and the bound, badx.cpp -> bad.txt, run2.cpp -> exactc.txt, left.cpp -> left.txt, brute.cpp, chkP.py, mklean.py + leantime.sh (Lean timing).

    ./mktab 3 4 7 8 29 32 61 64 7 8 > tabA.txt
    CK=.875 LUMP=.00002 ./jmainx plain 1 0 5 .75 .75 .875 .90625 .90625 .953125 E2 ; python3 value.py E2 tabA.txt 131
    ./badx > bad.txt ; bash runB.sh        # run2, restartable
