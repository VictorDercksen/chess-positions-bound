# Track: proof kernel classes

## Result

Condition K: `men + K1(pawn columns) <= 32`, added to `Inv`. K1 is the least number of captures that can
produce the eight pawn columns in a relaxed model with 6 states per file boundary.

- Score 9.558e44 (+- 0.075e44), 0 of 106307 legal positions rejected. Baseline `Inv`: 12.02e44.
- Rigorous upper bound for the number of positions satisfying `Inv` and K, C++ with exact integers:
  **1038317618575837935503409956604202313962230971 (1.0384e45)**. This is COMPUTED, not proved in Lean.
- The bound is about 8 percent above the size of the set. The excess is in the count, not in the condition.

## 1. Conditions

### 1.1 Model

The column of a file is the word of its pawns from rank 1 to rank 8 (W, B), at most 6 letters. At the start each is WB.
A pawn changes file only by a capture, to a neighbouring file. Between files f and f+1 there is an edge state
e in {0, WR, WL, BR, BL, *}: no pawn crossed, exactly one white/black pawn crossed to the right/left, or two or more
crossed. Cost |e| = 0,1,1,1,1,2.

X(w; l, r) in {0, 1, infinity} is the least number of pawns captured by PIECES on a file whose column goes from WB to w,
when exactly the crossings l (left edge) and r (right edge) occur in some order. X = 0 if l or r is `*`. Steps on a file:
- P: a pawn with no enemy pawn in front of it promotes and disappears;
- D: a pawn leaves by a capture (edge crossing);
- A1: an arriving pawn replaces an enemy pawn; A2: an arriving pawn is inserted anywhere (it took a piece);
- A3: an arriving pawn promotes at once (column unchanged);
- C: a piece captures a pawn (cost 1).

`K1(w_1..w_8) = min over e_0=0, e_1..e_7, e_8=0 of sum |e_i| + sum X(w_i; e_{i-1}, e_i)`.

### 1.2 K: reachable implies K1 <= 32 - men (PROVED on paper; the finite lemmas are COMPUTED exhaustively)

Induction over moves. Claim: some e has total cost <= captures made so far = 32 - men.
- Start: e = 0, X(WB;0,0) = 0.
- Quiet moves: a pawn cannot pass another pawn on its file, so columns do not change. Castling: same.
- Promotion without capture: the promoted pawn was on the 7th rank (2nd for Black), so nothing is in front of it.
  Column changes by P: X does not increase.
- Piece takes piece: columns unchanged, captures +1.
- Piece takes pawn: step C, X increases by at most 1, captures +1.
- Pawn takes pawn or piece, from file i to i+-1: add the crossing to that edge (0 -> single, single -> *, * -> *), cost at
  most +1. File i makes step D, the other file A1 or A2, X does not increase. Captures +1.
- En passant: A1, because no pawn stands between the captured pawn and the square passed over.
- Capture with promotion: A3 on the target file. It must be separate, as the file may already hold 6 pawns.

Local lemmas used: X(w';l',r') <= X(w;l,r) (+1 for C) for all words of length <= 6, all 36 edge pairs, all steps; and
|e + crossing| <= |e| + 1. `verify.cpp`: 188712 cases, 0 violated. It also makes 10.5 million random kernel states: K1 never
exceeds the number of captures, and equality is frequent.

`min(K1, 6)` is enough: capping at 6 instead of 5 gives 9.5580e44 against 9.5581e44.

### 1.3 Why it works (COMPUTED)

About 75 percent of the mass of `Inv` has budget slack 0: every capture must free two files. `Inv` does not know that the
two files are adjacent and that the capturing pawn then stands on the second. Example (label `kernel`): columns
`-|-|-|-|-|-|p|p`, 4 captures. Pairs must be ab, cd, ef, gh, and the capture on gh leaves both black pawns on one file.

### 1.4 Stronger, not counted (same induction argument, more information)

- T: the flow model without lumping, with separate resources: white pawns captured as pawns <= m_w, black captures =
  d_w + m_w, and the same with colours exchanged (m = 8 - pawns - excess, d = missing original pieces). Every capture adds
  to both sides of these relations in the same way.
- TB: T, and promotions on files whose promotion square is light (dark) are at least the light (dark) bishop excess. The
  number of promotions on a file is 1 + arrivals - departures - captured pawns - pawns present, for each colour.
  White promotes on dark squares on files b,d,f,h, Black on a,c,e,g.
  Both filters accept if a side made more than 6 captures and the search up to 6 fails (1 class in the public data).
- Four more linear costs with the same 6 edge states, weights on (white pawns captured, captures by Black, black pawns
  captured, captures by White) = (0,2,1,1), (1,1,0,2), (1,2,0,1), (0,1,1,2): together with K 9.24e44.

## 2. Scores (`bench/score.py`, public data; estimates +- 0.075e44)

| Condition | size | legal rejected | kernel label pass (of 10638) | program |
|---|---|---|---|---|
| Inv | 1.2020e45 | 0 | 10638 | bench/inv |
| Inv + K, cap 4 (49 states) | 9.628e44 | 0 | 3198 | `filtK 1 4` |
| **Inv + K, cap 5 (63 states)** | **9.558e44** | 0 | 2967 | `filtK 1 5` |
| Inv + K and 4 more costs | 9.24e44 | 0 | not measured | lamscore.cpp |
| T | 9.067e44 | 0 | 2065 | `filtT 6` |
| TB | 8.798e44 | 0 | 1124 | `filtTB 6` |

Ceiling. The full kernel search was not implemented and Texel was not run. TB leaves 1124 of 10638 `kernel` positions
(0.18e44); 1019 of them have a pawn on its home rank or a castling right, so blocked squares, which are not a class property,
can explain them (not checked one by one). CONJECTURED: a full class-only kernel test gives at most a few 1e42 less than TB.
The main part of the remaining gap is multiple checks (ledger), which no class condition sees.

## 3. Count (COMPUTED)

| Part | rigorous bound |
|---|---|
| plain positions, both sides, `Inv` + K (cap 5) | 1020890426070465793182896429053351607846527910 |
| castling right or en passant target, `Inv` only (K not used) | 17427192505372142320513527550850706115703061 |
| total | 1038317618575837935503409956604202313962230971 |

Method (count.hpp, bins.cpp, lettab.cpp, combine.py), following docs/counting.md:
1. Fix the king that must be safe (32 squares by mirror; K1 and `Inv` counts are symmetric under mirror and colour flip).
   Files a to h; state = (K automaton state, white pawns, black pawns, facing pairs) x (3 open rays) x (enemy king placed),
   polynomial in the number n of other men. At most 7706 pawn states.
2. Other men that are first on a rank/file ray (o), first on a diagonal (g) or a knight's move away (h) get weights
   a^(o+g) c^h. The run is made for 4 weight points: a in {.75,.85}, c in {.85,.95}, 256-bit integers with overflow checks.
3. A(o,g,h) bounds the number of ways to choose the kinds. Own bishops are bounded by the balanced colour split, and the
   maximum over all colour splits of the free squares is taken.
4. For each bin (king class, n, pawns, slack) rational coefficients c_i with sum c_i a_i^(o+g) c_i'^h >= A(o,g,h) at every
   point are found by linear programming and then CHECKED with exact rationals. Signed coefficients are allowed because the
   four sums are exact.
5. Castling: rook and king squares forced. En passant: squares forced; with castling rights as well, a cruder bound.

Checks: DP geometry against Monte Carlo at 15 points (largest |z| 2.5); two of the exact runs equal the floating point runs in all 10
printed digits; kinds bound never below the exact number on 573 real shapes; the same pipeline without K gives 1.29863e45,
above the known exact 1.19767e45, as it must be. That excess is 8.4 percent; with K the bound is 8.0 percent above the sample
estimate 9.45e44 of the plain part. It comes mainly from step 3 (about 6 percent on the sampled shapes).

## 4. Lean plan

Definitions: `column b f : List Bool` (from `fileCells`), `Edge` (6 values) with `cost`, `add : Edge -> Crossing -> Edge`,
`X` as a table on words coded in 7 bits (15 classes of words), and
`KInv b := exists e, e 0 = 0 and e 8 = 0 and men b + sum cost (e i) + sum X (column b i) (e i) (e (i+1)) <= 32`.

Invariant lemma: `reachable_kinv`, by the cases of 1.2. New work is the effect of each move type on `column` (as in
InvariantFacing.lean, but for the word and not only for `facing`). The local lemmas are one finite check of 188712 cases.

Count: replace the K1 minimum by the deterministic automaton (table: at most 63 states x 15 word classes per file).
- Cap 5: 1, 7, 19, 33, 47, 61, 63, 63, 7 states by depth; cap 4: 1, 7, 19, 33, 46, 49, 49, 49, 6.
- One packed polynomial per (automaton state, open rays, enemy king): 3.4e6 packed multiplications for 32 king squares
  and one weight point (cap 5), at most 1.86e5 per king square; 3.0e6 with cap 4.
- For each of the 4 weight points the C++ run with 256-bit integers takes 255 to 296 s of CPU time.
Assessment: looks feasible as separate modules per king square, but it is much larger than the present evaluation. The time
in the Lean kernel was NOT measured. First step should be a timing of one king square.

What a Lean proof would give (floating point):
- existing method, one weight point (3/4, 7/8), cap 5: plain 1.0568e45 (cap 4: 1.0654e45). With the castling and en passant
  bounds already in Lean (9.42e43): 1.151e45 (cap 4: 1.160e45).
- king safety for castling and en passant too: 1.074e45. Four weight points as well: 1.038e45.

## 5. Failed or rejected ideas

- The cost (1,1,1,1) (the `Inv` budget with adjacency) alone: only 1.186e45. Counting captures alone, (0,1,0,1), is the strong one.
- Dropping flows of two or more pawns instead of lumping them: not sound, as K1 could then exceed the true minimum.
- Two pawns per edge and lumping from three: 9.535e44, but 240 states instead of 63. Not worth it.
- Cap 3: 1.161e45. Most of the gain is at 4 captures.
- One weight point with other values (10/13 or 19/25 for 3/4): worse, 1.101e45 and 1.069e45.
- Exact number of kinds per shape inside the count: too slow; it would remove most of the 8 percent.
- Bishop strengthening from another track (pawns b2, d2 and the c1 bishop): PROVED there, not included. It depends on squares and
  would need extra states in the count.

## 6. Open points

- The induction is a paper proof with machine-checked finite lemmas, not a Lean proof.
- The count depends on the C++ and Python programs being correct; only the checks in section 3 support it.
- The hidden test set was not used or read.

Reproduce: `bash runall.sh` (needs g++ -O2 -std=c++17 -march=native for bins and lettab, `./lettab 2 2 A22.bin` first).
