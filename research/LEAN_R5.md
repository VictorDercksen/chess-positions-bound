# R5: joint count of Inv, K and L1 in Lean (step 0 finished, step 1 and 2 running)

Status words: PROVED = checked by the Lean kernel. MEASURED = timed or computed by a program. PROJECTED = calculated from
measurements, not run. Branch `r5` in /home/claude/wt-r3 (from r3). What is proved so far: section 8.
Prototype files: `/home/claude/r3/tracks/lean5/`; the last version is v6/ (E5.lean, Run.lean, lim.py).

## 1. Target
plain, Table A: 9.4979e44 (computed by the table track, includes 8.68e41 for bad shapes).
With the present Lean bound for castling and en passant (9.4229e43) the total is 1.044e45, above the goal.
So a bound below 5.0e43 for castling and en passant is REQUIRED (computed value with king safety: 1.7427e43).

## 2. Design chosen
Normal form: M (just moved) white, D (to move) black, D's king on files a to d. Factors 2 (colours) and 2 (mirror).
One value function, evaluated BACKWARDS from file h to file a. No sum over polynomials, no forward vectors, no window sums.
- state: pawn state i of the K automaton with (a, b, f), open lines of M's king (3 bits), number of officers n.
- G_d[i] = one packed number, digit 8n + lines = bound for the weighted number of completions of files d to h.
- G_8 comes from the table c. For fixed M the G_d behind the window (files > df + 2) contain no D and are shared by 8 to 32
  squares of D. Each pair (M, D) starts from the shared G_(df+3) and ends in one small number.
- one file: (1) for k = 0..6 add the G_(d+1) of all words with k pawns (independent of both kings), (2) go through the 8 cells
  from rank 8 to rank 1, about 3 operations per k for a normal cell, about 7 on a line of M's king, (3) round up.
- D has only local weights (no lines), so D adds no states.
- a black pawn that attacks M's king is excluded exactly: a second chain for "white pawn on that cell, j pawns below".
- rounding up after each file keeps the digits short. Everything is an inequality in the safe direction.
Lumps are NOT needed: with merging of equal states the machine has 1, 50, 359, 1653, 2651, 3635, 3762, 4388, 795 states
(COMPUTED, pawns.py; fewer than in the joint report because `kA5` is used and the final states are merged by their limits).

## 3. Measurements so far
Value check (compiled Lean, not kernel): M on d4, all D on files a to d, test weights .75 .75 .75 / .875 .875 .75, pawn weight 1:
prototype 4 x 4.13752490743e41 = 1.655009963e42, jmainbl 1.655009949e42. The factor 4 is a missing cell factor at M's king in
the prototype (found by this comparison, fixed in v2/). Only this one square of M was compared.
Kernel (`Eq.refl true` against a Bool, same check as `decide +kernel`), one core, 128-bit digits:
| what | time |
|---|---|
| first version, file h, 1/16 of the states (about 274) | 1.8 s, 6.6 ms per state |
| first version, file e next to M's king, 1/16 (about 166) | 2.8 s, 17 ms per state |
| of the first number: looking up the vector entries | most of it (110 to 200 us per lookup) |
| step (1) alone with paths instead of indices and direct recursors, 1/4 of file h (1097 states) | 0.36 s, 0.32 ms per state |
A complete square of M, or a complete pair (M, D), has NOT been timed in the kernel yet.
States to process: about 1.4e5 per square of M, 9e6 in all (COMPUTED from the state numbers).
PROJECTED: at 1 to 1.3 ms per state 2.5 to 3.5 h in all. This assumes that step (2) becomes as fast as step (1); not yet shown.
With the first version it would be over 16 h, that is too slow.
Memory: the kernel keeps all intermediate numbers, about 0.4 MB per state (PROJECTED), so a theorem may hold about 5000 states.
Pairs with D on file d need two theorems. PROJECTED 4 to 5 GB of stored vectors.
Loading: the transition tables as plain terms took about 1 GB of memory; they must be stored shared or packed.

Precision (compiled, M on d4, weights of Table A except pawn 1, fixed shift of 60 bits per file):
270-bit digits 3.55882e42 | 160 bits 3.56948e42 | 144 bits 1.2e45 | 128 bits 8e49.
So a FIXED shift is useless below 160 bits. Next test: shift chosen per file, with a check of the digit size.

### Final prototype (26 Dec, 23:10), decision point passed
The file step is now one straight-line expression with shared subterms per file and one per table of transitions (no recursion
over lists in the kernel). 152-bit digits, a shift per file from a static growth bound (no digit check at run time), M on d4:
| what | time |
|---|---|
| shared vectors of the square, files h to d (16089 states) | 16.1 s (MEASURED, all states) |
| pair, D on a7 / b7 / c7 / d7 (410 / 2063 / 4714 / 8349 states), one theorem each | 0.8 / 3.1 / 5.2 / 11.2 s (MEASURED) |
| whole square: 16.1 + 8 x 20.3 s | 178 s (PROJECTED from the four pairs; the other D ranks were not timed) |
| all 64 squares | about 3.2 h (PROJECTED; a C++ job was running on the other core) |
Peak memory 4.2 GB in the largest pair, 1.5 GB of it for `import Lean`. The first version of the same day needed 6.2 to 10.7 h.
A complete square of M has not been run in the kernel. The control "wrong value is refused" has not been run yet.

Value: compiled run over ALL D for M on d4 with the weights of Table A, pawn weight 1 and the c of run1.cpp:
3.541316e42, jmainbl 3.541280e42 (per quarter; the difference 1.0e-5 comes from rounding up). Doubles are exact now (factor 64 in those cells).
So the only loss against Table A is the pawn weight 1: +0.63 percent on four squares of M (COMPUTED with jmainbl), about 6e42.
PROJECTED plain total 9.56e44, and 9.91e44 with 3.5e43 for the special positions.

## 4. Open decisions
- Weight of a checking pawn: DECIDED, weight 1 (no second special cell). The table is then c' = max(c for pc = 0, 7/8 c for pc = 1),
  mktab with last arguments 1 1. The row check is the same.
- Doubles: DECIDED, exact.
- "Bad" shapes (Lemma 4 of the table report) need a separate count; the table hypothesis below is only for good shapes.

## 5. Interface to the table (to be fixed in Lean first)
For a list l of officers with class at M's king, class at D's king and square colour:
    NN l a b cap * S * 64^n <= H n a b cap * prod W512(l)       (good l, n = length l)
NN = number of ways to choose colour and kind with M's king safe, at most one near checker and the limits of Inv (checking pawns are
ignored: dropping them only makes NN larger). W512 = 512 times the weight. It follows from NN <= c * prod w and H >= c * S / 8^n.

## 6. Parts and state (27 Dec, after `R5Card`)
| Part | Content | Files | State |
|---|---|---|---|
| C | digits, one cell, one file, rounding | R5Digit, R5Cell, R5File, R5Vec, R5Step | PROVED |
| D | pawn states, table check implies the step (`VecOK.step`, `VecOK.fast`) | R5Pawn, R5Fast | PROVED |
| B | value function = sum over shapes, path of a board (`cell_trans`, `shapes_le`) | R5Path, R5Board, R5Lines, R5Shape | PROVED |
| A | board -> shape, classes, letters, limits (`okL_board`, `few_ofl`, `pair_card`) | R5Geo, R5Hits, R5Facts, R5Count, R5Card | PROVED |
| F | generator of tables and evaluations | R5Eval (lemmas, PROVED), R5Gen (program), R5Num, R5Tab0..7 | tables 0 to 3 accepted by the kernel, 4 to 7 not run; squares not written yet |
| E | colour flip and mirror | R5Sym, R5SymK (`half_total`) | PROVED |
| G | squares to total: `SqLE`, `half_card`, `plain_card` and `reachable_card_of` (hypotheses: SqLE for 64 squares, `PairCard`, CardLE BadB Nb, special positions) | R5Total | PROVED |
| H | program for one square of M: `r5_square F R` gives `sqFR : SqLE F R csFR` | R5Ops (proved), R5Mask (checked), R5SqGen | written, not run (needs tables 4 to 7) |
| T | `TableOK hh Sc` (R5Geo, R5Const) and the bad shapes (`BadB`, R5Total) | branch r5t | other agent |
| S | castling and en passant, 3.3667e43 (`card_of_plain`, `special_card`) | branch r5s | PROVED there |

Main statement so far:

    theorem pair_card (hSc : 0 < Sc) (hT : TableOK h Sc)
      (hc : S (List.range 8) (fun s => VF (Hv h) (fileAt F R df dr) 8 <0,0,0,0> s) <= c * Ew F R df dr) :
      CardLE (Pos F R df dr) (c / Sc)

`Pos F R df dr b`: BoardInv, White's king safe, NearCheck for Black, men + kA5 <= 32, kings on (F,R) and (df,dr), good shape.

### CORRECTION (27 Dec): `TableOK hh Sc` is FALSE
Found by part T: it allows f > min(a, b), where hh = 0, but NN >= 1 for n = 0. So `pair_card` with this hypothesis says nothing for hh.
The squares do not depend on it. R5Total now uses only
    PairCard := forall F R df dr c, PairLE F R df dr c -> CardLE (Pos F R df dr) (c / Sc)
and part T must prove PairCard (`pair_card2` with `TableOK2`, see LEAN_R5T.md) and CardLE BadB Nb (R5Total: BadB).
Item 1 below is replaced by this.

### What part T must prove (exact statements)
1. `TableOK hh Sc` in R5Geo.lean, with `hh` from R5Const.lean (constants cT of tabA1.txt: mktab 3 4 7 8 29 32 61 64 1 1; scale 2^88).
   In words: for l with `Few l` (at most 4, 4, 8 officers per class and king), `good l`, l.length + a + b <= 30, a, b <= 8:
   NN a b f l * Sc * 64^n <= hh n a b f * prod (W512). `NN` counts lists of the 8 officer pieces with `okL`. Checking pawns do not occur.
2. The number of boards with `Nrm b`, `Kg b F R df dr` and `good (ofl (ub b) F R df dr) = false`, over all pairs: about 8.7e41 / 4.

## 7. State (27 Dec): THE FINAL THEOREM IS PROVED
Branch r5, file ChessBound/R5Final.lean, checked by the Lean kernel, axioms propext, Classical.choice, Quot.sound:

    theorem Chess.reachable_card_joint : exists f : {p : Position // Reachable p} ->
        Fin 989628016790905109130406427680813272172134616, Function.Injective f
    theorem Chess.joint_lt : 989628016790905109130406427680813272172134616 < 10 ^ 45

| Part | Positions |
|---|---|
| plain, good shapes: 4 x 64 squares of the king that has moved (`squares`, `pair_cards`) | 9.54477e44 |
| plain, bad shapes: 4 x 371153683502273185451198050343055734512358 (`bad_cardB`) | 1.485e42 |
| castling right or en passant target (`special_card`) | 3.36667e43 |
| N | 9.89628e44 |

How it was compiled: every module separately with `lean -o` (le.py), in the order of the imports, one after the other.
NOT DONE: a complete `lake build` from the sources, a check with an external checker. R5Final is not in the root ChessBound.lean, because a
build then takes about 4.5 h and 8.3 GB of .olean files; use `lake build ChessBound.R5Final` with LEAN_NUM_THREADS=1 (a module needs up
to 3.6 GB, two at a time do not fit).

Changes on the way:
- Digits of 176 bits, Pb = 114, start values 2^24 * hh (R5Scale). With 152 bits the evaluation is correct, but rounding up costs a factor
  3 (d4: 6.08e42 per quarter instead of 1.88e42). Loss now below 1e-6 (compared with 280-bit digits for 3 pairs).
- CORRECTION of section 3: 3.541e42 for d4 belongs to other constants (run1.cpp), not to Table A. With Table A and pawn weight 1 the value
  is 1.88369e42 per quarter; jmainx (pawn weight 7/8) gives 1.87413e42, that is +0.51 percent.
- The values of all pairs come from research/r5vals (dump.lean, ev.cpp; ev.py gives the same numbers for d4). The kernel checks them.
- The pairs with D on file d are split in two theorems (one theorem needed more than 4.4 GB).
- `sq64` in R5TableBad renamed to `sq_64` (name clash with the theorem of square 64).

## 8. Measurements
- R5Num 76 to 131 s, 2.3 GB.
- R5Tab4 1759 s, 3.07 GB with the first form of the checks. After R5Quick (faster forms): R5Tab5 632 s, R5Tab6 698 s, R5Tab7 606 s, 2.1 GB
  (load 4.5 on 2 cores).
- Function of a file with its proof (R5Ops, operations as variables): 10 to 50 ms. Direct comparison with `genL` needs more than
  1 GB, because the kernel unfolds `Nat.shiftRight x 1216`.
- With 152 bits: M pass of d4 files h to d 29 s (half of it computing the numbers), pair D on a1 1.4 s, pair D on d8 12 s, peak 3.41 GB.
- CONTROL (152 bits, pair d4/a1): value lowered by 1 REFUSED by the kernel, bound c lowered by 1 REFUSED, correct value and bound accepted.
- Kernel theorem: `TableOK hh Sc` is false (instance l = [], a = b = 0, f = 1).
- TIME PER SQUARE (176 bits, load 3 on 2 cores): 33: 163 s, 3.59 GB; 00: 159 s, 3.13 GB; 01: 160 s, 3.09 GB; 02: 172 s, 3.07 GB.
  .olean 111 to 146 MB each. ALL 64 squares: 10180 s = 2.8 h, 89 to 212 s each, peak 3.59 GB. The pairs with D on file d are split in two parts, one
  theorem for such a pair needed more than 4.4 GB.
- R5Tab0 to 7 with 176 bits: 69, 76, 147, 391, 843, 548, 322, 523 s, at most 2.14 GB.
- Remaining modules (table, bad shapes, special positions): 75 modules, 3900 s, peak 2.80 GB. R5Final: 4 s, 1.83 GB.
- CONTROL with 176 bits (pair d4/a1): value lowered by 1 REFUSED, bound lowered by 1 REFUSED, correct ones accepted.
