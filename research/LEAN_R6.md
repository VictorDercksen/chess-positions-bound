# R6 step 1: compression of the pawn states in Lean (28 Dec 2026)
PROVED = checked by the Lean kernel. COMPUTED / MEASURED = by a program. Branch r6 in /home/claude/wt-r6 (not pushed). Programs and
logs: /home/claude/r3/tracks/r6/lean/s1/ (copies in research/r6 of the branch).

## 1. What is proved (theory, independent of weights, table and machine)
| Module | Content |
|---|---|
| R6Lump | `ET`: a file as an additive monotone function of ten sums over words (types 0 to 6 = number of pawns, 7 to 9 = one white pawn, two pawns with the lower / upper one white). `TT` the same for several files, `VF_le`: the present `VF` <= `TT` of the pattern values `UU` of the pawn state. `HC_eq`: a machine with other functions is evaluated by the same recursion. |
| R6Step | one evaluation step of the machine in packed numbers (`VecF.step`, `StepF`), combinations divided by 2^sb before the cells |
| R6Cert | packed pattern values with division (`LL`, `Pk.up`, `Pk.dn`, `Pk.cut`, `Pk.cat`), comparison of all digits by one subtraction (`cmp_digits`) |
| R6Rel | `Rel`: state <= combination of functions for all patterns; `Rel.of_blk`, `Rel.step`, `PairLE.of6` |
| R6Fin | forms for the kernel, list of all patterns (`cover`, `blk_all`) |

Main abstract statement (Lemma 3):

    theorem VF_le_HC (hf : FlOK fl) (h : forall k-lists kappa allowed by the files, forall i, E * UU H k pi kappa i <= E' * CC B top k t kappa i) (i) :
      E * VF H fl k pi i <= E' * HC B top fl k t i

`B` is ANY table of nonnegative integer coefficients, `top` any values at the end, `fl` any files with `FlOK`.
Difference to the paper: the inequalities at depths 3 to 7 are not needed. The machine is a recursion of its own; only ONE inequality
is checked, before file 2 (359 states, 79 functions). Files 1 and 0 use exact states (50 and 1).

## 2. The machine
- Functions before files 7 to 2: 169, 179, 179, 159, 139, 79 (states 4388, 3762, 3635, 2651, 1653, 359), chosen by kxs.cpp for the present table.
- CORRECTION to kx.cpp: its functions reach 2^30 times the usual size at rare numbers of officers. In real sums this is nothing, but it takes
  30 bits of every digit. kxs.cpp adds a small cost for it (DEL) and bounds the covers (KAP): 2^15 instead of 2^30. kx_f.txt has the same fault:
  the final machine of r6 / r6b must be made with kxs.cpp.
- Integers: coefficients 20 bits (16 bits cost 0.4 percent more), each function has its own scale, everything rounded up. research/r6/mach.txt, 0.85 MB.

## 3. The certificate
Files 6 and 7 are packed: at most 49 pairs of types x 31 numbers of officers, digits of 80 bits, own unit for each number of officers.
Files 2 to 5 one type at a time; only patterns with at most 16 pawns (more is impossible, proved). Blocks by the types of files 5, 4, 3.
COMPUTED with exact integers (cert6.cpp): 244593 patterns x 359 states, 0 violations.
PROVED (R6CertAll):

    theorem Chess.R6.rel8 : Rel (Hv hX) BM topF 8 Tb0 (fun t => [(1, t)]) (2 ^ 149) 1

that is 2^149 UU 8 pi kappa i <= CC BM topF 8 0 kappa i for the first state and all lists kappa of types that can occur with M's king on any file.
Axioms propext, Classical.choice, Quot.sound.

MEASURED (one Lean process, nice 10, load 2.5 to 3.5 on 2 cores; every module needs 20 to 35 s for its start, that is reading the machine and rebuilding the pawn states):
| Module | time | peak |
|---|---|---|
| R6Num (tables, values at the end, sizes) | 96 s | 1.64 GB |
| R6StL (machine for the certificate), R6StU2 to 7 (exact states, written out) | 20 s; 18, 31, 54, 51, 47, 54 s | 1.53 GB |
| R6Top0 to 2 (files 6 and 7 packed) | 160, 98, 94 s | 1.89 GB |
| R6Blk, 27 modules, 54 to 196 s | 2829 s | 2.33 GB |
| R6CertAll | 123 s | 2.16 GB |
| certificate, sum | 1.0 h | 2.33 GB |
| R6StF (tables for the evaluation) | 123 s | 1.88 GB |
.olean files of the certificate: about 0.17 GB (with the evaluation tables).

## 4. Evaluation and the theorem for all positions
PROVED (R6Final, axioms propext, Classical.choice, Quot.sound; same weights, table hh, bad shapes and special positions as R5Final):

    theorem Chess.reachable_card_lump : exists f : {p : Position // Reachable p} ->
        Fin 1004319965060716890445482722935869923856810200, Function.Injective f

| | present (R5Sq) | compressed (R6Sq) |
|---|---|---|
| good shapes, 4 x 64 squares | 9.54477e44 | 9.69169e44, +1.54 percent (0.92 to 3.14 per square) |
| all positions | 9.89628e44 | 1.00432e45 (weaker, it is the test) |
| square 33, number of positions per quarter | 1.88369e42 | 1.91870e42, +1.86 percent |
| square 33, whole module | 163 s, 3.59 GB | 48 s, 2.06 GB |
| square 33, evaluation without the start of the module | not measured | 20 s |
| all 64 squares | 10180 s, 89 to 212 s each | 3317 s, 41 to 71 s each |
| largest memory | 3.59 GB | 2.13 GB |
| .olean files of the squares | 111 to 146 MB each | 5.4 MB each |

Of the 41 to 71 s about 25 to 30 s are the start of each module (rebuilding the pawn states, which the squares do not need).
Rounding in the 176-bit digits costs 0.02 percent (square 33) to 0.23 percent (square 67), COMPUTED with 240-bit digits.
Controls: value lowered by 1 REFUSED, bound lowered by 1 REFUSED, correct ones accepted (CC0 to CC2). Certificate for types 0 0 0 0 with the
exact side doubled: REFUSED, the correct one accepted (CD0, CD1). A small change of a coefficient has NOT been tried in the kernel.
NOT DONE: `lake build` from the sources (modules were compiled one by one with le6.py, on top of the .olean files of wt-r3), external checker.
R6Final is not in the root ChessBound.lean.

## 5. Problems met
- `@[reducible] def` does not help the kernel (only `abbrev` does): comparison of the tables ran out of memory until changed.
- Without the size limit on the functions (section 2) the evaluation is still correct, but loses digits.
- Rows of the machine for a file beside M's king with 3 or more pawns ignore the forbidden square of a black pawn; part of the loss comes from this.

## 6. Next steps
1. New table or new final classes: new constants, then kxs.cpp (11 min), pipe.sh, R6Num to R6CertAll again (about 1 h). Other weights with
   the same table: `rel8` stays valid as it is. More line states with the same table: the packed blocks stay valid, but `topF` (i / 8, eight line states
   per number of officers) and the lemmas that use it must be restated. Coloured officers: `Hv` with more digits at the end; the packed index n (31 values)
   becomes (n, colour split), so the certificate grows by that factor.
2. The machine must be made with kxs.cpp (DEL, KAP), and the value should be computed with ev6.cpp (integers), not only in floating point.
3. More lines of D's king change `Cell`, `dOp`, `Bd` (rows of 8 digits) and `fileAt`. R6Lump uses only that a file is additive and monotone,
   so the proofs carry over after changing `dOp`; the certificate does not see the lines.
4. Save the start time of the modules: `md` should not call `mach` for the squares (expected gain 25 s of 50 s per square, not tested).
