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

# Target A2 (frozen 28 December, DK = 4): Interface
File ChessBound/R6Iface.lean (with the data R6Const.lean, written by research/r6/const.py from /home/claude/r3/r6final). Branch r6.
Do not change these two files on one side only.

| | TABLE side (branch r6t) | EVALUATION side (branch r6) |
|---|---|---|
| S1 | `TableS1` | the classes of a board satisfy `Few6 tm td`, `Col6 c`; at most one checker gives `okL`; sum of the right sides over all shapes |
| S2 | `TableS2` | from `DC.S2`: pattern gives `MkOK ty c mk` and `okZ`; run over the patterns; sum of the right sides |
| data | uses `c6`, `fac6`, `mfac6` as they are | machines E and I, certificates, start values `fac6 * c6` |

`tm`, `td` = `ktyp` of the kings' squares (0 to 5). Statements about lists only: no board and no DK in them.

    TableS1: NN a b f l * 32 * 2^20 * 8000^n <= fac6 tm td n * c6 td n a b f * wt6 td l * (32 + 3 * bad6 l)
    TableS2: NN2 a b f l mk * 16 * 100 * 2^20 * 512^(length l) <= mfac6 tm td n * c6 td n a b f * rT ty * wt62 l * (16 + 3 * bad6 l)

- `NN` and `okL` are those of R5 (S1). `Few6`, `Col6` replace `Few`, `Col`: limits by type; the color of an orthogonal square at D's king is free now.
- S2: `l` = officers that are not marked, `mk` = marked officers with their possible kinds (weight 1), a checking pawn is one of the `a` pawns and not in `mk`.
  n = all officers. The classes at D's king are the old ones (`dcls`, distance 1).
- Weights are exact fractions: km 8, 6, 7 / 8; kd / 1000 by type (S1), 64, 49, 56 / 64 (S2).
- BAD SHAPES are in the same statements: `bad6 l` = 0 for a good shape, 2^e for e = (doubly classified) - (free) >= 1. This is Lemma 2 with z = 2 instead of 2.2 and
  2.4 (3/16 * 2^(e-1) in S1, 3/8 * 2^(e-1) in S2). It is implied by the good case: drop e classes at D's king, factor at most (1/0.86)^e, (64/49)^e.
- CHANGE to the frozen data: marks_*.txt are too small for few officers (found by the test: 2 officers up to 9.9 percent, the comparison had used a table printed
  without decimals). In R6Const: 1/16 for n = 1, times 9/8 for n = 2, times 1.01 for n = 3 to 10. No influence on the total.
- The 1252 combinations of n, a, b, cap without an entry in table_* have constant 0; there n - 14 > cap, so no choice of pieces exists.

TEST (COMPUTED, not a proof): both inequalities by complete enumeration of the pieces for 17419 random class lists with up to 5 officers, random types, pawns, colors and
patterns, 5833 of them bad: 0 violations after the change; largest ratios 0.9987 (S1), 0.982 (S2). Larger n only by chkfin.cpp (S1) and mktab6.cpp (S2).

# Target A2: evaluation with lines of D's king (S1) and patterns (S2), state of 28 December
Namespace Chess.R7, branch r6. Axioms printed for the pair theorems S33_00 (S1), P33_03 and P00_33 (S2): propext, Classical.choice, Quot.sound only.

## Theory (PROVED)
| Module | Content |
|---|---|
| R7Lump | file with states: for every state a list of terms (kind of contents, factor, next state); inner states, combinations of states behind a file; `VF7_le_HC` (Lemma 3) |
| R7Dig, R7Mask | digits of 200 bits, packed form of the terms and their bounds |
| R7Step | one step: 28 rows for all functions, values up to 2^129, shift up to 70; `VecP.low`: a stored vector may use a smaller shift if its digits are small |
| R7Ops, R7Fast | variable operations; arguments and cells written out, eight states in one tree |
| R7Pair | `T7.step` (one tree), `T7.blk`, `mixBlk` (blocks of eight states, combinations), `VecS.fin` |
| R7Geo, R7Pat | the files: `fileS` (lines of D's king to DK), `fileP` (automaton of the patterns `DC.pats`) |
| R7Gen, R7PairGen, R7PatGen | programs; R7NumE, R7NumI (12 to 16 s each), R7Top**, R7Mop** (36 modules, 12 s each); no `mach`: start of a module 3 to 5 s |

200 bits instead of 192: with 192 the values must stay below 2^122, which loses 0.05 to 0.1 percent (COMPUTED).
Weights at D's king for S1 are fractions with small denominators, rounded up; loss 0.05 to 0.23 percent of S1 (COMPUTED against square_values.txt, six corner sums).

## Measurements (MEASURED, kernel; time of the process with the numbers of the generator)
| Case | Time | Peak | Value | Check |
|---|---|---|---|---|
| S1, kings (3,3) and (0,3) | 4.8 s | 2.85 GB | 6.404194e40 | integer program in C++: same digits |
| S1, kings (0,0) and (3,3) (heavy) | 9.6 s, kernel 5.6 s | 3.83 GB | 1.567701e41 | same digits |
| S1, king of M on (3,3), all 23 pairs (R7Sq33) | 168 s | 3.40 GB | six sums by type | all equal to C++ in 7 digits |
| S2, (3,3) and (0,3), 49 patterns | 10 s | 2.81 GB | 3.952903e39 | C++ pattern by pattern: 3.952903e39 |
| S2, (4,1) and (2,5), 70 patterns | 30 s, kernel 18 s | 2.94 GB | 8.065649e39 | C++ 8.06565e39 |
| S2, (0,0) and (3,3), 91 patterns (heaviest) | 49 s, kernel 27 s | 3.12 GB | 2.044837e40 | C++ 2.044837e40 |
Controls: value of S1 and of S2 lowered by 1: REFUSED by the kernel; correct values accepted.
Cost: 3 to 4 microseconds per operation. A test with longer numbers (states side by side in one number) shows time proportional to the length, so this gives no gain.

The sections "Bad shapes", "Projection" and "Not done" of this place are out of date and were replaced by the next one.

# Evaluation with the data r6final2 (interface R6IfaceE, commit b39ab0a), 28 December, evening

## Theory (PROVED, no table and no certificate used; axioms propext, Classical.choice, Quot.sound)
| Module | Content |
|---|---|
| R7LinkA, R7Link | certificate for a machine and constants `c` only (`Mach7`); any factors by `n` go through (`hF`), so one certificate serves good shapes, surplus and castling |
| R7Runs, R7CardN | `pairN1`: boards of a pair of kings, at most one checker, from four runs: good shapes, surplus for each color, old term `bad6` |
| R7PatN | `pairN3`: the same for two checkers; the surplus runs use the automaton of the patterns, because with one state they lose too much |
| R7CardC, R7Castle | castling with rooks on given squares (`TabR`: statement for the table side), en passant with the present value, `reachable_card7C` |
| R7Store | stored vectors rounded up and packed, compared with "at least" |
| R7Asm, R7Hyp, R7RunGen | assembly to `count7 : Hy -> injection into Fin N`; `Hy` contains only the tables of R6IfaceE, `Tab3` (castling) and the certificates of six machines |

Machines: E, I (r6final2; good shapes of S1), Es (80 functions; S2 and castling, types 0 to 2, COMPUTED loss 3.4 percent), Et, It (about 50 functions; surplus and old
term; It also S2 and castling, types 3 to 5).

## Excess over the exact constants (S1)
| Part | Size | Label |
|---|---|---|
| compression: good shapes, all 1806 pairs, 7.37382e44 against 7.3466e44 in floating point | 0.37 percent (E 0.17, I 0.59) | COMPUTED (evg.cpp, same integers as Lean) |
| rounding of stored vectors | below 0.01 percent | MEASURED on two pairs |
| surplus with the machines Et, It, exact classes, p/q = 4 | 0.245 percent (with p/q = 2: 0.915) | COMPUTED (evx.cpp, 48 pairs, sample proportional to the value, It not used: Is instead) |
| old term `3 bad6` | 0.004 percent | COMPUTED, same sample |
Square 33, all 26 pairs, in the kernel: Lean / C++ good shapes = 1.00745 (central squares are the worst; single pairs up to 4.5 percent).
An earlier output of prog.py, 1.0776, compared runs with the OLD constants (r6final) with C++ values for the new ones; it says nothing about the new data.
S2, kernel: surplus with one state was 40 percent of S2 for (3,3), (0,4); with the patterns (R7PatN) 0.5 percent.

## Dry run with r6final2 (28 December, all modules rc 0)
sq_33 (S1 and S2, all squares of D's king), castling pair 11; axioms of sq_33: propext, Classical.choice, Quot.sound.
S1, (3,3) and (0,4), good shapes: Lean 5.6216e40, C++ 5.62155e40. S2, (3,3) and (0,0): 1.402588e39, C++ pattern by pattern 1.401634e39 without the 0.068 percent for bad shapes.

## Less time for S2 (decided 28 December, 20:15)
| Change | Loss of the total (COMPUTED) | Gain |
|---|---|---|
| machine It instead of Is for S2 and castling, types 3 to 5; Is is not needed any more | 0.10 percent | one certificate, shorter runs |
| `R7PairB.N2B_pair`: the factor for bad shapes for all shapes, no surplus runs, for pairs with an estimated S2 below 6.5e39 (50 percent of the pairs) | 0.16 percent | about half of the time of such a pair |
The estimate (one state without the patterns, divided by 26) agrees with 30 pairs within about 30 percent and with the expected sum (5.42e43 against 5.6e43); it only chooses
the method. With one state for the surplus the loss would be 20 to 57 percent of a pair (three pairs), so this is not used.

## Time and disk (PROJECTED, 28 December, 23:00)
S1 24 s per pair with three Lean jobs on two cores (first module, 11 pairs); S2 about 25 s on average with the changes above (17 s for a small pair, measured on 8 pairs).
One process: S1 about 11 h, S2 about 12 h. Two processes, possible for the large modules when the table job has ended: about 14 h together. Disk about 5 + 12 GB, 41 GB free.

## The runs
`research/r6/start.sh` starts them or goes on after a restart (detached, at most two processes of at most 4 GB, order in `order.py`: certificates Et, It, E, I, Es, then
S1, S2, castling, assembly). Log `.lake/build/r7.log`, steps and values `.lake/build/r7.steps`. `research/r6/prog.py` prints partial sums, comparison with C++, disk.
A second module starts only if there is memory for it (rule at the beginning of `runall.py`); `touch .lake/build/r7.stop` ends the runs after the running modules.
A failed module is tried twice, then only the modules that need it are left out. The runs stop when less than 2 GB are free.

## Castling: corrected statement
`TabR`, `Tab3` (R7CardC, R7Pairs) use the weights 49/64 and 56/64 at D's king, meant for two marked men; the factors were made for 56/64 and 60/64, so the statement is false
(counterexample of the table side). R7CardR contains the correct one, `TabW`, `Tab3W`, with the factors `rkEW`, `rkIW`, the runs and the count; R7CasGen the programs. The old
definitions stay unused, because the certificates import their modules. The theorem of the table side (namespace Chess.R5.T.Typ.Cr) has the same type by definition (checked).

## Condition for a machine
Bits of the values at the end + 16 + bits of the last step (first line of mach_X.txt, third and second number) must be below 79 (`preB`). The first versions of Et (79) and It (89)
broke it; the kernel refused the blocks of It. They were replaced: Et with 34 bits at the end (loss about 13 percent), It with sizes 60,62,62,54,44,30 (loss 5.5 percent).
The dry run of square 33 was made with the first versions, so these modules are compiled again in the runs.

## Not done
* Certificates: DONE, all five PROVED on 28 December, 22:40 (`Chess.C7.{E,I,Es,Et,It}.mach`, axioms propext, Classical.choice, Quot.sound). `R7Cert.Hy.ofTab`: `Hy` follows from
  the six tables alone.
* Tables: `TableS1E`, `TableS1I`, `TableS2E`, `TableS2I` and `Tab3W` (castling, R7CardR) are hypotheses in `Hy`.
* En passant with the present value; own machine later.


## En passant with its own machine (worktree /home/claude/wt-r6e, branch r6e)

Statement: `Chess.R7.Ep.reachable_card7E` (E7Pair): `4 * total7 cs + (2 * castN v + (epR + 4 * totalE ce))` bounds the reachable positions, `epR` = 4.4885e41 (target and right, as before),
`ce` = bounds for the pairs of kings (`SqE`, 3612 pairs, D's king on all 64 squares). `special_card7E` is the same as a bound for all positions with a right or a target.
Idea: after a flip white made the double step, after a mirror image its file is even. On the odd files the letters of the pawn words mean the other colour (`acE`), so the ten types of a file
stay. Seven patterns (`codeE P`: forced pawns on files P, P + 1). Lines of D's king to distance 1: no double check pattern is left (`pats1`), so every position is in the table for at most one checker.

| Module | Content | State |
|---|---|---|
| E7Lump, E7Step, E7Fast | as R7Lump, R7Step, R7Ops, R7Fast; the special types also on the file of M's king | PROVED |
| E7Act, E7Shp | step of the pawn state with the letters, sum over the shapes | PROVED |
| E7Auto | value of an automaton >= sum over its runs, for the functions of the machine | PROVED |
| E7Cert, E7Run | relation, certificate `Mach7`, one run for the seven patterns (`auE`) | PROVED |
| E7Count, E7One, E7Pos | boards with a pattern, geometry, positions | PROVED |
| E7Fac | c7E <= rhoE c7I; `tabE`: TableS1E and TableS1I give one table with c7I for all types, factors fE, fEB. No new table statement | PROVED |
| E7Pair | `E1_pair` (four runs), `E1B_pair` (two runs), final count | PROVED |
| E7TabGen, E7CGen, E7Gen, E7Asm | programs: rows for black pawns (E7Tab0 to 7), certificate, runs, assembly | programs |

Machine files research/r6/mach_P.txt (values, sizes 59 to 114), mach_Pt.txt (surplus, old term). C++: tracks/r6/lean/ep.
Start: `research/r6/startep.sh E7CPAll E7CPtAll E7All` (driver runep.py, log .lake/build/e7.log, stop: touch .lake/build/e7.stop). Then E7Final needs R7Count.
First pair, kernel: `e1_20_75` 9.4775e38 (C++ without rounding 9.4766e38).

## Stage B: S2 with its own table and the lines on the file and the rank of D's king to distance 4 (branch r6e, modules R8*)

Statement for one pair: `Chess.R7.V.V3_pair` (four runs), `V2_pair` (larger factor for all shapes, two runs): `CardLE (PosP 4 F R df dr) v` from `Tab2 lo hi gX gXB d2E / d2I`, that is
from `Chess.R8.TableS2M 0 3`, `TableS2M 3 6` of the table agent (`tab8E`, `tab8I` in R8TabC).

| Module | Content | State |
|---|---|---|
| R8Lin, R8File | class `dclV`, one state bit (rank of the king open so far), cells and files with forced contents, sum over the shapes (`shapesC`) | PROVED |
| R8Auto | product of the pattern automaton with the bit (`fileQV`), value >= sum over the runs (`VF7_runsV`), several first states (`AuJ`) | PROVED |
| R8Prune | only the states that are reached; check `prA` once for each square of D's king | PROVED |
| R8Count, R8Wt, R8Pair | count with the classes `dclV`, weights, pair inequalities | PROVED |
| R8Mix, R8Run | combinations from any eight blocks (more than 64 states), final sum over the first states | PROVED |
| R8TabC | surplus and old term with the machines Et, It of the old constants (`sY`, `sU`), so only two new certificates | PROVED |
| R8Aut, R8Gen, R8CGen, R8Asm | programs | programs |

Machines F2 = mach_E2, J2 = mach_I2 (another name, because names with E select the old constants). MEASURED under load: pair 77/33 (largest automaton, 249 instead of 157 inner states or more)
110 s, 1.5 GB of its own; pair 44/02 15 s. `s8_77_33` 1.1679e40.
Driver: `research/r6/super8.sh` (detached, log .lake/build/super8.log) keeps runep.py going, ends the queue of wt-r6 when S1 and castling are done (the old S2 modules are not needed), compiles R7Cas,
then gives both processes to runep.py. Targets: certificates P, Pt, F2, J2, then R8All, E7All. After that R8Final (`count8 : Hy8 -> HyE -> ...`).

## Stage C: checking pawns apart (branch r6e, modules R9*, HomePawn; 29 December)
Theory PROVED (axioms of `reachable_cardW` printed: propext, Classical.choice, Quot.sound).
* `HomePawn.reachable_home`: in a reachable position no pawn on its home rank attacks the king of the side to move (all kinds of moves, castling and en passant).
* `R9Total.split_one`: a board with at most one checker is in the main run (`AK`: on a marked square next to D's king stands no pawn of M, or the file has three or more
  pawns, or the file has a mark of M's king) or in a pawn run (`AP q (dr - 1)`: pawn of M on `(q, dr - 1)`, at most two pawns in the file, dr >= 3).
* Main run: `R9Path`, `R9Cell`, `R9Main.A1_pair`; colors changed on the files next to D's king (`fD`), so the evaluation keeps ten types. Surplus and old term are those of `R7S*`.
* Certificate for 13 types: `R9Cert`, `R9Run.Mach7.run`; machine = two tables with ten lists (`X`, `Xf`), `Eq7` says that they agree for the types 0 to 6.
* Pawn run: `R9Paw.runP`, `R9PawC.P1_pair`; machines Es, It with their old certificates, a second table `Xz` without the types 3 to 6 for the file of the pawn. The marks of
  M's king are kept only on a file at distance 2 from the pawn (that is what the certificates cover; the price is 0.007e44, PROJECTED by the design agent).
* Hypothesis for the table side: `R9PIface.TableP lo hi` (factor hB for all shapes; h is not used).
* Assembly: `R9Asm.finalW`, `HyC` in `R9Hyp`, result `Chess.R7.countC : HyC -> HyE -> ...` (module R9Final).
Programs: `R9TabGen`, `R9CGen` (certificate), `R9Gen` (main and pawn runs), generators research/r6/mk9c.py, mk9.py; m13.py splits a machine file with 13 lists.
Tests: main run 43/35 with a machine that gives no gain: exactly the value of `s1_43_35` (23 s, 2.8 GB); pawn runs 43/35: 1.18e39 and 1.43e39 (6 s each, 0.9 GB).
Supervisor: research/r6/super9.sh (pid in .lake/build/super9.pid of wt-r6e, log super9.log) with the targets in research/r6/targets.txt. The old S2 (R7P*) is out of the queue.
