# R5 part T: table of constants and bad shapes (working notes)

Worktree /home/claude/wt-r5t, branch r5t. Work files: /home/claude/r3/tracks/tableT:
env.sh, M.sh Module (compile one module, memory limit 2.5 GB, lock so that only one Lean runs), C.sh "message" Modules (compile and commit),
gen_chk.py (writes R5TablePD*.lean, R5TableC*.lean), run_chk.sh (compiles these one after the other, log run_chk.log, restartable).

## Findings
- `TableOK hh Sc` as written in R5Geo is FALSE: it allows f > min(a,b), there `cT` has no entry and `hh = 0`, but NN = 1 for n = 0.
  Plan: `TableOK2` (adds f <= a, f <= b and the colour facts of the geometry) and `pair_card2` in a new file. R5Geo and R5Const unchanged,
  constants unchanged.
- The constants were computed with colours of the flagged squares fixed by the geometry (knight squares of one colour, and so on).
  For arbitrary colours 532 of 3103 constants would have to rise (up to 5 percent, total + 0.01 percent). So the colour facts are used.

## Files
| File | Content | State |
|---|---|---|
| R5TableSplit | NN as sum over the splits, order, summation by parts | PROVED |
| R5TableClass | bounds by classes (`Tb`, `TT`), exchange step, binomial sum (`TT_canon`, `NN_le_canon`) | PROVED |
| R5TableSum | sum sorted for the evaluation, packing, comparison of digits | PROVED |
| R5TableData | data cmP, wdP (letters of one side) | data |
| R5TableKer | check `chkV` for one class vector, soundness `chkV_ok`, `PDok_of`, `XOk_of` | PROVED |
| R5TableGen | writes the tables PDt, XLm (program, not trusted) | |
| R5TableSide, R5TableSideK | letters of one side: generating function, `tb_ok` (finite checks give `Tb (liftK cf) (liftK wf)`) | PROVED |
| R5TableChkS | kernel checks for one side, `tb` | PROVED, 3.5 min |
| R5TablePD0..7, R5TablePD | kernel checks of PDt | PROVED, about 10 min |
| R5TableC0..30 | kernel checks `row0..row30` (539 theorems) | PROVED, about 33 min |
| R5TableCol | colours and f <= a, b from the geometry, `TableOK2`, `pair_card2` | PROVED |
| R5Table | `table_ok : TableOK2 hh Sc`, `pair_card_hh`, `not_TableOK` | PROVED |
| R5TableBad, R5TableBadS, R5TableBadK | bad shapes: encoding, sum as digits of one number, evaluation (2.3 min) | PROVED |
| R5TableEnd | `bad_card`, `bad_cardB` (= BadB of R5Total), `pair_cards` (= PairCard of R5Total) | PROVED |

## Bad shapes
BadHalf = normal form, D's king on files a to d, good = false. Bound 371153683502273185451198050343055734512358; all boards: 4 times this, 1.485e42
(limit 5e42). Losses against 8.68e41: the letters are bounded by the table constant without classes instead of the exact number, and
D's king does not cut the lines of M's king.

## Checks made
- Axioms of table_ok, pair_cards, bad_cardB: propext, Classical.choice, Quot.sound. No sorry.
- Control: for n = 24, a = b = 1, f = 0 the row check accepts the constant and REFUSES the constant minus 1.
- Time measured: 42 min for PD and C modules, 3.6 min R5TableChkS, 1.5 to 2.3 min R5TableBadK (two busy cores). Peak 2.3 GB per module.
- The oleans were made with `lean -o`, without lake trace files. `lake build` will compile the R5Table modules again (about 50 min).

## Next step
DONE for part T. Use in the final theorem: import ChessBound.R5TableEnd, PairCard := pair_cards, `CardLE BadB Nb` := bad_cardB with
Nb = 371153683502273185451198050343055734512358. R5Geo, R5Const and existing statements were not changed.
