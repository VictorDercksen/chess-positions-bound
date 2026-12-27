# Modular check of `Chess.reachable_card_joint` with nanoda

State 27 Dec 11:52: `final`, all of `lib00` to `lib35` and the squares 00, 01, 02, 03, 33, 70 accepted, none refused; the only open assumptions of
`final` were the squares not yet run. The driver continues with the other 58 squares: 2.5 minutes each at the present load, 4 at the load of the
morning, together 2.5 to 4 hours. For the present state see the end of `logs/driver.log`; the exact list of runs with times is `RUNS.md` (renew: `python3 table.py`).
The theorem counts as checked by nanoda only when `closing.txt` says `CLOSED: Chess.reachable_card_joint` (written by the driver at the end).

Times: outside of the squares 1.36 h CPU, mostly lib35 (R5Special: 27 minutes CPU, 1.6 GB), lib33 (8), lib14 to lib17 (tables, 4 to 6 each).
Squares: 78 to 107 s CPU for nanoda and 1.4 to 2.0 GB, 13 to 20 s CPU for export and scan, 260 to 345 MB of export.

## Method
One run = one export of selected theorems in full; every other theorem that is reached is written as an axiom with its type.
Definitions, inductive types, quotients and opaques are always in full. Plan (`plan.txt`), 101 runs:
- `final`: module R5Final (6 theorems), assumes the library theorems it uses and `sq00` to `sq77`.
- `lib00` to `lib35`: the 8951 other theorems outside of the squares, in groups of whole modules (`groups/*.txt`); lib00 = Lean's own library.
- `sqFR`, 64 runs: all theorems of module R5SqFR that `sqFR` needs.
Each run: `modexport` writes the export, `ledger.py scan` hashes every declaration in it, `nanoda_bin` 0.4.31 (binary of the toolchain, not
rebuilt) checks the same file with exactly the axioms of the file permitted; the SHA-256 of the file before and after must agree.

## Files
- `ModExport.lean`: the toolchain's `LeanExport/Basic.lean` (format 3.1.0) with the axiom rule. Two changes for speed: the decimal text of
  large numbers is made by divide and conquer (`Nat.repr` divides by 10 once per digit; it had needed 10 minutes for the first 75 MB, now
  386 MB in 32 s CPU), and expressions are looked up by address and by the numbers of their parts. `./modexport --test-numbers` tests the text.
- `ledger.py`: the bookkeeping. It reads only the export files and nanoda's results and trusts neither Lean nor the exporter. `close` requires:
  every run accepted by nanoda with the same number of declarations and the same file; every definition/inductive type/quotient/opaque with one
  hash in all runs; every statement (theorem or axiom) with one hash in all runs; every axiom standard or accepted as a theorem in a run
  closed before (this excludes circles); the target accepted as a theorem. Hash: SHA-256 over the whole term, all numbers in full; not included
  are names and binder kinds of bound variables and the `nondep` mark of `let`, which do not enter type checking.
- `run.py`, `meas.py`, `driver.sh`, `groups.py`, `table.py`, `controls.sh`.

## Controls
Exporter against `leanexport` (all in full, `ledger.py same`): `Chess.Reachable` 2147 declarations; three core lemmas 259 declarations;
`Chess.reachable_card_special` 6836 declarations, 1223764 expressions: same declarations, same hashes, same number of expressions. The files are
not byte-identical: names of bound variables can be written once more often. The export of `final`, made twice, is byte-identical.
nanoda: `pr70_00_v` unchanged: accepted. Value 28457809 changed to 28457808 in the export: refused (`assertion failed: self.def_eq(u, v)`).
Bookkeeping (`controls.txt`): 0 correct set for `sq70` closes down to propext, Classical.choice, Quot.sound; 1 `pr70_00` with the assumption
changed to value - 1 (nanoda ACCEPTS this run, since the bound also follows from the smaller value): refused; 2 run refused by nanoda: refused; 3 one library run missing: not
closed; 4 two runs that assume each other: not closed; 5 another definition of `cs70`: refused; 6 another file than scanned: refused.
Statement as nanoda prints it from the export of the final run: `statement.txt`.

## What the result means
If `closing.txt` says CLOSED: every theorem behind `reachable_card_joint` was accepted by nanoda, in environments that agree in all definitions and
statements, without a circle; so the proof is accepted by a type checker that does not share code with Lean's kernel, with only the three standard
axioms. In a run a theorem is weaker as an axiom than in full (nanoda can unfold theorems, not axioms), so the division accepts nothing additional.
## What it does not mean
- No single nanoda run has seen the whole proof; the joining rests on `ledger.py` (about 200 lines of Python) and SHA-256.
- nanoda computes with natural numbers by the Rust library num-bigint (nat_extension); numbers and `String` are part of what is trusted.
- nanoda 0.4.31 is the toolchain's binary. By the history of its repository, 0.4.32 and 0.4.33 add checks: universe parameters declared against used,
  quotient declarations, the types of exported recursor rules, a shadowing pattern in nested inductive types. This binary lacks them. They matter
  for exports built to deceive; nothing here suggests such a case, but a repetition with 0.4.33 has not been done.
- That `Position`, `legal`, `Reachable` describe chess is not a matter of type checking.
- The .olean files of /home/claude/wt-r3 were exported, not the sources.

## Restart
`cd /home/claude/r3/tracks/nanoda && setsid nohup ./driver.sh >> logs/driver.log 2>&1 &` skips finished runs. A run killed from outside
is tried again up to 6 times; a refused run leaves `runs/NAME.json.failed` and is not repeated (delete that file to repeat).
