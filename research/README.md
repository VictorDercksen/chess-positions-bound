# Research notes (work in progress)

Start with the [two research goals](ROADMAP.md), the [exact count plan](EXACT_PLAN.md)
and the [programme for solving the initial position](solve/PROGRAMME.md).
The reports below record experiments at particular revisions.

## Earlier counting notes

Notes and programs for lowering the bound below the one proved in `ChessBound/MainSafe.lean`. They are working
material, written by Claude (Anthropic) at the request of Victor Dercksen, and have not been peer reviewed.

**What is proved.** Only statements in `ChessBound/` are checked by Lean. These include, in addition to the main
theorem: `reachable_kinv`, `reachable_near`, `reachable_two` and `reachable_double`. They are conditions that every reachable
position satisfies. The lower bounds in these notes (for example 8.87e44) are computed by programs and are NOT proved.
The files in `proto/` are timing prototypes without correctness proofs.

| Path | Content |
|---|---|
| `LEDGER.md` | verified facts, computed values, dead ends |
| `kernel/` | condition K: minimum number of captures forced by the pawn columns |
| `lastmove/` | possible checks on the king of the side to move |
| `joint/` | both conditions counted together |
| `table/` | constants for the joint count, valid for all shapes; exact integer bound 9.6722e44 (computed, not proved in Lean) |
| `lower/` | lower bounds from explicit constructions (paper proofs with computer checks): V0, 1.53e36, independently confirmed; V1, 1.057e40, confirmed with corrections |
| `nanoda/` | check of the main theorem with a second type checker, in 101 parts. `ModExport.lean` is a modified copy of lean4export (Copyright 2025 Lean FRO, Apache License 2.0) |
| `check_v1/` | independent check of V1 |
| `v4/`, `check_v4/` | a more general method for the lower bound, and the independent check of its main lemma. Paused: the class it reaches is not much larger than the one of `v3/`; the reasons are measured in `v4/REPORT.md` |
| `v3/`, `check_v3/` | lower bound for positions with exactly one pawn, and its independent check. `wt.txt` is the same table as in `v2/` |
| `lowlean/` | the lower bound that is proved in Lean |
| `low2/` | programs for the lower bound of `ChessBound/RegOne.lean` (region method) |
| `r6/`, `r6t/` | design and generators of the next upper bound, in progress |
| `solve/`, `solve_won/` | values of positions: see `solve/REPORT.md` and `solve_won/REPORT.md` |
| `v2/` | a larger lower bound without pawns, 7.45e40, with a simpler definition; confirmed with corrections, see `check_v2/`. The files `vecB_i.txt` (inputs of the count, large) are not included; `enumX.cpp` writes them |
| `cegar/` | a rule for reachability that is always sound, tested on small boards: exact on most of them, not on all |
| `check_lower/` | independent check of V0: confirmed, with corrections to the written proof |
| `special/` | castling and en passant positions (used in the proved bound 1.4003e45) |
| `exact/` | tests of a route to an exact count on small boards |
| `LEAN_R3.md`, `LEAN_R4.md` | reports on the Lean proofs and on kernel times |

## Ideas and data taken from others

- **Proof kernels.** The idea of deciding reachability from pawn columns, material and captures alone is due to Peter
  Osterlund: [Texel, doc/proofgame.md](https://github.com/peterosterlund2/texel/blob/master/doc/proofgame.md). Condition K is a
  weaker condition of this kind that can be counted.
- **Last moves.** Rejecting positions without a possible last move is standard in retrograde analysis and is one of the tests in
  Texel. Limits on double and triple checks are used as legality tests by John Tromp in
  [ChessPositionRanking](https://github.com/tromp/ChessPositionRanking).
- **Samples.** The scores use Tromp's random samples in the same repository, with the legality analysis by Osterlund. The samples
  are not included here. `build.py` and `score.py` contain paths of the machine they were written on.
- **Estimate of the true number**, 4.82e44: Tromp and Osterlund;
  [Texel, doc/numlegal.md](https://github.com/peterosterlund2/texel/blob/master/doc/numlegal.md).
- **Border states** (transfer matrices): used for the exact count of Go positions by Tromp and Farneback,
  [Combinatorics of Go](https://tromp.github.io/go/gostate.pdf).
- Further references are listed in `exact/REPORT.md`, section 7, and in the main README.

No code from Texel or ChessPositionRanking is included.
