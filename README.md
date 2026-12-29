# chess-positions-bound

A Lean 4 proof that at most

    989628016790905109130406427680813272172134616   (about 9.90 * 10^44)

chess positions are reachable from the initial position by legal moves, and that at least

    21894940609163855688761132182836480   (about 2.19 * 10^34)

are reachable. The lower bound is far from the likely truth; larger ones are proved on paper only, see [Status](#status).

For comparison, John Tromp's [ChessPositionRanking](https://github.com/tromp/ChessPositionRanking)
gives the upper bound 8726713169886222032347729969256422370854716254 (about 8.73 * 10^45),
and estimates the true number at (4.82 +- 0.03) * 10^44. Most of the ideas used here are not new:
see [Prior work and credits](#prior-work-and-credits).

## The theorem

`Chess.reachable_card_joint` in `ChessBound/R5Final.lean`: there is an injective function from
reachable positions into `Fin 989628016790905109130406427680813272172134616`.

`Chess.reachable_card_lower_region` in `ChessBound/RegOne.lean` is the lower bound: there is an injective function from
`Fin 21894940609163855688761132182836480` into the reachable positions, for the same definition of reachable. The earlier
`Chess.reachable_card_lower` in `ChessBound/LowMain.lean` gives 1692096019191359544948018317024 (about 1.69 * 10^30).

Earlier upper bounds are kept: `Chess.reachable_card_special` in `ChessBound/R5Special.lean` gives
1400306986842889221938821583220425915361075558 (about 1.40 * 10^45), `Chess.reachable_card_safe` in `ChessBound/MainSafe.lean` gives
1460868971982229059776892288107090760808024762 (about 1.46 * 10^45), and the simplest one,
`Chess.reachable_card` in `ChessBound/Main.lean`, gives
5276337222093968215195061095136956576829200724 (about 5.28 * 10^45). It does not use the rule that
the side not to move cannot be in check.

A position is a placement, the side to move, castling rights and an en passant target. The target
is recorded only if an enemy pawn stands beside the pawn that has just advanced two squares, even
if the capture would be illegal because of a pin. Game-ending rules (repetition, move counters,
dead positions) are ignored, which can only make the set of reachable positions larger.

## Structure

| File | Content |
|---|---|
| `ChessBound/Rules.lean` | Rules of chess and reachability. This is the part to read and trust. |
| `Perft.lean` | Checks the executable rules against published perft counts |
| `ChessBound/Inv.lean` | A necessary condition `Inv` for reachability |
| `ChessBound/Invariant*.lean` | Proof that every reachable position satisfies `Inv` |
| `ChessBound/Count*.lean` | Proof that few positions satisfy `Inv` (see `docs/counting.md`) |
| `ChessBound/Main.lean` | The simpler bound, without king safety |
| `ChessBound/MainSafe.lean` | The bound with king safety for positions without castling rights and en passant target |
| `ChessBound/R5Special*.lean` | Castling and en passant positions |
| `ChessBound/K*.lean`, `ChessBound/Check*.lean` | Further conditions that every reachable position satisfies: captures needed by the pawns, possible checks |
| `ChessBound/R5Table*.lean` | The bound for the kinds and colours of the officers, given the squares |
| `ChessBound/R5Sq*.lean` | The sum over the board, one file for each square of a king |
| `ChessBound/R5Final.lean` | The final theorem for the upper bound |
| `ChessBound/Low*.lean` | The earlier lower bound: a family of positions, each with an explicit way to reach it |
| `ChessBound/Reg*.lean` | The lower bound by the region method. The files `RegF*` are not used by the theorem |
| `ChessBound/R6*.lean` | The next upper bound, in progress. `lake build` does not reach these files |
| `ChessSolve/` | Who wins: certificates for forced mates and draws, see [Values of positions](#values-of-positions) |
| `research/` | Working notes and programs for the next steps, not peer reviewed; see `research/README.md` |
| `proto/` | Timing prototypes without correctness proofs |
| `paper/` | Draft paper (LaTeX, PDF), scripts that check its numbers, and how it is updated: `paper/README.md`. `paper/values/` holds the draft about who wins |
| `AGENTS.md`, `work/` | How agents contribute, and the open work items |

## Status

Work in progress. Milestones are pushed as they are reached.

| Step | Result | Status |
|---|---|---|
| R1 | 5.28 * 10^45 | proved in Lean |
| R2 | 1.46 * 10^45 | proved in Lean |
| R3, R4 | stronger conditions that every reachable position satisfies | proved in Lean |
| R5, part S | 1.40 * 10^45, with a better count of castling and en passant positions | proved in Lean |
| R5 | 9.90 * 10^44, from the conditions of R2, R3 and R4 together | proved in Lean |
| Lower bound L1 | at least 1.69 * 10^30 positions are reachable | proved in Lean |
| Lower bound L2 | at least 2.19 * 10^34 positions are reachable | proved in Lean |
| Reachable and won | at least 1.43 * 10^31 reachable positions have a proved winner | proved in Lean |
| Lower bound on paper | at least 1.54 * 10^41 positions are reachable: 7.45 * 10^40 without pawns and 7.99 * 10^40 with exactly one pawn (partial count) | proofs on paper with computer checks, confirmed with corrections by independent checks, **not in Lean**; see `research/v2`, `check_v2`, `v3`, `check_v3` |
| Earlier lower bounds on paper | 1.53 * 10^36 (V0, used by the later proofs) and 1.057 * 10^40 | the same; see `research/lower`, `check_lower`, `check_v1` |
| E | an exact count by proving bounds from both sides | started, plan in `research/EXACT_PLAN.md` |

## Values of positions

`ChessSolve/` is a separate part about who wins, not about counting. It has certificates for forced mates and draws,
checked in Lean. One certificate can cover a whole box of boards. See `research/solve/REPORT.md` for what is proved and
what is only estimated.

`Chess.reachable_won_card` in `ChessSolve/Won.lean`: at least 14326108128307251291488009682236 (about 1.43 * 10^31) positions are
reachable and have a side that can force mate. In all of them Black mates in one move. See `research/solve_won/REPORT.md`.

## Check it

    lake build            # everything the theorems above need: 80 minutes with 4 cores and LEAN_NUM_THREADS=3, 16 GB of memory, 9 GB of disk; needs elan, no other dependencies
    lake build ChessBound.R5Special  # only the bound 1.40 * 10^45, about 35 minutes
    lake build ChessSolve  # certificates for the values of positions
    lake build ChessBound.LowMain  # only the earlier lower bound, about 16 minutes, 2.2 GB of memory
    lake build ChessBound.RegOne   # only the lower bound
    lake exe perft        # rule tests

The proof uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`. It has not been peer reviewed.

The type checker [nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.31, which does not share code with Lean's kernel, also accepts
`reachable_card_lower` and `reachable_card_joint`. The proof of the second one is too large for one run, so it was checked in 101 parts, and a separate program checked that
the parts fit together: see `research/nanoda`. The exporter used there is a modified copy of
[lean4export](https://github.com/leanprover/lean4export) (Apache License 2.0).

## Licence

Copyright 2026 Victor Dercksen. The code in this repository is licensed under the
[Apache License 2.0](LICENSE). The paper in `paper/` (text, LaTeX source and PDF) is
licensed under [CC BY 4.0](paper/LICENSE); the Python scripts there are code.

## Prior work and credits

### Ideas taken from others

| Idea used here | Source |
|---|---|
| Counting positions by material and placement, with pawns and promoted men limited to 8 per side | Chinchalkar [1], Entriken [2], Tromp [3] |
| Each capture frees only a limited number of pawns to promote (the `budget` clause of `Inv`) | Chinchalkar's 1996 program (copy in [2]), Entriken [2], Tromp [3] |
| Requiring a minimum number of files that still hold opposed pawns, depending on captures and promotions, and counting pawn structures by such files | Chinchalkar's 1996 program (copy in [2]), refined by Tromp [3]. The `facing` and `budget` definitions restate this condition |
| Counting castling rights and en passant targets | Chinchalkar's program [2]. The split into cases with fixed men is Tromp's [3] |
| Recording an en passant target only if an enemy pawn stands ready to capture | Tromp [3] |
| The distinction between a diagram and a position | Labelle [4] |
| A second bishop on the same square colour must be a promoted pawn | Used as a legality test by Tromp [3] and ChessCounter [5]. Steinerberger [6] and Gourion [7] use bishop colours for positions without promotion |
| The side not to move cannot be in check | A rule of chess, used as a legality test in [3] and [5]. Excluding such positions from the count was suggested to Tromp in a 2021 forum thread [8] |
| Packing a polynomial into one large integer to multiply it quickly | Kronecker substitution, a standard technique; see for example Harvey [9] |
| The perft test positions and counts | Chess Programming Wiki [10]; "Kiwipete" is by Peter McKenzie |

### Related formal proofs

- Aaron Liftig [11] proved in Lean, earlier on the same day as the first version of this result,
  that exactly 23937533792747905898433845980097921846050276105440 (about 2.39 * 10^49) arrangements
  satisfy his material rules. This is the number Entriken found in 2006. That legal positions satisfy
  those rules is argued in his text and not in Lean.
- The rules of chess have been formalized in Lean before, for example in
  [chess-lean](https://github.com/Arthur742Ramos/chess-lean),
  [chesslib](https://github.com/s-geffroy/chesslib),
  [solve-chess](https://github.com/ElodinLaarz/solve-chess) and
  [chess-knight-raids](https://github.com/ValentinStrach/chess-knight-raids).
  The rules in this repository were written separately. No code was taken from these projects.

### What this repository adds

As far as we know, these parts are new: the bound itself, and a machine-checked proof that goes all
the way from the rules of chess to a bound on reachable positions. A literature search on
26 December 2026 found no lower upper bound, but it was not exhaustive. In particular, the text of [1]
was not available, and its ideas are credited from the program in [2]. Corrections are welcome.

### References

1. S. Chinchalkar, An upper bound for the number of reachable positions, ICCA Journal 19(3), 1996,
   181-183. Bound: about 1.78 * 10^46.
2. W. Entriken, [chess-upper-bound-armies](https://github.com/fulldecent/chess-upper-bound-armies),
   which includes a copy of Chinchalkar's 1996 program (`1996 Chinchalkar/npos ORIG.c`).
3. J. Tromp, [ChessPositionRanking](https://github.com/tromp/ChessPositionRanking), 2021, with
   P. Österlund for the legality analysis. Also
   [John's Chess Playground](https://tromp.github.io/chess/chess.html), which lists an older bound of
   about 7.73 * 10^45 that Tromp describes as not yet verifiable.
4. F. Labelle, [Statistics on chess positions](https://wismuth.com/chess/statistics-positions.html).
5. L. Mazur, [ChessCounter](https://github.com/lechmazur/ChessCounter), 2021. A Monte Carlo estimate.
6. S. Steinerberger, On the number of positions in chess without promotion, International Journal of
   Game Theory 44, 2015, 761-767. [doi:10.1007/s00182-014-0453-7](https://doi.org/10.1007/s00182-014-0453-7)
7. D. Gourion, An upper bound for the number of chess diagrams without promotion, ICGA Journal.
   [arXiv:2112.09386](https://arxiv.org/abs/2112.09386)
8. [On the number of chess positions](https://www.chess.com/forum/view/general/on-the-number-of-chess-positions),
   chess.com forum, July 2021, comments by user tygxc and replies by J. Tromp.
9. D. Harvey, Faster polynomial multiplication via multipoint Kronecker substitution.
   [arXiv:0712.4046](https://arxiv.org/abs/0712.4046)
10. [Perft Results](https://www.chessprogramming.org/Perft_Results), Chess Programming Wiki.
11. A. Liftig, [ChessUpperBound](https://github.com/AaronLiftig/ChessUpperBound) and
    [math-research](https://github.com/AaronLiftig/math-research), 2026.
