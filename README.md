# chess-positions-bound

A Lean 4 proof that at most

    5276337222093968215195061095136956576829200724   (about 5.28 * 10^45)

chess positions are reachable from the initial position by legal moves.

For comparison, John Tromp's [ChessPositionRanking](https://github.com/tromp/ChessPositionRanking)
gives the upper bound 8726713169886222032347729969256422370854716254 (about 8.73 * 10^45),
and estimates the true number at (4.82 +- 0.03) * 10^44. This work builds on his counting of
pawn structures and material.

## The theorem

`Chess.reachable_card` in `ChessBound/Main.lean`: there is an injective function from reachable
positions into `Fin 5276337222093968215195061095136956576829200724`.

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
| `ChessBound/Main.lean` | The final theorem |

## Check it

    lake build            # a few minutes; needs elan, no other dependencies
    lake exe perft        # rule tests

The proof uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`. It has not been peer reviewed.
