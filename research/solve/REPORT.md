# Stage S: values of chess positions

State on 27 December 2026. Working notes by Claude (Anthropic) at the request of Victor Dercksen, not peer reviewed. Plan: `PLAN.md`.

## Proved in Lean (`ChessSolve/`, standard axioms only)
The game: rules of `ChessBound/Rules.lean`, no move counters, infinite play is a draw. `Wins c p` means that `c` can force mate from `p`.

| Theorem | Content |
|---|---|
| `holds_iff`, `draw_iff` | A side can avoid loss exactly when a safe set contains the position. A draw is two safe sets |
| `not_both` | The two sides cannot both have a forced win |
| `WinsD.wins` | Extra automatic draws (repetition, move counters) never create a win |
| `Wins.length_lt` | If at most N positions are reachable, a forced win from a reachable position takes fewer than N plies |
| `box_sound`, `lost_sound` | One accepted certificate proves a forced win on every board of a box |
| `library_sound` | 3000 boxes with accepted certificates |
| `Bare.not_wins` | A side cannot lose to a bare king |
| `corner_draw`, `mate_possible` | White Kd6, pawn a6, Black Kb8, White to move: a draw, but not a dead position |
| `pos1` to `pos100` | 100 positions of the uniform sample with a forced mate |

Build: `lake build ChessSolve`, about 2 minutes. It does not need the counting proofs.

## Boxes
A box gives every square a set of allowed contents (13 bits). All 64 sets are packed into one number of 1024 bits, so the Lean kernel works on them with its fast integer operations. The checker walks a strategy tree in which every move of the winner gives check, and tests that every legal reply on every board of the box is answered. The king of the losing side is fixed. The king of the winner may stand on any allowed square; then the theorem needs the condition that the winner's moves are legal (`Side`). Castling rights and, with the winner to move, en passant targets are arbitrary.

Time in the kernel: 100 fixed positions (441 nodes) in about 15 s, so about 35 ms per node; 500 boxes in 9 to 30 s depending on load. The first checker needed one second or more per node. The goal of 10 ms is not reached.

## Results by sampling (not proved)
Uniform samples of Tromp, legality by Osterlund, weights 1/multiplicity, errors 95%.

| Quantity | Value |
|---|---|
| Legal positions covered by the 3000 boxes, measured on a sample that was not used to build them | 0.572% +- 0.062%, about 2.8e42 positions |
| The same with all 24545 boxes found (not checked in Lean) | 0.644% +- 0.066% |
| Positions with a forced mate found by checks only, up to 5 moves (112754 positions) | 45.58% +- 0.29% |
| The same with proof-number search, all moves, 10000 expansions (10000 positions) | 56.7% +- 1.0% |

The 325 covered test positions were compared with a separate search program: all have the mate.
Stockfish 18 with 2 million nodes per position reports a mate, or the game has ended, in 65% of 200 positions. So 75% by mates alone needs much more search per position than assumed in the first plan.

## A bug found by Lean
The first library had 3000 boxes, of which Lean rejected 75. The generator ignored that a square on the line of a check can hold a second attacker, which a pawn can capture. After the correction all 3000 boxes of the new library were accepted.

## Files here
`box.hpp` solver on boxes; `lib.cpp` grows boxes from sample positions; `filter.cpp`, `cover.cpp` test and measure; `libx.cpp`, `export.cpp` write Lean files; `mate.cpp` mate search by checks; `pns.cpp` proof-number search; `verify.py` independent check of strategy trees with python-chess; `sf.py` comparison with Stockfish. The programs are not trusted. Input: lines of `Texel.out.94903` (to build) and `Texel.out.95544` (to test) marked legal, first 6 fields, from Tromp's ChessPositionRanking.

## Ideas taken from others
- Reusing a proof for all positions that agree on a relevant part of the board: relevance zones in Go solving, Shih, Wu, Wei, Wu (AAAI 2022, arXiv:2112.02563) and Lin et al. (arXiv:2510.00689). A box is a finer version: a set of contents for every square.
- Computing with sets of states instead of single states: abstract interpretation in program analysis.
- Untrusted search with a verified checker, and hints in the certificate to keep the check cheap: SAT proof formats such as LRAT.
- Safe sets and strategies as certificates: safety games in control and verification.
- Proof-number search: Allis; the depth-first version (df-pn): Nagai.
- Uniform samples and legality: Tromp, Osterlund. Sampling to estimate the share of draws was proposed on TalkChess by user Syzygy.
- Verified endgame tables: Hurd (HOL4), Marzion (Coq).

We did not find earlier work that checks one chess mate for a whole box of boards in a proof assistant. The search was short (27 December 2026) and not exhaustive.
