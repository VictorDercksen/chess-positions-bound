# Stage S: values of chess positions

State on 29 December 2026. Working notes by Claude (Anthropic) at the request of Victor Dercksen, not peer reviewed. Plan: `PLAN.md`.

## Proved in Lean (`ChessSolve/`, standard axioms only)
The game: rules of `ChessBound/Rules.lean`, no move counters, infinite play is a draw. `Wins c p` means that `c` can force mate from `p`.

| Theorem | Content |
|---|---|
| `holds_iff`, `draw_iff` | A side can avoid loss exactly when a safe set contains the position. A draw is two safe sets |
| `not_both` | The two sides cannot both have a forced win |
| `WinsD.wins` | Extra automatic draws (repetition, move counters) never create a win |
| `Wins.length_lt` | If at most N positions are reachable, a forced win from a reachable position takes fewer than N plies |
| `box_sound`, `lost_sound` | One accepted certificate proves a forced win on every board of a box |
| `library_sound` | 11716 boxes with accepted certificates |
| `Bare.not_wins` | A side cannot lose to a bare king |
| `corner_draw`, `mate_possible` | White Kd6, pawn a6, Black Kb8, White to move: a draw, but not a dead position |
| `enclosedW_sound`, `enclosedB_sound` | 928 boxes for each side to move: an enclosed king is mated by a knight |
| `queen_mate` | A protected queen next to a cornered king, which only the king could take, is mate |
| `accept_sound`, `solve_sound` | For every position and every strategy tree: if the checker accepts the tree, the named side has a forced win and the other side has not |
| `pos1` to `pos100` | 100 positions of the uniform sample with a forced mate |

Build: `lake build ChessSolve`, about 10 minutes with `LEAN_NUM_THREADS=1` on a busy machine. It does not need the counting proofs.

The independent checker nanoda accepted `box_sound`, `Entry.sound`, `Bare.not_wins`, `Wins.length_lt`, `WinsD.wins`, `corner_draw`, `mate_possible`, `pos1`, `pos2`, `library_sound`, `enclosedW_sound`, `enclosedB_sound` and `queen_mate` with everything they depend on, without type errors.

## Boxes
A box gives every square a set of allowed contents (13 bits). All 64 sets are packed into one number of 1024 bits, so the Lean kernel works on them with its fast integer operations. The checker walks a strategy tree in which every move of the winner gives check, and tests that every legal reply on every board of the box is answered. The king of the losing side is fixed. The king of the winner may stand on any allowed square; then the theorem needs the condition that the winner's moves are legal (`Side`). Castling rights and, with the winner to move, en passant targets are arbitrary.

Time in the kernel: 100 fixed positions (441 nodes) in about 15 s, so about 35 ms per node; 500 boxes in 9 to 30 s depending on load. The first checker needed one second or more per node. The goal of 10 ms is not reached.

## Counted sets of reachable positions with a known winner
**At least 7774056364532394274910630195907451956 (7.8e36) reachable positions have a known winner.** Three parts with different standing:

| Part | Standing |
|---|---|
| The winner | `queen_mate`, proved in Lean for every position with the pattern below |
| The positions are reachable, because they belong to the set V1 | proof on paper with computer checks, confirmed with corrections by an independent check (`research/lower`, `research/check_v1`), not in Lean |
| The number of positions of V1 with the pattern | exact integers from one program (`queen.cpp`), tested by sampling, not in Lean |

The pattern: the king of the losing side stands in a corner. The side to move has a queen that can go to the square diagonally next to it, where it is protected and no man except the king can take it. This is mate whatever else is on the board.

The count takes the first configurations of three classes of king pairs in V1. It leaves out cases that are awkward to count (second window, rare table rows, some queens and protectors far away), so it is a lower bound for the pattern.

| Configuration | Mated king | One king pair | Images | Positions | Sample: expected | found |
|---|---|---|---|---|---|---|
| 12 (a1 h1) | a1 | 347746451194761952854519825894947500 | 8 | 2.782e36 | 221.2 | 223 |
| 12 | h1 | 331837195945467524913782108121385109 | 8 | 2.655e36 | 211.1 | 228 |
| 39 (a1 h8) | a1 | 168227658366996652266138588245365874 | 4 | 6.729e35 | 53.4 | 42 |
| 39 | h8 | 168308750662039583652365451961132069 | 4 | 6.732e35 | 53.4 | 58 |
| 8 (a1 g1) | a1 | 61952596955900844318137410184424957 | 16 | 9.912e35 | 78.4 | 86 |

The sample has 520000 random placements of V1, each tested with either side to move. A mate search confirmed a mate in one in all 637 accepted positions. The test in the sample and the count use separate code for the pattern, but the same geometry tables.
A first test disagreed with the count by a factor of 2. The test was wrong: for a1 h1 it looked at both mirror views of a position. It now uses the single view that defines V1.

In random members of V1, 45% have a forced mate found with checks up to 5 moves (20000 positions). So the counted set is a small part of what can be decided.

### First set: knight mates in V0
5417549923913785740315630938075290 (5.4e33) positions. The same three parts:

| Part | Standing |
|---|---|
| The winner of every position in the 1856 boxes | proved in Lean |
| The positions counted are reachable, because they belong to the set V0 | proof on paper with computer checks, confirmed by an independent check (`research/lower`, `research/check_lower`), not in Lean |
| The number of positions of V0 in the boxes | exact integers from one program (`count.cpp`), tested by sampling, not in Lean |

The set: positions of V0 (28 men, no pawns, kings enclosed on a1 and a8) in which the side to move mates with a knight on c7 or b6 (or the mirror image), with some further conditions that keep the boxes simple, and the V0 condition on the window f1-h4. White to move: 1218414680037683203311608533020807 with the mate on c7 and 1490360281919209666846206936016838 on b6. The mirror image doubles the sum.

Tests: 15 million random members of V0 from a separate sampler. Found 24073 and 29007, expected 23832 and 29151 (1.6 and -0.8 standard deviations). Of a first 10834 members, a mate search confirmed all, and each lies in exactly one box; 298581 sampled positions outside the set lie in no box.
An earlier version counted positions in which b6 holds a white man, so that the knight cannot go there. The mate search found this; it is corrected.

Open: a second counting program. 

## A checker for every position
`ChessSolve/Solver.lean` has a checker `solve` that takes any position and any strategy tree, with checking and quiet moves. `solve_sound` says that its answer is right for every position and every tree. It is compiled (`lake build solvecheck`), so its answers rest on the Lean compiler and on the small program that reads the file (`SolveCheck.lean`), besides the kernel.

**Result: 5669 of 10000 random legal positions (56.7% +- 1.0%) have a proved winner.** The sample is from Tromp's uniform sample. The strategy trees come from an untrusted search (`pns2.cpp`) and are in `census/sample10000.txt.xz`. The checker accepted all 5669 in 15 seconds. Run: `xz -dc research/solve/census/sample10000.txt.xz | .lake/build/bin/solvecheck -q`.

The winner in each of the 5669 positions is proved. For all legal positions this gives an estimate of 56.8% +- 1.0%, with each position weighted by 1/multiplicity as Tromp's sample needs.

The first version needed 1.2 s for 400 positions, the present one 0.19 s. `Fast.lean` and `FastPos.lean` replace the rules by code with tables and arrays that is proved equal to them.

Next: a search guided by Stockfish (`gp.cpp`) for the other 43%. In a first test it solved 6 of 33 of them in 20 seconds each, and the checker accepted all 6. In about 70% of 200 undecided positions Stockfish sees an advantage of 5 pawns or more, or a mate.

## Results by sampling (not proved)
Uniform samples of Tromp, legality by Osterlund, weights 1/multiplicity, errors 95%.

| Quantity | Value |
|---|---|
| Legal positions covered by the 11716 boxes proved in Lean, measured on a sample that was not used to build them | 0.572% +- 0.062%, about 2.8e42 positions |
| The same for the first 3000 boxes, without their mirror images and exchanged colours | 0.174% +- 0.035%, about 8.4e41 positions |
| All 24545 boxes found (not checked in Lean): without and with images | 0.195% +- 0.037% and 0.644% +- 0.066% |
| Positions with a forced mate found by checks only, up to 5 moves (112754 positions) | 45.58% +- 0.29% |
| The same with proof-number search, all moves, 10000 expansions (10000 positions) | 56.7% +- 1.0% |

Correction of 28 December: earlier versions of this report gave 0.572% for the first 3000 boxes. That number included their mirror images and exchanged colours, which were not proved then. The images now have certificates of their own in the library, 8716 after removing duplicates, so 0.572% holds for boxes proved in Lean. Output in `checks/library.txt`.
The mates in the library are short: the loser is already checkmated, or the next move mates.
The 325 test positions covered with images were compared with a separate search program: all have the mate.
A budget ten times larger solved 6 of 300 open positions, so more of the same search adds only about 1%.
Stockfish 18 with 2 million nodes per position reports a mate, or the game has ended, in 65% of 200 positions. So 75% by mates alone needs much more search per position than assumed in the first plan.

## A complete small game: 5x5 chess (not finished)
Gardner's 5x5 chess has been known as a draw since 2013 (arXiv:1307.7118), partly by engine output and judgement. We search for a full certificate: for each side a closed set of positions in which it never loses.

Done so far, each with a closed set that a separate program checked completely:

| Claim | Positions in the set |
|---|---|
| After 1.a3 Nc3 White never loses | 164792 |
| After 1.a3 Nxa3 White never loses | 635978 |
| After 1.a3 d3 White never loses | 958294 |
| After 1.a3 e3 White never loses | 674852 |
| After 1.Na3 Black never loses | 765772 |
| After 1.Nc3 Black never loses | 994736 |
| After 1.b3 Black never loses | 2614991 |

The tables used (at most 5 men) passed closure checks on 713641360 and 204839110 positions (the two colourings). Samples of 20000 positions from six of the seven sets agree with the library pyffish. All this is checked by programs, not in Lean. In the four knight branches a knight is given up at once, so they are easy.

Open: three of the seven replies to 1.a3 (bxa3, b3 and c3), and four of the seven first moves for Black's half. The value of the start position is not proved here. Details in `mini/README.md`.

## A bug found by Lean
The first library had 3000 boxes, of which Lean rejected 75. The generator ignored that a square on the line of a check can hold a second attacker, which a pawn can capture. After the correction all boxes of the new library were accepted.

## Files here
`box.hpp` solver on boxes; `lib.cpp` grows boxes from sample positions; `filter.cpp`, `cover.cpp` test and measure; `libx.cpp`, `export.cpp` write Lean files; `mate.cpp` mate search by checks; `pns.cpp` proof-number search; `verify.py` independent check of strategy trees with python-chess; `sf.py` comparison with Stockfish; `count.cpp`, `sampv0.cpp`, `boxes.py`, `inbox.cpp`, `lean.py` the set in V0; `queen.cpp` the set in V1 (about 10 to 25 minutes and 3 GB for one case). The programs are not trusted. Input: lines of `Texel.out.94903` (to build) and `Texel.out.95544` (to test) marked legal, first 6 fields, from Tromp's ChessPositionRanking.

## Ideas taken from others
- Reusing a proof for all positions that agree on a relevant part of the board: relevance zones in Go solving, Shih, Wu, Wei, Wu (AAAI 2022, arXiv:2112.02563) and Lin et al. (arXiv:2510.00689). A box is a finer version: a set of contents for every square.
- Computing with sets of states instead of single states: abstract interpretation in program analysis.
- Untrusted search with a verified checker, and hints in the certificate to keep the check cheap: SAT proof formats such as LRAT.
- Safe sets and strategies as certificates: safety games in control and verification.
- Proof-number search: Allis; the depth-first version (df-pn): Nagai.
- Uniform samples and legality: Tromp, Osterlund. Sampling to estimate the share of draws was discussed in a TalkChess thread of April 2025 ("idea to estimate the percentage of drawn positions in chess").
- Verified endgame tables: Hurd (HOL4), Marzion (Coq).

We did not find earlier work that checks one chess mate for a whole box of boards in a proof assistant. The search was short (27 December 2026) and not exhaustive.
