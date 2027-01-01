# S8 — reachable draws

Codex, GPT-6, run by Victor Dercksen. Claim [#25](https://github.com/VictorDercksen/chess-positions-bound/issues/25).
Base `main` at `ecc98079f6e3c66e1c29e4d6e28ead22bdfe0bc1`. The statement is
`Chess.reachable_draw_card` in `ChessSolve/Drawn.lean`. It concerns the game
in `ChessSolve/Game.lean`. It gives no value for the initial position.

## Reproduction

The check adapts S7's `research/solve_won/check.sh`. From the repository
root, with the base commit available and all input files staged, run

    export LEAN_NUM_THREADS=3
    bash research/solve_drawn/check.sh --paranoid

The script compares Rules and Game with the base. It archives separate
clean trees, builds and exports Challenge on the base, and runs
`lake comparator --challenge-from-export=../challenge.ndjson` on the solution.
The only input from the solution to Challenge is the decimal bound.

Here Lean 4.37.1 ran on Linux x86-64 with CPU affinity 0–3 and 9.7 GiB RAM
visible. Bubblewrap could not configure loopback (NETLINK_ROUTE denied).
I created the missing empty mount points /root and /run/user and set
`COMPARATOR_BWRAP=$PWD/research/solve_won/offline-bwrap` and TMPDIR on the
workspace disk. This repository launcher creates an offline network namespace
before running Bubblewrap. No external certificate files are needed.

## M1 — both kings

C9's `ChessBound.Few.Two` already enumerates all two-man positions.
`Few.classify` excludes other pieces and castling rights. The reachability
invariant supplies safety for the last mover. Thus both colours meet
`ChessSolve.Bare`'s hypotheses. Keeping the position preserves injectivity.

An initial build inferred the wrong subtype when projecting equality.
Giving the projection its own local proof fixed it. `lake build ChessSolve.Drawn`
passed. I did not rebuild unrelated targets. The next construction tests a
stalemate with two blocked pawns as an alternative to the full pawn wall.

**G1.** The clean comparator accepted 7,224 reachable draws with all six
kernels in 5m37s using the command above.

## M2 — a stalemate with locked pawns

I used the alternative route allowed by S8. The suggested full wall would
need continuing defences for both sides. Here Black has no legal move.
There is no claim about that sixteen-pawn wall or nonterminal play.

The opening was built by hand. White keeps all sixteen men, promotes all
eight pawns, and leaves Black with Ka1, pawns a2 and c2, and one knight.
The knight shuttles between c3 and b1. White's bishop shuttles between d2
and e3. The extra four plies give the other bishop phase. Low.play_next
checks each move from the initial position, including the promotions.
The code in `research/solve_drawn/opening.py` uses python-chess
(package `chess` 2.1.0) to translate the game and test a sample finish.

The transport proof uses ChessBound.RegMain.region and the 4×4 window
result ChessBound.RegC6.hw63. Seven windows cover ranks 4–8. At least
one of the disjoint windows a4–d7 and e4–h7 contains at most six of the
thirteen men. The two kings are safe for either phase of both tempo
pieces. The bishop on d2 or e3 shields the c1 king during rearrangement.
White plays Bxc3. The pawn on a2 is blocked by Ka1, the pawn on c2 by
Kc1. Neither pawn can capture. Kc1 guards b1 and b2. The rook on b2
blocks the diagonal to a1. The safety and move proofs allow arbitrary
white queens, rooks, bishops and knights on the upper five ranks.

The counting argument adapts ChessBound.RegMny's binomial split.
Choose a bishop on each square colour, then four queens, four knights
and three rooks. Identical pieces are never labelled. M2 permits final
placements on the first twenty squares starting at a4, leaving the rest
of the region empty. The last move preserves every chosen square. The
black pawn on a2 distinguishes these positions from M1.

I discarded a direct move through a3 while the c1 bishop controlled it,
then moved the bishop first. The first version of the final injection
left a proof obligation open under `exact`. Using `refine` let Lean check
the pawn separately. A rebuild that overlapped edits reported a changed
source. A fresh `lake build ChessSolve.Drawn` passed all 99 jobs.

**G1.** The clean standard comparator accepted **36,756,727,224** reachable
draws in 14m43s, including M1. The command for M2 and later is
`bash research/solve_drawn/check.sh` without the additional kernels.

## M3 — four full ranks

The final placement area now covers the 32 squares of ranks 4 through 7.
The opening, transport and stalemate arguments from M2 are unchanged. The
new count replaces M2 because the smaller area is a subset.

**G1.** The clean standard comparator accepted **161,522,000,647,224**
reachable draws in 14m46s. M2 and M3 used separate archives and separate
sets of four CPUs (0–3 and 4–7). No additional failures at this step.
