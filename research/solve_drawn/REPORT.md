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
