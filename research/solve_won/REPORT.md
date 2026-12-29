# S7 — Reachable positions with a winner

## Submission

- Item S7, run by Victor Dercksen. No issue claim, PR or merge for the trial.
- Agent Codex, GPT-6.
- Base `solve` at `961ed9ae9c929b11611f3e9bb2cce8a8407bc1aa`.
- The target is `Chess.reachable_won_card` in `ChessSolve/Won.lean`.
- Machine for the standard check: Linux x86-64, four logical CPUs (taskset 0–3),
  9.7 GiB visible RAM, Lean 4.37.1, LEAN_NUM_THREADS=3.
- No external certificate data. All tables used by the theorem are in Git.
- Only a lower bound on the number of positions is at issue. This does not
  decide the value of the initial position.

## Reproducing the comparison

Run from the root of a clean checkout with the base in Git history.

    export LEAN_NUM_THREADS=3
    bash research/solve_won/check.sh

The script archives the base and the staged tree separately. It adds the
challenge library only in temporary directories. Only the decimal numeral
comes from the solution. The challenge imports the original `ChessSolve.Game`.
The script checks both protected files against the base, builds Challenge,
exports it with `lake env leanexport Challenge`, then runs
`lake comparator --challenge-from-export=../challenge.ndjson` in the other
directory. Pass `--paranoid` to run the additional checkers.

Here the container lacked the empty mount points /root and /run/user.
Bubblewrap also failed when configuring loopback (NETLINK_ROUTE denied).
After creating those empty directories I set
`COMPARATOR_BWRAP=$PWD/research/solve_won/offline-bwrap` and put TMPDIR on
the workspace disk. The launcher creates a fresh offline network namespace
first, then runs Bubblewrap inside it. Even dependency resolution is offline.
The filesystem isolation and Lean binaries are unchanged.

## M1 — Knight mate

The starting material, all four openings, ordering, paths and tempo method
come from the project's `research/lowlean` and `ChessBound/Low*` at the base.
The graph lemmas adapt LowGraph, LowFast, LowBox and LowGame. The move proof
uses `ChessSolve.BoxCheck.box_sound` with strict king safety.

Black plays the knight from h5 to g3, capturing if necessary. White's king on
h1 is surrounded by its own men. The masks exclude knight, pawn and sliding
captures, including a mandatory blocker on f4. Both locations of each tempo
rook work. Counting only Black to move gives four leaves per completed board.
At a parent, every hop must fit its square. If staying is allowed, both empty
and every possible frozen piece must fit. The suffix keeps the mask facts
while the already decided squares distinguish the paths.

- `python3 research/solve_won/generate.py 12` produced 476 nodes, 1,597 edges
  and 496 paths. The generator restricts cert3.cpp in a temporary directory
  using config.txt. It checks that LowData matches the base byte for byte.
  The unrestricted state count printed by the search is a diagnostic only.
- The initial `lake build ChessSolve.Won` failed on an impossible side
  condition with a free position variable. Eliminating the contradictory
  Boolean equality explicitly fixed it. The clean build then passed.
- A graph that retains only Low.Fine forgets the turn and the chosen
  contents. Counting all eight leaves would therefore be unjustified.
  The new Result invariant keeps exactly the needed facts.
- **G1.** The clean standard comparator accepted **34,056,594,012,629,555,736**
  in 5m36s on 29 December 2026. The extra paranoid run was still in progress
  at this checkpoint. No six-kernel result is claimed.
- Next, raise the cap from 12 to 64 states per level. Regenerate the six
  files and update the numeral in both the root count and the statement.
  Stage the result, then repeat the comparison. For the later region route,
  test a black rook on b2 and a black bishop on c3 against the king on a1.

## M2 — Larger graph

- The M1 commit is `49b95d2`. Its separate paranoid Lean kernel
  accepted. The rest of that run is tracked separately.
- `python3 research/solve_won/generate.py 64` retained 3,014 nodes,
  11,424 edges and 963 paths. The unguided alternative of raising
  only the cap further looks insufficient for M3. Before pruning, the
  search reported about 2.94e26 for this one orientation (G5).
  That estimate applies only to this construction.
- The same strict move checker, mask and opening apply. Only the six
  table modules and the two occurrences of the count changed.
- Next route: use the region proof on `low2` at
  `9e811b0e7e7288dba8a7f3e0b430e692f2c388d2`. Put the white king on
  a1, a white knight on b1, a white rook or queen on a2, a black rook
  on b2, a black rook or queen on c1 and a black bishop on c3.
  Rxb1 uncovers the c3 bishop. The c1 slider guards the rook.
  A separate Lean probe accepted the box check. It did not count
  positions. Remove c3 from the eight ordinary dark squares outside
  the windows before counting it as fixed. Retain the special-square
  choices all the way through the proof of reachability.
- A second generation from a fresh archive followed by `diff -qr` matched
  every file. **G1.** The clean standard comparator accepted
  **105,500,741,981,345,928,394,268** in 6m50s. This and subsequent
  larger runs use the default kernel. The M1 replay also passed
  lean4lean and nanoda by this checkpoint.

## M3 — Region and double check

M1's `--paranoid` comparison finished successfully in 19m51s. Lean
paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default all
accepted the M1 number. M2 is commit `fb60372`.

### Construction

The graph alone did not give a promising path to the target. I used
the region method a milestone early. The source is the same repository,
`low2` at the hash above, under the project's Apache 2.0 licence.
`region.py` copies the necessary Reg modules to the Won directory,
rewrites imports and uses namespace Chess.WonRegion to keep the code
separate from low2. In particular, RegH counts seven ordinary dark
squares outside the windows after c3 becomes special. RegEnd retains
the original tag and additionally returns membership and every special
choice. The original frame, opening, rules and legality checks are intact.

The choice at the white corner forces the double check described in M2.
The initial version fixes a7 and b8 to black rooks or queens, b7 to a
black queen, rook or knight, and leaves c2, b3, c7 and b6 empty. The
proof checks that each permitted board fits the exact masks used by
`Box.box_sound`. Only Black to move is counted. We add the entire M2
family. Its mask at a1 excludes the white king, so the two injections
have disjoint images.

### Reproduction

- Fetch the stated low2 commit if absent. Run
  `python3 research/solve_won/region.py`. The script reads the pinned
  commit using `git show`. Running it twice followed by `git diff
  --exit-code` against the staged sources showed identical files.
- `count.py` adapts low2's count2.py and proposes the numeral using
  integer binomial coefficients. For M3 the term in Value.lean checks
  the full sum directly with the kernel. No Python output is trusted.
- `lake build ChessSolve.Won` passed. A draft mask lemma had tried to
  project an implication from a Boolean equality. Rewriting with
  `Bool.or_eq_true` fixed it. Linter warnings in the original sources
  include unused simp arguments and unused variables.
- Next, vary the first row among disjoint choices and allow Rxa2 as
  well as Rxb1. Exchange b1 with a2 and c1 with a3 to get the other
  pattern. Restore more of the black corner and the four knight squares.
  If direct evaluation is too big, use RegTab with new occupation values.
  The original tables assume eight free dark squares and do not apply.
- **G1.** The clean standard comparator accepted the combined number
  **16,776,494,449,661,666,443,497,430,748** in 22m49s.
