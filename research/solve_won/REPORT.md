# S7 — Reachable positions with a winner

**G1 at M4.** The clean comparator accepted a lower bound of
**14,326,108,128,307,251,291,488,009,682,236** distinct reachable positions with a winner.
Black has mate in one in both families. The white king is on h1 in
the knight family and on a1 in the double-check family. This separates
their images, so the counts add without overlap.

## Submission

- Item S7, run by Victor Dercksen. No issue claim, PR or merge for the trial.
- Agent Codex, GPT-6.
- Base `solve` at `961ed9ae9c929b11611f3e9bb2cce8a8407bc1aa`.
- The target is `Chess.reachable_won_card` in `ChessSolve/Won.lean`.
- The standard check ran on Linux x86-64 with four logical CPUs (taskset 0–3),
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

## Milestone log

The commands and next steps below refer to the version at each checkpoint.
To reproduce the current branch, use the M4 instructions and the comparison
script above.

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
  at this checkpoint. See M3 for the completed six-kernel check.
- Next, raise the cap from 12 to 64 states per level. Regenerate the six
  files and update the numeral in both the root count and the statement.
  Stage the result, then repeat the comparison. For the later region route,
  test a black rook on b2 and a black bishop on c3 against the king on a1.

## M2 — Larger graph

- The M1 commit is `49b95d2`. Its separate paranoid Lean kernel
  accepted. The rest of that run is tracked separately.
- `python3 research/solve_won/generate.py 64` retained 3,014 nodes,
  11,424 edges and 963 paths. Raising the cap alone looked
  insufficient for M3. Before pruning, the
  search reported about 2.94e26 for this one orientation (G5).
  That estimate applies only to this construction.
- The same strict move checker, mask and opening apply. Only the six
  table modules and the two occurrences of the count changed.
- The next route uses the region proof on `low2` at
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

## M4 — Both rook captures

**G1.** On 29 December 2026 the standard comparator accepted
**14,326,108,128,307,251,291,488,009,682,236** at commit
`91d0a87abbb1375be789df6e731777e68ebf1161`. The check took 21m30.904s
from a clean start, including the challenge build and export. M4 used
the default Lean kernel. Only M1 was also checked with `--paranoid`.

### Verification

The first attempt built all 133 jobs and exported the solution. The
workspace disconnected during kernel replay before a verdict was available.
The recovery commit preserved the Lean sources and recorded that interruption.

For the completed run I cloned the recovery commit into a fresh workspace.
I verified the Lean 4.37.1 Linux x86-64 archive against the release SHA-256
`dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1`.
The comparison script exported the challenge from `961ed9a` and checked
the separate solution tree `ccfc3622e3ba3f3bb555dfc3e3e8c5cc019b0bed`.
Both protected files matched the base byte for byte. The test used the
offline launcher described above.

    export LEAN_NUM_THREADS=3
    export COMPARATOR_BWRAP=$PWD/research/solve_won/offline-bwrap
    export TMPDIR=$(dirname "$PWD")
    time taskset -c 0-3 bash research/solve_won/check.sh

The challenge build passed all 11 jobs. The solution build passed all
133 jobs. The comparison exited with status 0 and printed

    Lean default kernel accepts the solution
    Your solution is okay!

A separate reproduction started with an empty `ChessSolve/Won/` in a
temporary copy. The two generator commands below reproduced all 39
generated Lean files byte for byte. The region contributed
14,326,108,022,806,509,310,142,081,287,968 positions. Adding the disjoint
105,500,741,981,345,928,394,268 knight positions gave the numeral checked
in the theorem. M3 is commit `ceeeb23`.

### What changed

M3's region is a subset of the new one. Only the larger region and the
disjoint M2 knight family enter the final sum.

- The black rook on b2 can capture a knight, bishop, rook or queen on
  b1 or a2. A black rook or queen immediately behind the captured man
  defends the checking rook. The other adjacent square holds a white
  rook or queen with an empty square behind it, as required for tempo.
  The two patterns cannot overlap. For example, c1 is occupied in the
  b1 pattern and empty in the a2 pattern.
- The bishop on c3 gives the second check. Blocking or capturing only
  the rook cannot stop it. `Double.lean` checks both tactics with
  strict safety and shows that every first choice fits one of them.
- The opposite corner has 49 choices of coarse contents for a7, a6,
  b8 and c8. The only requirement beyond allowed contents is a black
  tempo rook or queen with its second square free. There are four
  choices on b7 and five on each of b3, c2, b6 and c7. An enemy knight
  that would attack a king is excluded.
- The first two groups give 75 distinct states of the counting program.
  Many paths can reach a state. Its continuation count is reusable
  because the state records the counts by kind and bishop square colour.
  The final sum keeps the multiplicity of disjoint choices.
- The old eight-square occupation table could count c3 twice.
  `tables.py` adapts low2's gentab.py and gencount.py to generate fresh
  factors and continuation tables. RegTab checks each factor and each
  batch of five states as lower bounds. Totals.lean replaces M3's direct
  evaluation in Value.lean. Unused table entries contribute zero.

### Commands and scope

    python3 research/solve_won/generate.py 64
    python3 research/solve_won/region.py
    git diff --exit-code
    lake build ChessSolve.Won
    bash research/solve_won/check.sh

The generated files are committed, so verification needs neither Python
nor low2. Regeneration uses Python 3.12, g++ with C++17, the pinned low2
commit and the base config. M2's graph is unchanged. The region generator
printed the same candidate twice and reproduced all staged Lean files.
Its arithmetic is a search aid. The Lean checks do not trust it.

The local build passed. All 43 S7 Lean files are reachable by imports
from `ChessSolve.Won`. The largest source is 275,147 bytes. The diff
from the base is confined to the S7 write list. `git diff --check` passed.
No claim is made about the whole project's default build or the exact
number of reachable positions with a winner.

A separate local measurement compiled the 43 S7 modules individually
using already built imports. It finished in 11m43s with a maximum of
2,096,848 KiB peak RSS for Totals.lean, below 4.4 GB. The clean comparison
and the measurement each used a separate set of four logical CPUs.
The measurement script was outside the archived tree. To measure a
single module again after building, use e.g.

    lake env /usr/bin/time -v lean ChessSolve/Won/Region/Totals.lean

### Failed generalisations and possible extensions

Separate `lake env lean` probes returned false for the strict one-move
box test after forcing c3 empty, or forcing the defending square empty.
To repeat them, import `ChessSolve.Won.Double` and open `Chess` and
`Chess.WonRegion.OA`. Check these equalities with `by decide +kernel`.

```lean
example : Box.win true .black (.node 9 1 none (.line 3) (.line 0) [])
    (Box.put (packed false) 18 1) 0 = false := by decide +kernel
example : Box.win true .black (.node 9 1 none (.line 3) (.line 0) [])
    (Box.put (packed false) 2 1) 0 = false := by decide +kernel
example : Box.win true .black (.node 9 8 none (.line 1) (.line 2) [])
    (Box.put (packed true) 16 1) 0 = false := by decide +kernel
```

These failures concern the certificates. They say nothing about whether
an individual board in a larger box has another win.

A next experiment could count White to move with a rook on b7 and a bishop
on c6. Reserve c6 from the light squares and recompute the placement factors.
That family would be disjoint by turn. It has not been checked. More king
pairs would also need their own opening evidence. No maximum is claimed.
