# S10 — Opening audit for each colour

Grade **tool**. Base `acf22689758a12dba651332c126ae0dc9312e3d1`.
Both policies have unresolved replies. Neither certifies non-loss.

## Reproduce

From a clean checkout with the pinned Lean toolchain and Python 3.10 or later,
run `python3 research/root_audit/check.py`. To retain the same temporary
outputs, run `python3 research/root_audit/check.py --save /tmp/opening-run`
with a new directory. No engine, chess library or network access is needed
once Lean is installed.

The Python search enumerates all two-ply paths before selecting a policy.
It takes the first move in numeric (source, destination) order whenever the
protected side moves and takes all legal moves otherwise. Promotion is
impossible at this depth. White plays b1–a3 then a1–b1. Black answers every
first move with a7–a5, then plays the first legal continuation, usually
a5–a4. These are deliberately simple baselines.

| Graph | Paths by depth from zero | Distinct states at those depths |
|---|---|---|
| Unrestricted | 1, 20, 400 | 1, 20, 400 |
| White protected | 1, 1, 20, 20, 445 | 1, 1, 20, 20, 268 |
| Black protected | 1, 20, 20, 445, 445 | 1, 20, 20, 268, 268 |

The 177 excess paths per policy are transpositions. Every last-layer
state is open. There are zero mates and zero stalemates. The two sets of
268 states differ. For example, only the Black policy has a nonempty ep
field at its boundary, in one state.

| Sorted frontier | Keys | SHA-256 |
|---|---:|---|
| opening.txt | 400 | `432c1631767c08e6715a824868338fc2d520e83de2f7ba4ff9d40af308ecf85d` |
| white.txt | 268 | `0da6641d0e1bb59451e07e4d5d83e52aff0cb823919014dd9c17d1377a79d9fa` |
| black.txt | 268 | `56cd492a52fe69457e3fcfdb823b1e20edc545ba7f3af765c31c73559208d137` |

## Replay and recovery

Each text file has one complete ASCII key per line, sorted with a final LF.
Read squares a1 through h8 in increasing square number (uppercase White,
dot empty), turn w/b, four bits in wk,wq,bk,bq order, then the ep square
in decimal or a dash. In the corresponding JSON, look up
`layers[depth][key]` for the label and outgoing pairs [move, child key].
Moves give source, destination and promotion separated by commas. To
recover every parent scan the preceding layer for each pair whose child
equals the key. Repeat to depth zero to recover the histories. Only equal
keys in the same layer coalesce. Path multiplicities flow along every edge.

`Replay.lean` uses the starting position, legal moves, king safety and
successors from `ChessBound/Rules.lean`. Its exhaustive scan follows
`Perft.lean` with promotion candidates restricted by the rules. Python
checks the exact required move set, child keys, reachable layers, counts
and labels against those answers, including at the horizon. Only the legal
move calculation is cached across depths. This follows the quantifiers in
`ChessSolve/Game.lean` and `ChessSolve/Closed.lean`. There is no closure
argument for the resulting boundary.

A clean run with three Lean threads took 0.15 s for search and 24.15 s
for replay including the build, 1,243 distinct Lean queries and controls.
Peak RSS on Linux was 23,556 KiB for Python and 372,644 KiB for the
largest child. A second run gave byte-identical graphs and frontiers.

The smallest missing-reply failure deletes one White opening from Black's
root, leaving 19 instead of 20. The analogous deletion after b1–a3 also
fails. Both runs separately rejected an illegal move, duplicate or extra
edge, changed placement, turn, castling or ep, a live leaf labelled
stalemate, and a missing boundary node. No unmodified replay failed.

## Next defensive experiment

For the White boundary after a rook move, test one rule on every state
with an undeveloped g1 knight. Play g1–f3 when legal and the knight
cannot be taken immediately. Record every exception, then enumerate all
Black replies and test whether White can develop the f1 bishop and castle
without allowing mate. Keep failures and surviving leaves open until a
safe set closes them. A local development rule alone proves no outcome.
