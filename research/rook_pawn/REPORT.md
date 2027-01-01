# S11 — The rook-pawn corner defence

Codex, GPT-6, run by Victor Dercksen. [Claim #28](https://github.com/VictorDercksen/chess-positions-bound/issues/28).
Base `13f79805cce7b1010c8cf546b86a025e3788f22e`.

## Result

**G1.** For either turn, every reachable three-man position with Black's king on
a8 and a white a-pawn is drawn in the game of `ChessSolve.Game`.
The theorem is `Chess.rook_pawn_corner`. It leaves the white king free
subject to reachability. It does not settle any opening.

## M1 — Try to refute the statement

From the repository root run

    g++ -std=c++17 -O3 -Wall -Wextra -pedantic research/rook_pawn/search.cpp -o /tmp/s11-search
    /tmp/s11-search

The C++ search is exploratory (G5). It found 1,655,851 states, 580 mates
and 1,120 stalemates. None of the 710 corner candidates was a White win.
These are locally legal placements and turns. The search did not test
whether every one can be reached from the starting position.

The graph includes an a-pawn on ranks 2–7 or any one of the four promoted
pieces anywhere. It discards overlapping men, touching kings and checks
against the last mover. Kings can leave the corner. The pawn can double
from a2 if both squares are clear. It cannot capture a king or take en
passant. A king capture of the extra man leaves a permanent draw option.
Starting at checkmates, mark a White turn when any successor is marked
and a nonterminal Black turn when every successor is marked. This leaves
stalemates and cycles without forced mate unmarked. A bare Black king
cannot force mate by `Chess.Bare.not_wins`.

With Kd6 and a6 against Ka8, Black to move, the search replayed
**…Kb8 a7+ Kc8?? a8=Q#**. The distances were −1, −1, −1, 1, 0
(−1 means unmarked). Leaving a8 here is fine. Failing to return loses.
The last three plies follow `Chess.mate_possible` in `ChessSolve/Draw.lean`.
The example below also checks the losing continuation in Lean.

## M2 — A safe set for Black

`Chess.RookPawn.Zone` permits Black's king on a8, a7 or b8. On b8 with a
pawn on a7 it must be Black's turn. All other requirements are geometric.
The position constructor fixes the three men, clears all castling rights
and removes the en passant target. The main theorem derives those facts
from the three occupied squares and `Chess.reachable_inv`.

* From a7 or b8, return to a8. From a8, step to a7 if the white king
  allows it, capturing the pawn there if present. Otherwise go to b8
  unless the pawn is on a7. In that last case Black is stalemated.
  `Policy.lean` checks legality and the destination conditions for each
  placement. In the stalemate case it checks king safety and every move.
* `Defense.lean` handles an arbitrary legal White move symbolically.
  A king step preserves separation. A pawn push can reach a7 with check,
  but a push to a8 would require an empty a8 and White to move with the
  pawn on a7. The three posts and the turn condition exclude this.
  A double push never sets an en passant target here.
* After Black captures, use `Chess.bare_safe .white`. The resulting
  union is safe for Black. The opposite direction uses
  `Chess.Bare.not_wins` for Black on the original board.

In the first draft, substituting the source square also removed the name
of the moving piece's square from a case. Substituting only the move source
fixed the White step proof. Simplifying the whole context in the bare-king
case hit the recursion limit. Simplifying the board lookup alone sufficed.

## M3 — Executable leaf and reachable example

`Chess.RookPawn.leaf : Chess.Leaf .black` locates the white pieces, tests
separation and compares the complete input against the corner pattern.
It checks the whole array, turn, rights and en passant field without
asking for reachability. `test_ok` gives membership in the safe set and
`leaf_sound` excludes a White win on every accepted input.

At the example root White has Kd6 and a7, Black has Kb8 and is in check.
The test rejects this root. The one-entry list plays **…Ka8**, which is
legal and passes the leaf test immediately. `root_safe` uses
`Chess.closed_sound`. The separate proof `root_reachable` continues
`Chess.Few.Three.root121` in `ChessBound/Few/Games00.lean` for 20 legal
plies using `Chess.Low.play_next`. The move before a7+ was …Kb8 from a8.
`blunder` checks the legal alternative …Kc8 and the mating promotion.

Run the examples and axiom checks from the repository root

```sh
export LEAN_NUM_THREADS=3
lake build ChessSolve.RookPawn
lake env lean --stdin <<'LEAN'
import ChessSolve.RookPawn
open Chess Chess.RookPawn
#print axioms Chess.rook_pawn_corner
#print axioms Chess.RookPawn.test_ok
#print axioms Chess.RookPawn.leaf_sound
#print axioms Chess.RookPawn.enters
#print axioms Chess.RookPawn.certificate
#print axioms Chess.RookPawn.root_safe
#print axioms Chess.RookPawn.root_reachable
#print axioms Chess.RookPawn.blunder
#eval leaf.test root
#eval legalV root retreat
#eval leaf.test (applyV root retreat)
#eval closed .black leaf [(root, some retreat)]
#eval leaf.test (FPos.of (pos 43 40 56 .black))
#eval leaf.test (FPos.of (pos 49 40 56 .white))
#eval leaf.test {applyV root retreat with ep := some 16}
#eval leaf.test {applyV root retreat with castling := ⟨true,false,false,false⟩}
def candidates := [Color.white, Color.black].flatMap fun c =>
  pawns.flatMap fun a => allSq.filterMap fun w =>
    if w != a && apart w 56 then some (FPos.of (pos w a 56 c)) else none
#eval (candidates.length, candidates.countP leaf.test)
LEAN
```

The eight axiom lists each contained only `propext`, `Classical.choice`
and `Quot.sound`. The first four Booleans were false, true, true, true.
The second four were true, false, false, false (Black to move, touching
kings, spurious en passant, spurious castling). The enumeration printed
`(710, 710)` (G5 smoke test). The general soundness proof is independent
of this enumeration.

## Clean check

From the repository root, with the base commit available and the changes
staged or committed, run

    export LEAN_NUM_THREADS=3
    bash research/rook_pawn/check.sh
    bash research/rook_pawn/check.sh --paranoid

The script adapts the S8 check. It archives the base and the solution
into separate empty directories, extracts the challenge verbatim from
the base's `work/S11.md`, builds `Challenge` and exports it with
`lake env leanexport Challenge`. Only the temporary challenge has a
placeholder proof. The solution command is
`lake comparator --challenge-from-export=../challenge.ndjson`. The second
run adds `--paranoid` to check the same theorem with the extra kernels.

On this Linux host Bubblewrap could not create a NETLINK_ROUTE socket
for loopback. As in S8, I used the repository's offline launcher, which
creates the isolated network namespace before invoking Bubblewrap. The
empty mount points /root and /run/user were missing and were created.
I used a workspace temporary directory and limited each comparator to
four CPUs. The two runs overlapped. The host exposed 9.7 GiB of RAM. To repeat with that setup

    export COMPARATOR_BWRAP="$PWD/research/solve_won/offline-bwrap"
    export TMPDIR="$(mktemp -d "$PWD/../s11.XXXXXXXX")"
    taskset -c 0-3 bash research/rook_pawn/check.sh --paranoid
    taskset -c 4-7 bash research/rook_pawn/check.sh

`lake build ChessSolve.RookPawn` passed all 61 jobs. `lake exe perft`
matched all 17 expected counts. `python3 tools/reach.py` returned 1 in
both trees, listing the same 580 pre-existing skipped modules. No new
module was skipped. The paper checks passed with `python3 -I paper/check_numbers.py`,
`python3 -I paper/recompute.py` and `python3 -I paper/values/check_numbers.py`.
The recomputation matched Main.lean. I did not run a whole-repository build
or Victor's separate deciding check.

Both clean comparisons accepted `Chess.rook_pawn_corner` on commit
`ef847827fd4096b1924d077d3f556e4f41d98683` (tree
`474e955249df8e9373e86b0f97bd4e5d4e49e8d0`). The standard comparison
took 4m00s. The paranoid comparison took 9m41s. Lean paranoid, lean4lean,
nanoda, con-leche, con-ron and Lean default all accepted the solution.
Only this report was added after the checks.
