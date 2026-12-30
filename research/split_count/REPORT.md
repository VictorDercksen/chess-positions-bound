# C11 — Combining counts across a split

**G1.** Two complementary children of a reachable class give additive
lower bounds, upper bounds and exact counts, including when either
size is zero. The three statements in `work/C11.md` passed the clean
comparison with all six kernels. No new numerical bound is claimed.

## M1 — The three rules

`ChessBound/SplitCount/Basic.lean` uses Lean's `Fin.addCases` to
enumerate the positive child first and the negative child second.
Within each block the child's injection recovers the index. Between
blocks equality would imply both B and its negation. For an exact
count, a case split on B picks the child whose surjection supplies a
preimage. In the upper bound the direction reverses. Encode a position
using its child's injection and add m to the negative child's index.
The two intervals do not intersect. No construction picks an element
of a possibly empty class.

## M2 — Whole-space application

`ChessBound/SplitCount/Classes.lean` applies each rule at A = True
with B = Sparse, and at A = ¬Sparse with B = Dense. Each row also
requires reachability.

| Row | Predicate | Size parameter |
| --- | --- | --- |
| C9 | At most three occupied squares | s |
| C10 | 32 occupied squares, all white pawns on rank 1 and black pawns on rank 6, filling both ranks | d |
| Residual | Neither Sparse nor Dense | r |

Ranks start at zero. `dense_not_sparse` uses 32 > 3. Thus the
second positive child is exactly Dense. The third row includes, for
example, any reachable 32-man position with a missing home pawn.
The theorem retains this whole row even when no count is available.

`three_way_lower`, `three_way_upper` and `three_way_exact` each take
three hypotheses of the corresponding kind and give s + (d + r).
The solution imports only the rules and C11 modules. The following
application type-checked separately with the existing compiled C9
and C10 modules. Their exact theorems discharge the first two inputs.
The residual bijection remains conditional. For a lower or upper
bound the residual injection in the appropriate direction is likewise
an input. C11 does not determine r.

```lean
import ChessBound.Few
import ChessBound.HomePawns
import ChessBound.SplitCount
open Chess Chess.SplitCount

example {r : Nat} (hr : Exact (fun p => Reachable p ∧ Residual p) r) :
    Exact Reachable (3895474 + (25452174 + r)) :=
  three_way_exact reachable_men_card reachable_home_pawns_card hr
```

To repeat this optional integration check, save the block in
`/tmp/C11Integration.lean`, then run
`lake build ChessBound.Few ChessBound.HomePawns ChessBound.SplitCount`
and `lake env lean /tmp/C11Integration.lean`. I reused cached objects
for Few and HomePawns for this check only. Neither is needed for the
clean comparison.

## M3 — Direct finite check

`ChessBound/SplitCount/Example.lean` uses the same `join` as M1.
Of six elements, the parent contains 0 through 4. Test X selects
0, 1, 2 and Y selects 2, 3. Repeating X inside X gives 3 + 0.
Inside the complement of X, Y contributes only 3 and the remainder
contains only 4. Lean checks the joined list against direct filtering
of all six elements, including the order and exclusion of 5.

The disjoint union count is (3 + 0) + 1 = 4. The full count is
(3 + 0) + (1 + 1) = 5. Adding the raw test counts gives 3 + 2 = 5
for the union and counts 2 twice. Adding the cumulative counts for
X and X ∪ Y gives 3 + 4 = 7 because every element of X occurs twice.
The four Tiny theorems check these cases with Lean's kernel.

## Reproduction and evidence

From the repository root on Linux with Lean 4.37.1 and bubblewrap:

```sh
export LEAN_NUM_THREADS=3
lake build ChessBound.SplitCount
taskset -c 0-3 bash research/split_count/check.sh
```

The script adapts `research/solve_won/check.sh`. It archives main at
`031617e898f1bd3251772c5f8ef6349b1dff650f` and the solution at HEAD
separately. It extracts the challenge verbatim apart from indentation
and blank lines from the base work item. Only the challenge has proof
placeholders. It imports only ChessBound.Rules. Both copies receive
the same temporary Challenge library, challenge and comparator config.

1. Base copy: `lake build Challenge`, then
   `lake env leanexport Challenge > ../challenge.ndjson`.
2. Solution copy: `lake comparator --paranoid --challenge-from-export=../challenge.ndjson`,
   then `lake build ChessBound.SplitCount` and `lake env lean Audit.lean`.

All six accepted the three `Chess.reachable_split_*` statements
(Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default).
The applications and examples were built and audited in Lean. They
are outside the three-name comparator list.

| Declarations in the axiom audit | Axioms reported |
| --- | --- |
| All three split rules and all three whole-space applications | propext, Classical.choice, Quot.sound |
| dense_not_sparse, Tiny.repeated_empty | none |
| Tiny.enumeration | propext, Quot.sound |
| Tiny.split_counts, Tiny.double_count | propext |

The first sandbox attempt stopped before comparison because the host
lacks /root and /run/user. As in C10, I set COMPARATOR_BWRAP to a
temporary launcher that skips only the requested --tmpfs mounts for
these two absent paths, then calls `research/solve_won/offline-bwrap`.
Network isolation and read-only mounts remain in place. To repeat on
a host with those missing paths, run this in Bash before the script.
An initial reproduction snippet passed the launcher path via an
environment variable. The comparator cleared it. The version below
writes the absolute path directly into the temporary launcher.

```sh
export COMPARATOR_BWRAP=$(mktemp)
cat > "$COMPARATOR_BWRAP" <<'SH'
#!/usr/bin/env bash
set -eu
args=()
while (($#)); do
  if [[ $1 = --tmpfs && ( $2 = /root || $2 = /run/user ) && ! -e $2 ]]; then
    shift 2
  else
    args+=("$1")
    shift
  fi
done
SH
printf 'exec %q "${args[@]}"\n' "$PWD/research/solve_won/offline-bwrap" >> "$COMPARATOR_BWRAP"
chmod +x "$COMPARATOR_BWRAP"
```

The complete M3 tree `4179b754e254b2179fb45125f23f6bc5cd031358`
took 61.4 s for the script, peak child RSS 1,039,172 KiB. The host
exposed nine CPUs and 9.7 GiB. The command used affinity 0–3.
`lake exe perft` passed all 17 tests. `python3 -I tools/reach.py .`
listed the same 580 skipped files as the base. Both
`python3 -I paper/check_numbers.py` and
`python3 -I paper/values/check_numbers.py` passed. I did not rebuild
the entire repository or repeat the independent C9/C10 counts.
There are no external data files.
