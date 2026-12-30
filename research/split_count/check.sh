#!/usr/bin/env bash
# Adapted from research/solve_won/check.sh. Run at the repository root.
set -euo pipefail
base=031617e898f1bd3251772c5f8ef6349b1dff650f
solution=$(git rev-parse HEAD)
git diff --exit-code "$base" "$solution" -- ChessBound/Rules.lean lean-toolchain lakefile.toml work/C11.md
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir"/{base,judge}
git archive "$base" | tar -x -C "$dir/base"
git archive "$solution" | tar -x -C "$dir/judge"
echo "Base $base, solution $solution"
cd "$dir/base"
printf '\n[[lean_lib]]\nname = "Challenge"\n' >> lakefile.toml
sed -n '/^    import ChessBound.Rules$/,/^    end Chess$/s/^    //p' work/C11.md > Challenge.lean
cat > comparator.json <<'JSON'
{"challenge_module": "Challenge", "solution_module": "ChessBound.SplitCount",
 "theorem_names": ["Chess.reachable_split_lower", "Chess.reachable_split_upper", "Chess.reachable_split_exact"],
 "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
lake comparator --paranoid --challenge-from-export=../challenge.ndjson
cat > Audit.lean <<'LEAN'
import ChessBound.SplitCount
open Chess Chess.SplitCount
#print axioms reachable_split_lower
#print axioms reachable_split_upper
#print axioms reachable_split_exact
#print axioms dense_not_sparse
#print axioms three_way_lower
#print axioms three_way_upper
#print axioms three_way_exact
#print axioms Tiny.repeated_empty
#print axioms Tiny.enumeration
#print axioms Tiny.split_counts
#print axioms Tiny.double_count
LEAN
lake build ChessBound.SplitCount
lake env lean Audit.lean
