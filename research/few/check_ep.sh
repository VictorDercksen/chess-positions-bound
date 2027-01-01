#!/usr/bin/env bash
# Diagnostic for the en passant subset only. This is not the C9 acceptance test.
# Adapted from research/few/check.sh. Run from the repository root.
set -euo pipefail
base=47cccc073789a9423bbabf03ba04e57ce823b5e7
tree=$(git write-tree)
git diff --exit-code -- ChessBound.lean ChessBound/Few.lean ChessBound/Few/ research/few/
git diff --exit-code "$base" "$tree" -- ChessBound/Rules.lean lean-toolchain lakefile.toml lake-manifest.json
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir"/{base,judge}
git archive "$base" | tar -x -C "$dir/base"
git archive "$tree" | tar -x -C "$dir/judge"
echo "Base $base, solution tree $tree"
cd "$dir/base"
printf '\n[[lean_lib]]\nname = "Challenge"\n' >> lakefile.toml
cat > Challenge.lean <<'LEAN'
import ChessBound.Rules
namespace Chess.Few.Four
theorem ep_card :
    ∃ g : Fin 84732 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 4 ∧ p.ep ≠ none},
      Function.Injective g ∧ Function.Surjective g := sorry
end Chess.Few.Four
LEAN
cat > comparator.json <<'JSON'
{"challenge_module": "Challenge", "solution_module": "ChessBound.Few.Four.EnPassant",
 "theorem_names": ["Chess.Few.Four.ep_card"], "definition_names": [],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
g++ -O3 -std=c++17 -fopenmp research/few/four.cpp -o ../four
OMP_NUM_THREADS=4 ../four 1 > ../counts
grep -x 'sum E 87572 84732 2840 0' ../counts
lake comparator "$@" --challenge-from-export=../challenge.ndjson
