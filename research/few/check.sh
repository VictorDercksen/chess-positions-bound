#!/usr/bin/env bash
# Adapted from research/solve_won/check.sh. Run from the repository root.
set -euo pipefail
base=ffa033b2f528164acd535e60897901dc82217c40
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
namespace Chess
theorem reachable_men_card :
    ∃ g : Fin 3895474 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 3},
      Function.Injective g ∧ Function.Surjective g := sorry
end Chess
LEAN
cat > comparator.json <<'JSON'
{"challenge_module": "Challenge", "solution_module": "ChessBound.Few",
 "theorem_names": ["Chess.reachable_men_card"], "definition_names": [],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
python3 research/few/three.py > ../positions
test "$(wc -l < ../positions)" -eq 3895474
test "$(LC_ALL=C sort -u ../positions | wc -l)" -eq 3895474
lake comparator "$@" --challenge-from-export=../challenge.ndjson
