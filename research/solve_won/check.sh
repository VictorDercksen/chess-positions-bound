#!/usr/bin/env bash
# From the repository root, check the staged tree (or a clean checkout).
# Pass --paranoid for all six kernels.
set -euo pipefail
base=961ed9ae9c929b11611f3e9bb2cce8a8407bc1aa
tree=$(git write-tree)
git diff --exit-code -- ChessSolve/Won.lean ChessSolve/Won/
git diff --exit-code "$base" "$tree" -- ChessBound/Rules.lean ChessSolve/Game.lean
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir"/{base,judge}
git archive "$base" | tar -x -C "$dir/base"
git archive "$tree" | tar -x -C "$dir/judge"
echo "Base $base, solution tree $tree"
cd "$dir/base"
n=$(sed -n 's/.*∃ g : Fin \([0-9]*\) →.*/\1/p' ../judge/ChessSolve/Won.lean)
[[ "$n" =~ ^[0-9]+$ ]]
echo "N = $n"
printf '\n[[lean_lib]]\nname = "Challenge"\n' >> lakefile.toml
cat > Challenge.lean <<LEAN
import ChessSolve.Game
namespace Chess
theorem reachable_won_card :
    ∃ g : Fin $n → {p : Position // Reachable p ∧ ∃ c, Wins c p}, Function.Injective g := sorry
end Chess
LEAN
cat > comparator.json <<'JSON'
{"challenge_module": "Challenge", "solution_module": "ChessSolve.Won",
 "theorem_names": ["Chess.reachable_won_card"], "definition_names": [],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
lake comparator "$@" --challenge-from-export=../challenge.ndjson
