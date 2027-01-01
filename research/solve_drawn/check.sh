#!/usr/bin/env bash
# From the repository root, check the staged tree (or a clean checkout).
# Pass --paranoid for all six kernels.
set -euo pipefail
base=ecc98079f6e3c66e1c29e4d6e28ead22bdfe0bc1
tree=$(git write-tree)
git diff --exit-code -- ChessSolve/Drawn.lean ChessSolve/Drawn/
git diff --exit-code "$base" "$tree" -- ChessBound/Rules.lean ChessSolve/Game.lean
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir"/{base,judge}
git archive "$base" | tar -x -C "$dir/base"
git archive "$tree" | tar -x -C "$dir/judge"
echo "Base $base, solution tree $tree"
cd "$dir/base"
n=$(sed -n 's/.*∃ g : Fin \([0-9]*\) →.*/\1/p' ../judge/ChessSolve/Drawn.lean)
[[ "$n" =~ ^[0-9]+$ ]]
echo "N = $n"
printf '\n[[lean_lib]]\nname = "Challenge"\n' >> lakefile.toml
cat > Challenge.lean <<LEAN
import ChessSolve.Game
namespace Chess
theorem reachable_draw_card :
    ∃ g : Fin $n → {p : Position // Reachable p ∧ ¬ Wins .white p ∧ ¬ Wins .black p}, Function.Injective g := sorry
end Chess
LEAN
cat > comparator.json <<'JSON'
{"challenge_module": "Challenge", "solution_module": "ChessSolve.Drawn",
 "theorem_names": ["Chess.reachable_draw_card"], "definition_names": [],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
lake comparator "$@" --challenge-from-export=../challenge.ndjson
