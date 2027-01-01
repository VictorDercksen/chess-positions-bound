#!/usr/bin/env bash
# Adapted from research/solve_drawn/check.sh. Run at the repository root.
set -euo pipefail
base=13f79805cce7b1010c8cf546b86a025e3788f22e
tree=$(git write-tree)
git diff --exit-code -- ChessSolve.lean ChessSolve/RookPawn.lean ChessSolve/RookPawn/
git diff --exit-code "$base" "$tree" -- ChessBound/Rules.lean ChessSolve/Game.lean lakefile.toml
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir"/{base,judge}
git archive "$base" | tar -x -C "$dir/base"
git archive "$tree" | tar -x -C "$dir/judge"
echo "Base $base, solution tree $tree"
cd "$dir/base"
printf '\n[[lean_lib]]\nname = "Challenge"\n' >> lakefile.toml
sed -n '/^    import ChessSolve.Game$/,/^    end Chess$/s/^    //p' work/S11.md > Challenge.lean
cat > comparator.json <<'JSON'
{"challenge_module": "Challenge", "solution_module": "ChessSolve.RookPawn",
 "theorem_names": ["Chess.rook_pawn_corner"], "definition_names": [],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
lake comparator "$@" --challenge-from-export=../challenge.ndjson
