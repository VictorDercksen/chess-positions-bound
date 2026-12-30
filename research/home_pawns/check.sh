#!/usr/bin/env bash
# C10 final bijection. Adapted from research/few/check.sh.
# Run at the repository root against the staged tree or a clean checkout.
set -euo pipefail
base=acf22689758a12dba651332c126ae0dc9312e3d1
tree=$(git write-tree)
git diff --exit-code -- ChessBound.lean ChessBound/HomePawns.lean ChessBound/HomePawns/ research/home_pawns/
git diff --exit-code "$base" "$tree" -- ChessBound/Rules.lean lean-toolchain lakefile.toml lake-manifest.json
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir "$dir"/{base,judge}
git archive "$base" ChessBound lean-toolchain lakefile.toml lake-manifest.json | tar -x -C "$dir/base"
git archive "$tree" ChessBound lean-toolchain lakefile.toml lake-manifest.json | tar -x -C "$dir/judge"
echo "C10. Base $base, solution tree $tree"
cd "$dir/base"
printf '\n[[lean_lib]]\nname = "Challenge"\n' >> lakefile.toml
cat > Challenge.lean <<'LEAN'
import ChessBound.Rules
namespace Chess
theorem reachable_home_pawns_card :
    ∃ g : Fin 25452174 → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩)},
      Function.Injective g ∧ Function.Surjective g := sorry
end Chess
LEAN
cat > comparator.json <<'JSON'
{"challenge_module": "Challenge", "solution_module": "ChessBound.HomePawns",
 "theorem_names": ["Chess.reachable_home_pawns_card"],
 "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
lake comparator "$@" --challenge-from-export=../challenge.ndjson
