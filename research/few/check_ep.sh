#!/usr/bin/env bash
# Diagnostic for en passant, or pass --wings for the two-right subset. This is not the C9 acceptance test.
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
if [[ ${1:-} == --wings ]]; then
shift
cat > Challenge.lean <<'LEAN'
import ChessBound.Rules
namespace Chess.Few.Four.Wings
theorem card :
    ∃ g : Fin 78 → {u : Position // Reachable u ∧
      allSq.countP (fun s => (u.board s).isSome) ≤ 4 ∧
      2 ≤ u.castling.wk.toNat + u.castling.wq.toNat + u.castling.bk.toNat + u.castling.bq.toNat},
      Function.Injective g ∧ Function.Surjective g := sorry
end Chess.Few.Four.Wings
LEAN
module=TwoRights
name=Wings.card
row='sum 2 198 78 120 0'
else
cat > Challenge.lean <<'LEAN'
import ChessBound.Rules
namespace Chess.Few.Four
theorem ep_card :
    ∃ g : Fin 84732 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 4 ∧ p.ep ≠ none},
      Function.Injective g ∧ Function.Surjective g := sorry
end Chess.Few.Four
LEAN
module=EnPassant
name=ep_card
row='sum E 87572 84732 2840 0'
fi
cat > comparator.json <<JSON
{"challenge_module": "Challenge", "solution_module": "ChessBound.Few.Four.$module",
 "theorem_names": ["Chess.Few.Four.$name"], "definition_names": [],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
JSON
lake build Challenge
lake env leanexport Challenge > ../challenge.ndjson
cp lakefile.toml Challenge.lean comparator.json ../judge/
cd ../judge
g++ -O3 -std=c++17 -fopenmp research/few/four.cpp -o ../four
OMP_NUM_THREADS=4 ../four 1 > ../counts
grep -x "$row" ../counts
lake comparator "$@" --challenge-from-export=../challenge.ndjson
