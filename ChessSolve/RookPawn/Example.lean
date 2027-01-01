import ChessSolve.RookPawn.Leaf
import ChessBound.Few.Games00

/-! A one-entry certificate. White has just played a7+ against Kb8.
The losing alternative continues the line in ChessSolve.Draw.mate_possible. -/
namespace Chess.RookPawn

def root : FPos := FPos.of (pos 43 48 57 .black)
def retreat : Move := ⟨57,56,none⟩

/-- A root outside the leaf, a legal move, and a positive leaf test. -/
theorem enters : leaf.test root = false ∧ legalV root retreat = true ∧
    leaf.test (applyV root retreat) = true := by decide +kernel

/-- The closed checker can stop immediately after Ka8. -/
theorem certificate : closed .black leaf [(root,some retreat)] = true := by decide +kernel

/-- The one-entry certificate rules out a forced White win from the root. -/
theorem root_safe : ¬ Wins .white root.pos :=
  closed_sound certificate (e := (root,some retreat)) (by simp)

/-- Reaching the root is independent of the certificate. Continue C9's
root121 (Ka1, a2, Kh8) through a6, ...Kb8 and a7+. -/
theorem root_reachable : Reachable root.pos := by
  let n := Low.enc root.pos
  have e : Low.dec n = root.pos := Low.eq_of_same (by decide +kernel)
  rw [← e]
  exact Low.play_next Few.Three.root121 (l := [
    ⟨63,62,none⟩, ⟨0,9,none⟩, ⟨62,61,none⟩, ⟨9,18,none⟩,
    ⟨61,60,none⟩, ⟨18,26,none⟩, ⟨60,59,none⟩, ⟨26,27,none⟩,
    ⟨59,60,none⟩, ⟨27,35,none⟩, ⟨60,59,none⟩, ⟨35,43,none⟩,
    ⟨59,58,none⟩, ⟨8,24,none⟩, ⟨58,57,none⟩, ⟨24,32,none⟩,
    ⟨57,56,none⟩, ⟨32,40,none⟩, ⟨56,57,none⟩, ⟨40,48,none⟩]) (by decide +kernel)

/-- The alternative Kc8 loses to a8=Q mate. -/
theorem blunder :
    let m : Move := ⟨57,58,none⟩
    let q := apply root.pos m
    let promote : Move := ⟨48,56,some .queen⟩
    let z := apply q promote
    legal root.pos m = true ∧ legal q promote = true ∧
    kingSafe z.board z.turn = false ∧ allLegal z (fun _ => false) = true := by
  decide +kernel

end Chess.RookPawn
