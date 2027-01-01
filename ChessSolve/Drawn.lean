import ChessSolve.Drawn.Kings
import ChessSolve.Drawn.Layout

namespace Chess

/-- Disjoint families of reachable positions admitting no forced mate by either side. -/
theorem reachable_draw_card :
    ∃ g : Fin 124513533086349624 → {p : Position // Reachable p ∧ ¬ Wins .white p ∧ ¬ Wins .black p}, Function.Injective g := by
  have count := Drawn.kings.add Drawn.positions
    (S := fun p => Reachable p ∧ ¬ Wins .white p ∧ ¬ Wins .black p)
    (fun _ a b => a.2.2.2 b.2.2.2)
    (fun _ a => ⟨a.1,a.2.1,a.2.2.1⟩) (fun _ b => ⟨b.1,b.2.1,b.2.2.1⟩)
  rw [show 7224 + Drawn.value = 124513533086349624 by decide +kernel] at count
  obtain ⟨f,inj,h⟩ := count
  exact ⟨fun i => ⟨f i,h i⟩, fun i j e => inj i j (congrArg Subtype.val e)⟩

end Chess
