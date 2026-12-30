import ChessBound.Few.Combine
import ChessBound.Few.Table

namespace Chess

/-- Exactly 3,895,474 reachable positions have at most three men. -/
theorem reachable_men_card :
    ∃ g : Fin 3895474 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 3},
      Function.Injective g ∧ Function.Surjective g :=
  Few.Three.combine Few.Three.counted

end Chess
