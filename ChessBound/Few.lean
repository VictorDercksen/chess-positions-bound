import ChessBound.Few.Combine
import ChessBound.Few.Table
import ChessBound.Few.Four.Partition
import ChessBound.Few.Four.Corner
import ChessBound.Few.Four.Rights

namespace Chess

/-- Exactly 3,895,474 reachable positions have at most three men. -/
theorem reachable_men_card :
    ∃ g : Fin 3895474 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 3},
      Function.Injective g ∧ Function.Surjective g :=
  Few.Three.combine Few.Three.counted

/-- The accepted M2 row together with every four-man en passant position. -/
theorem reachable_men_ep_subtotal :
    ∃ g : Fin 3980206 → {p : Position // Reachable p ∧ Few.Four.Known p},
      Function.Injective g ∧ Function.Surjective g :=
  Few.Four.subtotal reachable_men_card

/-- A bijection on the four-man row without a target completes the K = 4 count. -/
theorem reachable_four_of_remainder {n : Nat}
    (rest : ∃ f : Fin n → {p : Position // Reachable p ∧ men p.board = 4 ∧ p.ep = none},
      Function.Injective f ∧ Function.Surjective f) :
    ∃ g : Fin (3980206 + n) → {p : Position // Reachable p ∧ men p.board ≤ 4},
      Function.Injective g ∧ Function.Surjective g :=
  Few.Four.assemble reachable_men_card rest

end Chess
