import ChessBound.Few.Combine
import ChessBound.Few.Table
import ChessBound.Few.Four.Single
import ChessBound.Few.Four.Corner
import ChessBound.Few.Four.Men

namespace Chess

/-- Exactly 3,895,474 reachable positions have at most three men. -/
theorem reachable_three_card :
    ∃ g : Fin 3895474 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 3},
      Function.Injective g ∧ Function.Surjective g :=
  Few.Three.combine Few.Three.counted

/-- The accepted M2 row together with every four-man en passant position. -/
theorem reachable_men_ep_subtotal :
    ∃ g : Fin 3980206 → {p : Position // Reachable p ∧ Few.Four.Known p},
      Function.Injective g ∧ Function.Surjective g :=
  Few.Four.subtotal reachable_three_card

/-- A bijection on the four-man row without a target completes the K = 4 count. -/
theorem reachable_four_of_remainder {n : Nat}
    (rest : ∃ f : Fin n → {p : Position // Reachable p ∧ men p.board = 4 ∧ p.ep = none},
      Function.Injective f ∧ Function.Surjective f) :
    ∃ g : Fin (3980206 + n) → {p : Position // Reachable p ∧ men p.board ≤ 4},
      Function.Injective g ∧ Function.Surjective g :=
  Few.Four.assemble reachable_three_card rest

/-- Only the one-right and no-right counts without targets remain. -/
theorem reachable_four_by_rights {n m : Nat}
    (one : SplitCount.Exact (fun p => Reachable p ∧ Few.Four.Remaining p ∧
      Few.Four.rightsCount p.castling = 1) n)
    (zero : SplitCount.Exact (fun p => Reachable p ∧ Few.Four.Remaining p ∧
      Few.Four.rightsCount p.castling = 0) m) :
    ∃ g : Fin (3980284 + (n + m)) → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) ≤ 4},
      Function.Injective g ∧ Function.Surjective g := by
  rw [show 3980284 = 3980206 + 78 from rfl, Nat.add_assoc]
  exact reachable_four_of_remainder (Few.Four.byRights one zero)

/-- Exactly 1,031,004,320 reachable positions have at most four men. -/
theorem reachable_men_card :
    ∃ g : Fin 1031004320 → {p : Position // Reachable p ∧ allSq.countP (fun s => (p.board s).isSome) ≤ 4},
      Function.Injective g ∧ Function.Surjective g :=
  reachable_four_by_rights Few.Four.one_card Few.Four.zero_card

end Chess
