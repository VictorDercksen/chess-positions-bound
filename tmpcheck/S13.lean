import ChessSolve.Game
namespace Chess
theorem reachable_endless_card :
    ∃ g : Fin 2249754624 → {p : Position // Reachable p ∧
      (∃ S, SafeSet .white S ∧ S p ∧ ∀ q, S q → ∃ m, legal q m = true) ∧
      (∃ S, SafeSet .black S ∧ S p ∧ ∀ q, S q → ∃ m, legal q m = true)},
      Function.Injective g := sorry
end Chess
