import ChessBound.Rules

namespace Chess

/-- At most `989628016790905109130406427680813272172134616` chess positions are reachable. -/
theorem reachable_card_joint : ∃ f : {p : Position // Reachable p} →
    Fin 989628016790905109130406427680813272172134616, Function.Injective f := sorry

end Chess
