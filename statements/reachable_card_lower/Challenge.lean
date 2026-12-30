import ChessBound.Rules

namespace Chess

/-- At least `1692096019191359544948018317024` chess positions are reachable. -/
theorem reachable_card_lower : ∃ g : Fin 1692096019191359544948018317024 →
    {p : Position // Reachable p}, Function.Injective g := sorry

end Chess
