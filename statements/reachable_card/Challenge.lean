import ChessBound.Rules

namespace Chess

/-- At most `5276337222093968215195061095136956576829200724` chess positions are reachable. -/
theorem reachable_card : ∃ f : {p : Position // Reachable p} →
    Fin 5276337222093968215195061095136956576829200724, Function.Injective f := sorry

end Chess
