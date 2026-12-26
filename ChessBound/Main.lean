import ChessBound.Invariant
import ChessBound.Count
/-!
# The bound on reachable chess positions
-/

namespace Chess

/-- At most `5276337222093968215195061095136956576829200724` (about 5.28e45) chess positions
are reachable from the initial position by legal moves. -/
theorem reachable_card : ∃ f : {p : Position // Reachable p} →
    Fin 5276337222093968215195061095136956576829200724, Function.Injective f := by
  obtain ⟨f, hf⟩ := inv_card
  refine ⟨fun p => f ⟨p.1, reachable_inv p.2⟩, fun a b h => ?_⟩
  have := hf h
  exact Subtype.ext (congrArg (fun q : {p : Position // Inv p} => q.1) this)

end Chess
