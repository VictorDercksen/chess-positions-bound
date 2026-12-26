import ChessBound.Invariant
import ChessBound.CountMain
/-!
# The bound on reachable chess positions, using king safety
-/

namespace Chess

/-- At most `1460868971982229059776892288107090760808024762` (about 1.46e45) chess positions
are reachable from the initial position by legal moves. -/
theorem reachable_card_safe : ∃ f : {p : Position // Reachable p} →
    Fin 1460868971982229059776892288107090760808024762, Function.Injective f := by
  obtain ⟨f, hf⟩ := inv_card_safe
  refine ⟨fun p => f ⟨p.1, reachable_inv p.2⟩, fun a b h => ?_⟩
  have := hf h
  exact Subtype.ext (congrArg (fun q : {p : Position // Inv p} => q.1) this)

end Chess
