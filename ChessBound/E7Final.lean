import ChessBound.E7All
import ChessBound.R7Count
/-!
# The count with en passant targets counted by the patterns
-/

set_option maxRecDepth 100000

namespace Chess.R7

/-- The number of reachable positions, from the tables and the certificates. -/
theorem count7E (h : Hy) (he : Ep.HyE) : ∃ f : {p : Position // Reachable p} → Fin (4 * total7 (fun F R => sqL.getD (8 * F + R) []) + Ep.NsE casL esqL), Function.Injective f :=
  Ep.final7E (fun i hi => sq_get h i hi) (cas h) (esq he) (Nat.ble_eq_true_of_le (Nat.le_refl _))

end Chess.R7
