import ChessBound.LowG14
import ChessBound.LowOpening

/-!
# A lower bound for the number of reachable positions

At least 156273636681477050099270312024 positions can be reached, for the same `Reachable` as in the
upper bound. In the family no castling right and no en passant target is left.
-/

namespace Chess

open Low in
theorem reachable_card_lower : ∃ g : Fin 156273636681477050099270312024 →
    {p : Position // Reachable p}, Function.Injective g :=
  lower_bound (K := K0) (U := 2 ^ 24 - 1) T_ok r0 reach11 reach12 (by decide +kernel) (by decide)

theorem lower_gt : 10 ^ 29 < 156273636681477050099270312024 := by decide

end Chess
