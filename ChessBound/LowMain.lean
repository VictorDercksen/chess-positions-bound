import ChessBound.LowG14
import ChessBound.LowOpening

/-!
# A lower bound for the number of reachable positions

At least 1692096019191359544948018317024 positions can be reached, for the same `Reachable`
as in the upper bound. In the family no castling right and no en passant target is left.
-/

namespace Chess

open Low in
theorem reachable_card_lower : ∃ g : Fin 1692096019191359544948018317024 →
    {p : Position // Reachable p}, Function.Injective g :=
  lower_bound (K := K0) (U := 2 ^ 24 - 1) (M := 423024004797839886237004579256) T_ok r0
    (by decide +kernel) images_ok (by decide)

theorem lower_gt : 10 ^ 30 < 1692096019191359544948018317024 := by decide

end Chess
