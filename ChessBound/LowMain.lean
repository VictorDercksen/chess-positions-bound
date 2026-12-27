import ChessBound.LowData
import ChessBound.LowOpening

/-!
# A lower bound for the number of reachable positions

At least 40337650400882988124724228 positions can be reached, for the same `Reachable` as in the
upper bound. In the family no castling right and no en passant target is left.
-/

namespace Chess

namespace Low

theorem cert_ok : certOK T S L = true := by decide +kernel

theorem count_ok : (40337650400882988124724228 ≤ rd (count Q S L) 0 ∧ 0 < Q) := by
  decide +kernel

end Low

open Low in
theorem reachable_card_lower : ∃ g : Fin 40337650400882988124724228 →
    {p : Position // Reachable p}, Function.Injective g :=
  lower_bound (by decide +kernel) (by decide +kernel) (by decide +kernel) cert_ok (n := pos11) reach11
    (by decide +kernel) count_ok

theorem lower_gt : 10 ^ 25 < 40337650400882988124724228 := by decide

end Chess
