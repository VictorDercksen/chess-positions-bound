import ChessBound.R6CrW01
import ChessBound.R6CrW02
import ChessBound.R6CrW10
import ChessBound.R6CrW11
import ChessBound.R6CrW12
import ChessBound.R6CrW20
import ChessBound.R6CrW21
import ChessBound.R6CrW22
import ChessBound.R6CrM1
import ChessBound.R6CrM2
import ChessBound.R6CrEnd
/-!
# Castling: the table for both machines

`tab3E : Tab3W 0 3 rkE (R6.c6N 0)` and `tab3I : Tab3W 3 6 rkI (R6.c6N 3)`: `Tab3` of `R7Pairs` with the weights 56, 60 of 64 at `D`'s king.
-/

namespace Chess.R5.T.Typ.Cr
open Count Cf
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

theorem mOk : ∀ r ≤ 2, MOk r := by
  intro r hr
  match r, hr with
  | 0, _ => exact ⟨p0S, monoS, fAS, sAS⟩
  | 1, _ => exact ⟨p0M1, moM1, fM1, sM1⟩
  | 2, _ => exact ⟨p0M2, moM2, fM2, sM2⟩

theorem dOk : ∀ r ≤ 2, DOk r := by
  intro r hr
  match r, hr with
  | 0, _ => exact dOk0
  | 1, h => exact dOk_of h lD1 fD1 sD1
  | 2, h => exact dOk_of h lD2 fD2 sD2

theorem rows_all : ∀ nw ≤ 2, ∀ nb ≤ 2, 0 < nw + nb → Rows (tDr nb) tlU (cR nw nb) := by
  intro nw hw nb hb h0
  match nw, hw, nb, hb with
  | 0, _, 1, _ => exact rows01
  | 0, _, 2, _ => exact rows02
  | 1, _, 0, _ => exact rows10
  | 1, _, 1, _ => exact rows11
  | 1, _, 2, _ => exact rows12
  | 2, _, 0, _ => exact rows20
  | 2, _, 1, _ => exact rows21
  | 2, _, 2, _ => exact rows22
  | 0, _, 0, _ => exact absurd h0 (by decide)

theorem tab3E : Tab3W 0 3 rkE (R6.c6N 0) := tab3_of (by decide) (fun td _ h => ⟨ite_eq_left h, by
  funext n a b f; rw [Cf.c6_eq, Cf.c6_eq, ite_eq_left h, ite_eq_left (by decide)]⟩) mOk dOk rows_all

theorem tab3I : Tab3W 3 6 rkI (R6.c6N 3) := tab3_of (by decide) (fun td h _ => ⟨ite_eq_right (by omega), by
  funext n a b f; rw [Cf.c6_eq, Cf.c6_eq, ite_eq_right (by omega), ite_eq_right (by decide)]⟩) mOk dOk rows_all

end Chess.R5.T.Typ.Cr

#print axioms Chess.R5.T.Typ.Cr.tab3E
#print axioms Chess.R5.T.Typ.Cr.tab3I
