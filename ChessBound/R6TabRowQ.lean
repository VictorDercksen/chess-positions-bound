import ChessBound.R6TabEnd
import ChessBound.R6TabRQ0
import ChessBound.R6TabRQ1
import ChessBound.R6TabRQ2
import ChessBound.R6TabRQ3
import ChessBound.R6TabRQ4
import ChessBound.R6TabRQ5
import ChessBound.R6TabRQ6
import ChessBound.R6TabRQ7
import ChessBound.R6TabRQ8
import ChessBound.R6TabRQ9
/-! # All rows of the certificate for one marked man and a pawn (generated) -/
namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsQ : Rows cQ := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rQ0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rQ1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rQ2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rQ3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rQ4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rQ5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rQ6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rQ7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rQ8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rQ9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rQ10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rQ11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rQ12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rQ13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rQ14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rQ15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rQ16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rQ17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rQ18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rQ19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rQ20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rQ21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rQ22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rQ23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rQ24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rQ25⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 1 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ
