import ChessBound.R6TabEnd
import ChessBound.R6TabRB0
import ChessBound.R6TabRB1
import ChessBound.R6TabRB2
import ChessBound.R6TabRB3
import ChessBound.R6TabRB4
import ChessBound.R6TabRB5
import ChessBound.R6TabRB6
import ChessBound.R6TabRB7
import ChessBound.R6TabRB8
/-! # All rows of the certificate for two marked men, type `bO` (generated) -/
namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsB : Rows cB := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rB0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rB1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rB2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rB3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rB4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rB5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rB6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rB7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rB8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rB9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rB10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rB11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rB12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rB13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rB14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rB15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rB16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rB17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rB18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rB19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rB20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rB21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rB22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rB23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rB24⟩
  | 25, _ => exact ⟨XL25, X25_ok, fun v _ h => absurd h (by show ¬ (25 + sz v + 2 ≤ 26); omega)⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 2 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ
