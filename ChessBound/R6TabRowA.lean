import ChessBound.R6TabEnd
import ChessBound.R6TabRA0
import ChessBound.R6TabRA1
import ChessBound.R6TabRA2
import ChessBound.R6TabRA3
import ChessBound.R6TabRA4
import ChessBound.R6TabRA5
import ChessBound.R6TabRA6
import ChessBound.R6TabRA7
import ChessBound.R6TabRA8
/-! # All rows of the certificate for two marked men, all types but `bO` (generated) -/
namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsA : Rows cA := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rA0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rA1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rA2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rA3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rA4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rA5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rA6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rA7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rA8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rA9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rA10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rA11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rA12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rA13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rA14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rA15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rA16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rA17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rA18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rA19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rA20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rA21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rA22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rA23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rA24⟩
  | 25, _ => exact ⟨XL25, X25_ok, fun v _ h => absurd h (by show ¬ (25 + sz v + 2 ≤ 26); omega)⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 2 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ
