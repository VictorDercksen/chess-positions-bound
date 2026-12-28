import ChessBound.R6CfcA0
import ChessBound.R6CfcA1
import ChessBound.R6CfcA2
import ChessBound.R6CfcA3
import ChessBound.R6CfcA4
import ChessBound.R6CfcA5
import ChessBound.R6CfcA6
import ChessBound.R6CfcA7
import ChessBound.R6CfcA8
/-! # Colour-free rows, `cA`, all (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowscA : Rows tlX cA := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rcA0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rcA1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rcA2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rcA3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rcA4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rcA5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rcA6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rcA7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rcA8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rcA9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rcA10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rcA11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rcA12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rcA13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rcA14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rcA15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rcA16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rcA17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rcA18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rcA19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rcA20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rcA21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rcA22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rcA23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rcA24⟩
  | 25, _ => exact ⟨XL25, X25_ok, fun v _ h => absurd h (by show ¬ (25 + sz v + 2 ≤ 26); omega)⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 2 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cf
