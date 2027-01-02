import ChessBound.R6CfdA0
import ChessBound.R6CfdA1
import ChessBound.R6CfdA2
import ChessBound.R6CfdA3
import ChessBound.R6CfdA4
/-! # Colour-free rows, `dA`, all (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsdA : Rows tlE dA := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rdA0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rdA1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rdA2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rdA3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rdA4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rdA5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rdA6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rdA7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rdA8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rdA9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rdA10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rdA11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rdA12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rdA13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rdA14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rdA15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rdA16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rdA17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rdA18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rdA19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rdA20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rdA21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rdA22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rdA23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rdA24⟩
  | 25, _ => exact ⟨XL25, X25_ok, fun v _ h => absurd h (by show ¬ (25 + sz v + 2 ≤ 26); omega)⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 2 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cf
