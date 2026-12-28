import ChessBound.R6CfcQ0
import ChessBound.R6CfcQ1
import ChessBound.R6CfcQ2
import ChessBound.R6CfcQ3
import ChessBound.R6CfcQ4
import ChessBound.R6CfcQ5
import ChessBound.R6CfcQ6
import ChessBound.R6CfcQ7
import ChessBound.R6CfcQ8
import ChessBound.R6CfcQ9
/-! # Colour-free rows, `cQ`, all (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowscQ : Rows tlX cQ := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rcQ0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rcQ1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rcQ2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rcQ3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rcQ4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rcQ5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rcQ6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rcQ7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rcQ8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rcQ9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rcQ10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rcQ11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rcQ12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rcQ13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rcQ14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rcQ15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rcQ16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rcQ17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rcQ18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rcQ19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rcQ20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rcQ21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rcQ22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rcQ23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rcQ24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rcQ25⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 1 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cf
