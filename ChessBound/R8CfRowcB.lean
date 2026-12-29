import ChessBound.R8CfcB0
import ChessBound.R8CfcB1
import ChessBound.R8CfcB2
import ChessBound.R8CfcB3
import ChessBound.R8CfcB4
import ChessBound.R8CfcB5
import ChessBound.R8CfcB6
import ChessBound.R8CfcB7
import ChessBound.R8CfcB8
/-! # Colour-free rows, `cB`, all (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowscB : Rows tlX cB := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rcB0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rcB1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rcB2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rcB3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rcB4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rcB5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rcB6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rcB7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rcB8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rcB9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rcB10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rcB11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rcB12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rcB13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rcB14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rcB15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rcB16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rcB17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rcB18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rcB19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rcB20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rcB21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rcB22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rcB23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rcB24⟩
  | 25, _ => exact ⟨XL25, X25_ok, fun v _ h => absurd h (by show ¬ (25 + sz v + 2 ≤ 26); omega)⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 2 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cg
