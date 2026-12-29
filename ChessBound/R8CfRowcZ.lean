import ChessBound.R8CfcZ0
import ChessBound.R8CfcZ1
import ChessBound.R8CfcZ2
import ChessBound.R8CfcZ3
import ChessBound.R8CfcZ4
import ChessBound.R8CfcZ5
import ChessBound.R8CfcZ6
import ChessBound.R8CfcZ7
import ChessBound.R8CfcZ8
import ChessBound.R8CfcZ9
/-! # Colour-free rows, `cZ`, all (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowscZ : Rows tlX cZ := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rcZ0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rcZ1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rcZ2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rcZ3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rcZ4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rcZ5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rcZ6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rcZ7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rcZ8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rcZ9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rcZ10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rcZ11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rcZ12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rcZ13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rcZ14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rcZ15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rcZ16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rcZ17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rcZ18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rcZ19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rcZ20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rcZ21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rcZ22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rcZ23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rcZ24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rcZ25⟩
  | 26, _ => exact ⟨XL26, X26_ok, rcZ26⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cg
