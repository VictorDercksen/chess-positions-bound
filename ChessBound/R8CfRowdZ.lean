import ChessBound.R8CfdZ0
import ChessBound.R8CfdZ1
import ChessBound.R8CfdZ2
import ChessBound.R8CfdZ3
import ChessBound.R8CfdZ4
/-! # Colour-free rows, `dZ`, all (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsdZ : Rows tlE dZ := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rdZ0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rdZ1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rdZ2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rdZ3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rdZ4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rdZ5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rdZ6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rdZ7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rdZ8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rdZ9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rdZ10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rdZ11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rdZ12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rdZ13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rdZ14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rdZ15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rdZ16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rdZ17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rdZ18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rdZ19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rdZ20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rdZ21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rdZ22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rdZ23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rdZ24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rdZ25⟩
  | 26, _ => exact ⟨XL26, X26_ok, rdZ26⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cf
