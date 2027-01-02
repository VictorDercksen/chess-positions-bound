import ChessBound.R8CfdQ0
import ChessBound.R8CfdQ1
import ChessBound.R8CfdQ2
import ChessBound.R8CfdQ3
import ChessBound.R8CfdQ4
/-! # Colour-free rows, `dQ`, all (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsdQ : Rows tlE dQ := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rdQ0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rdQ1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rdQ2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rdQ3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rdQ4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rdQ5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rdQ6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rdQ7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rdQ8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rdQ9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rdQ10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rdQ11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rdQ12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rdQ13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rdQ14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rdQ15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rdQ16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rdQ17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rdQ18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rdQ19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rdQ20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rdQ21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rdQ22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rdQ23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rdQ24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rdQ25⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 1 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cg
