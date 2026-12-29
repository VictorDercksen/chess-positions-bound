import ChessBound.R8CfdB0
import ChessBound.R8CfdB1
import ChessBound.R8CfdB2
import ChessBound.R8CfdB3
import ChessBound.R8CfdB4
/-! # Colour-free rows, `dB`, all (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsdB : Rows tlE dB := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rdB0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rdB1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rdB2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rdB3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rdB4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rdB5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rdB6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rdB7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rdB8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rdB9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rdB10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rdB11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rdB12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rdB13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rdB14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rdB15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rdB16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rdB17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rdB18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rdB19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rdB20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rdB21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rdB22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rdB23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rdB24⟩
  | 25, _ => exact ⟨XL25, X25_ok, fun v _ h => absurd h (by show ¬ (25 + sz v + 2 ≤ 26); omega)⟩
  | 26, _ => exact ⟨XL26, X26_ok, fun v _ h => absurd h (by show ¬ (26 + sz v + 2 ≤ 26); omega)⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cg
