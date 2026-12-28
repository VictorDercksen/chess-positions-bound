import ChessBound.R6CfdS0
import ChessBound.R6CfdS1
import ChessBound.R6CfdS2
import ChessBound.R6CfdS3
import ChessBound.R6CfdS4
/-! # Colour-free rows, `dS`, all (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsdS : Rows tlE dS := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rdS0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rdS1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rdS2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rdS3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rdS4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rdS5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rdS6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rdS7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rdS8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rdS9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rdS10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rdS11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rdS12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rdS13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rdS14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rdS15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rdS16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rdS17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rdS18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rdS19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rdS20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rdS21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rdS22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rdS23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rdS24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rdS25⟩
  | 26, _ => exact ⟨XL26, X26_ok, rdS26⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cf
