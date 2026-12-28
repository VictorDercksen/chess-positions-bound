import ChessBound.R6CfcS0
import ChessBound.R6CfcS1
import ChessBound.R6CfcS2
import ChessBound.R6CfcS3
import ChessBound.R6CfcS4
import ChessBound.R6CfcS5
import ChessBound.R6CfcS6
import ChessBound.R6CfcS7
import ChessBound.R6CfcS8
import ChessBound.R6CfcS9
/-! # Colour-free rows, `cS`, all (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowscS : Rows tlX cS := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rcS0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rcS1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rcS2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rcS3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rcS4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rcS5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rcS6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rcS7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rcS8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rcS9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rcS10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rcS11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rcS12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rcS13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rcS14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rcS15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rcS16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rcS17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rcS18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rcS19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rcS20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rcS21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rcS22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rcS23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rcS24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rcS25⟩
  | 26, _ => exact ⟨XL26, X26_ok, rcS26⟩
  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ.Cf
