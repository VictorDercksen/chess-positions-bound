import ChessBound.R6TabEnd
import ChessBound.R6TabRS0
import ChessBound.R6TabRS1
import ChessBound.R6TabRS2
import ChessBound.R6TabRS3
import ChessBound.R6TabRS4
import ChessBound.R6TabRS5
import ChessBound.R6TabRS6
import ChessBound.R6TabRS7
import ChessBound.R6TabRS8
import ChessBound.R6TabRS9
/-! # All rows of the certificate for at most one checker (generated) -/
namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rowsS : Rows cS := by
  intro m hm
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, rS0⟩
  | 1, _ => exact ⟨XL1, X1_ok, rS1⟩
  | 2, _ => exact ⟨XL2, X2_ok, rS2⟩
  | 3, _ => exact ⟨XL3, X3_ok, rS3⟩
  | 4, _ => exact ⟨XL4, X4_ok, rS4⟩
  | 5, _ => exact ⟨XL5, X5_ok, rS5⟩
  | 6, _ => exact ⟨XL6, X6_ok, rS6⟩
  | 7, _ => exact ⟨XL7, X7_ok, rS7⟩
  | 8, _ => exact ⟨XL8, X8_ok, rS8⟩
  | 9, _ => exact ⟨XL9, X9_ok, rS9⟩
  | 10, _ => exact ⟨XL10, X10_ok, rS10⟩
  | 11, _ => exact ⟨XL11, X11_ok, rS11⟩
  | 12, _ => exact ⟨XL12, X12_ok, rS12⟩
  | 13, _ => exact ⟨XL13, X13_ok, rS13⟩
  | 14, _ => exact ⟨XL14, X14_ok, rS14⟩
  | 15, _ => exact ⟨XL15, X15_ok, rS15⟩
  | 16, _ => exact ⟨XL16, X16_ok, rS16⟩
  | 17, _ => exact ⟨XL17, X17_ok, rS17⟩
  | 18, _ => exact ⟨XL18, X18_ok, rS18⟩
  | 19, _ => exact ⟨XL19, X19_ok, rS19⟩
  | 20, _ => exact ⟨XL20, X20_ok, rS20⟩
  | 21, _ => exact ⟨XL21, X21_ok, rS21⟩
  | 22, _ => exact ⟨XL22, X22_ok, rS22⟩
  | 23, _ => exact ⟨XL23, X23_ok, rS23⟩
  | 24, _ => exact ⟨XL24, X24_ok, rS24⟩
  | 25, _ => exact ⟨XL25, X25_ok, rS25⟩
  | 26, _ => exact ⟨XL26, X26_ok, rS26⟩

  | n + 27, h => exact absurd h (by omega)

end Chess.R5.T.Typ
