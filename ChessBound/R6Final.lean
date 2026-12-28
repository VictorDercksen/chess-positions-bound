import ChessBound.R6Sq00
import ChessBound.R6Sq01
import ChessBound.R6Sq02
import ChessBound.R6Sq03
import ChessBound.R6Sq04
import ChessBound.R6Sq05
import ChessBound.R6Sq06
import ChessBound.R6Sq07
import ChessBound.R6Sq10
import ChessBound.R6Sq11
import ChessBound.R6Sq12
import ChessBound.R6Sq13
import ChessBound.R6Sq14
import ChessBound.R6Sq15
import ChessBound.R6Sq16
import ChessBound.R6Sq17
import ChessBound.R6Sq20
import ChessBound.R6Sq21
import ChessBound.R6Sq22
import ChessBound.R6Sq23
import ChessBound.R6Sq24
import ChessBound.R6Sq25
import ChessBound.R6Sq26
import ChessBound.R6Sq27
import ChessBound.R6Sq30
import ChessBound.R6Sq31
import ChessBound.R6Sq32
import ChessBound.R6Sq33
import ChessBound.R6Sq34
import ChessBound.R6Sq35
import ChessBound.R6Sq36
import ChessBound.R6Sq37
import ChessBound.R6Sq40
import ChessBound.R6Sq41
import ChessBound.R6Sq42
import ChessBound.R6Sq43
import ChessBound.R6Sq44
import ChessBound.R6Sq45
import ChessBound.R6Sq46
import ChessBound.R6Sq47
import ChessBound.R6Sq50
import ChessBound.R6Sq51
import ChessBound.R6Sq52
import ChessBound.R6Sq53
import ChessBound.R6Sq54
import ChessBound.R6Sq55
import ChessBound.R6Sq56
import ChessBound.R6Sq57
import ChessBound.R6Sq60
import ChessBound.R6Sq61
import ChessBound.R6Sq62
import ChessBound.R6Sq63
import ChessBound.R6Sq64
import ChessBound.R6Sq65
import ChessBound.R6Sq66
import ChessBound.R6Sq67
import ChessBound.R6Sq70
import ChessBound.R6Sq71
import ChessBound.R6Sq72
import ChessBound.R6Sq73
import ChessBound.R6Sq74
import ChessBound.R6Sq75
import ChessBound.R6Sq76
import ChessBound.R6Sq77
import ChessBound.R5TableEnd
import ChessBound.R5Special
/-!
# The bound with the compressed pawn states

The same count as in `R5Final` (same weights, same table of constants), evaluated with the compressed machine: at most
1004319965060716890445482722935869923856810200 (about 1.0043e45) positions are reachable. The bound is weaker than
`reachable_card_joint`; the module is the test of the compression.
-/

namespace Chess.R6
open Count R5

/-- Bounds for the pairs, by square of the king of the side that has moved. -/
noncomputable def csAll (F R : Nat) : List Nat := (([
  [cs00, cs01, cs02, cs03, cs04, cs05, cs06, cs07],
  [cs10, cs11, cs12, cs13, cs14, cs15, cs16, cs17],
  [cs20, cs21, cs22, cs23, cs24, cs25, cs26, cs27],
  [cs30, cs31, cs32, cs33, cs34, cs35, cs36, cs37],
  [cs40, cs41, cs42, cs43, cs44, cs45, cs46, cs47],
  [cs50, cs51, cs52, cs53, cs54, cs55, cs56, cs57],
  [cs60, cs61, cs62, cs63, cs64, cs65, cs66, cs67],
  [cs70, cs71, cs72, cs73, cs74, cs75, cs76, cs77]] : List (List (List Nat))).getD F []).getD R []

theorem all8 {P : Nat → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7) : ∀ R < 8, P R := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro R hR
  rcases (by omega : R = 0 ∨ R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4 ∨ R = 5 ∨ R = 6 ∨ R = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem squares : ∀ F < 8, ∀ R < 8, SqLE F R (csAll F R) := by
  refine all8 (P := fun F => ∀ R < 8, SqLE F R (csAll F R)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine all8 (P := fun R => SqLE _ R (csAll _ R)) ?_
  · exact ⟨sq00, sq01, sq02, sq03, sq04, sq05, sq06, sq07⟩
  · exact ⟨sq10, sq11, sq12, sq13, sq14, sq15, sq16, sq17⟩
  · exact ⟨sq20, sq21, sq22, sq23, sq24, sq25, sq26, sq27⟩
  · exact ⟨sq30, sq31, sq32, sq33, sq34, sq35, sq36, sq37⟩
  · exact ⟨sq40, sq41, sq42, sq43, sq44, sq45, sq46, sq47⟩
  · exact ⟨sq50, sq51, sq52, sq53, sq54, sq55, sq56, sq57⟩
  · exact ⟨sq60, sq61, sq62, sq63, sq64, sq65, sq66, sq67⟩
  · exact ⟨sq70, sq71, sq72, sq73, sq74, sq75, sq76, sq77⟩

theorem total_le : 4 * (R5.total csAll + 371153683502273185451198050343055734512358) +
    33666715424013145530827453382133260889527616 ≤ 1004319965060716890445482722935869923856810200 := by
  decide +kernel

end Chess.R6

namespace Chess
open Count

/-- At most `1004319965060716890445482722935869923856810200` (about 1.0043e45) chess positions are reachable. -/
theorem reachable_card_lump : ∃ f : {p : Position // Reachable p} →
    Fin 1004319965060716890445482722935869923856810200, Function.Injective f :=
  R5.reachable_card_of R5.pair_cards R6.squares R5.bad_cardB special_card R6.total_le

end Chess
