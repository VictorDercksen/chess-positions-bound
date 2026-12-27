import ChessBound.R5Sq00
import ChessBound.R5Sq01
import ChessBound.R5Sq02
import ChessBound.R5Sq03
import ChessBound.R5Sq04
import ChessBound.R5Sq05
import ChessBound.R5Sq06
import ChessBound.R5Sq07
import ChessBound.R5Sq10
import ChessBound.R5Sq11
import ChessBound.R5Sq12
import ChessBound.R5Sq13
import ChessBound.R5Sq14
import ChessBound.R5Sq15
import ChessBound.R5Sq16
import ChessBound.R5Sq17
import ChessBound.R5Sq20
import ChessBound.R5Sq21
import ChessBound.R5Sq22
import ChessBound.R5Sq23
import ChessBound.R5Sq24
import ChessBound.R5Sq25
import ChessBound.R5Sq26
import ChessBound.R5Sq27
import ChessBound.R5Sq30
import ChessBound.R5Sq31
import ChessBound.R5Sq32
import ChessBound.R5Sq33
import ChessBound.R5Sq34
import ChessBound.R5Sq35
import ChessBound.R5Sq36
import ChessBound.R5Sq37
import ChessBound.R5Sq40
import ChessBound.R5Sq41
import ChessBound.R5Sq42
import ChessBound.R5Sq43
import ChessBound.R5Sq44
import ChessBound.R5Sq45
import ChessBound.R5Sq46
import ChessBound.R5Sq47
import ChessBound.R5Sq50
import ChessBound.R5Sq51
import ChessBound.R5Sq52
import ChessBound.R5Sq53
import ChessBound.R5Sq54
import ChessBound.R5Sq55
import ChessBound.R5Sq56
import ChessBound.R5Sq57
import ChessBound.R5Sq60
import ChessBound.R5Sq61
import ChessBound.R5Sq62
import ChessBound.R5Sq63
import ChessBound.R5Sq64
import ChessBound.R5Sq65
import ChessBound.R5Sq66
import ChessBound.R5Sq67
import ChessBound.R5Sq70
import ChessBound.R5Sq71
import ChessBound.R5Sq72
import ChessBound.R5Sq73
import ChessBound.R5Sq74
import ChessBound.R5Sq75
import ChessBound.R5Sq76
import ChessBound.R5Sq77
import ChessBound.R5TableEnd
import ChessBound.R5Special
/-!
# At most 989628016790905109130406427680813272172134616 (about 9.896e44) chess positions are reachable

`reachable_card_joint`: joint conditions on both kings, checks, pawns, captures and promotions, evaluated by the kernel.
-/

namespace Chess.R5
open Count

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

theorem total_le : 4 * (total csAll + 371153683502273185451198050343055734512358) +
    33666715424013145530827453382133260889527616 ≤ 989628016790905109130406427680813272172134616 := by
  decide +kernel

end Chess.R5

namespace Chess
open Count

/-- At most `989628016790905109130406427680813272172134616` (about 9.896e44) chess positions are reachable. -/
theorem reachable_card_joint : ∃ f : {p : Position // Reachable p} →
    Fin 989628016790905109130406427680813272172134616, Function.Injective f :=
  R5.reachable_card_of R5.pair_cards R5.squares R5.bad_cardB special_card R5.total_le

/-- The bound is below `10 ^ 45`. -/
theorem joint_lt : 989628016790905109130406427680813272172134616 < 10 ^ 45 := by decide

end Chess
