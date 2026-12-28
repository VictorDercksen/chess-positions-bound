import ChessBound.CheckPat
/-!
# No pattern of a double check with sliders on neighbouring squares only
-/

namespace Chess.R7.Ep
open DC

theorem pats1_0 : ∀ j < 4, ∀ h : 4 * 0 + j < 64, pats 1 ⟨4 * 0 + j, h⟩ = [] := by decide +kernel
theorem pats1_1 : ∀ j < 4, ∀ h : 4 * 1 + j < 64, pats 1 ⟨4 * 1 + j, h⟩ = [] := by decide +kernel
theorem pats1_2 : ∀ j < 4, ∀ h : 4 * 2 + j < 64, pats 1 ⟨4 * 2 + j, h⟩ = [] := by decide +kernel
theorem pats1_3 : ∀ j < 4, ∀ h : 4 * 3 + j < 64, pats 1 ⟨4 * 3 + j, h⟩ = [] := by decide +kernel
theorem pats1_4 : ∀ j < 4, ∀ h : 4 * 4 + j < 64, pats 1 ⟨4 * 4 + j, h⟩ = [] := by decide +kernel
theorem pats1_5 : ∀ j < 4, ∀ h : 4 * 5 + j < 64, pats 1 ⟨4 * 5 + j, h⟩ = [] := by decide +kernel
theorem pats1_6 : ∀ j < 4, ∀ h : 4 * 6 + j < 64, pats 1 ⟨4 * 6 + j, h⟩ = [] := by decide +kernel
theorem pats1_7 : ∀ j < 4, ∀ h : 4 * 7 + j < 64, pats 1 ⟨4 * 7 + j, h⟩ = [] := by decide +kernel
theorem pats1_8 : ∀ j < 4, ∀ h : 4 * 8 + j < 64, pats 1 ⟨4 * 8 + j, h⟩ = [] := by decide +kernel
theorem pats1_9 : ∀ j < 4, ∀ h : 4 * 9 + j < 64, pats 1 ⟨4 * 9 + j, h⟩ = [] := by decide +kernel
theorem pats1_10 : ∀ j < 4, ∀ h : 4 * 10 + j < 64, pats 1 ⟨4 * 10 + j, h⟩ = [] := by decide +kernel
theorem pats1_11 : ∀ j < 4, ∀ h : 4 * 11 + j < 64, pats 1 ⟨4 * 11 + j, h⟩ = [] := by decide +kernel
theorem pats1_12 : ∀ j < 4, ∀ h : 4 * 12 + j < 64, pats 1 ⟨4 * 12 + j, h⟩ = [] := by decide +kernel
theorem pats1_13 : ∀ j < 4, ∀ h : 4 * 13 + j < 64, pats 1 ⟨4 * 13 + j, h⟩ = [] := by decide +kernel
theorem pats1_14 : ∀ j < 4, ∀ h : 4 * 14 + j < 64, pats 1 ⟨4 * 14 + j, h⟩ = [] := by decide +kernel
theorem pats1_15 : ∀ j < 4, ∀ h : 4 * 15 + j < 64, pats 1 ⟨4 * 15 + j, h⟩ = [] := by decide +kernel

theorem pats1 : ∀ K : Sq, pats 1 K = [] := by
  intro ⟨k, h⟩
  have hj : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hi : k / 4 < 16 := by omega
  have e : k = 4 * (k / 4) + k % 4 := by omega
  have key : ∀ i < 16, ∀ j < 4, ∀ h : 4 * i + j < 64, pats 1 ⟨4 * i + j, h⟩ = [] := by
    intro i hi
    match i, hi with
    | 0, _ => exact pats1_0
    | 1, _ => exact pats1_1
    | 2, _ => exact pats1_2
    | 3, _ => exact pats1_3
    | 4, _ => exact pats1_4
    | 5, _ => exact pats1_5
    | 6, _ => exact pats1_6
    | 7, _ => exact pats1_7
    | 8, _ => exact pats1_8
    | 9, _ => exact pats1_9
    | 10, _ => exact pats1_10
    | 11, _ => exact pats1_11
    | 12, _ => exact pats1_12
    | 13, _ => exact pats1_13
    | 14, _ => exact pats1_14
    | 15, _ => exact pats1_15
    | n + 16, h => omega
  have := key (k / 4) hi (k % 4) hj (by omega)
  simpa only [← e] using this

end Chess.R7.Ep
