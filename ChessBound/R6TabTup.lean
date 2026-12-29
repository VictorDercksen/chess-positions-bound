import ChessBound.R6TabChk
import ChessBound.R6TabList
/-!
# Table for typed squares, part 7: every condition is covered by an entry of the list `tl`
-/

namespace Chess.R5.T.Typ
open Count
set_option maxRecDepth 100000

noncomputable def cE (n a b f : Nat) : Nat := nth (nth (nth (nth R6.cTE [] n) [] a) [] b) 0 f
noncomputable def cI (n a b f : Nat) : Nat := nth (nth (nth (nth R6.cTI [] n) [] a) [] b) 0 f

theorem c6_eq (td n a b f : Nat) : R6.c6 td n a b f = if td < 3 then cE n a b f else cI n a b f := by
  unfold R6.c6 cE cI
  simp only [nth_getD]
  split <;> rfl

noncomputable def chkTl (n : Nat) : Bool :=
  (nth tl [] n).all (fun t => okE t.1) && (List.range 9).all fun a => (List.range 9).all fun b => (List.range (mn a b + 1)).all fun f =>
    !(Nat.ble (n + a + b) 30 && (Nat.ble (2 * a + 2 * b + n) (38 + f) && Nat.ble n (14 + (38 + f - (2 * a + 2 * b + n))))) ||
    (nth tl [] n).any fun t => Nat.ble t.2.1 (cE n a b f) && (Nat.ble t.2.2 (cI n a b f) &&
      covL (8 - a) (38 + f - (2 * a + 2 * b + n)) t.1 0 (mn (8 - b) (38 + f - (2 * a + 2 * b + n)) + 1))

set_option Elab.async false
theorem tl_0 : chkTl 0 = true := by decide +kernel
theorem tl_1 : chkTl 1 = true := by decide +kernel
theorem tl_2 : chkTl 2 = true := by decide +kernel
theorem tl_3 : chkTl 3 = true := by decide +kernel
theorem tl_4 : chkTl 4 = true := by decide +kernel
theorem tl_5 : chkTl 5 = true := by decide +kernel
theorem tl_6 : chkTl 6 = true := by decide +kernel
theorem tl_7 : chkTl 7 = true := by decide +kernel
theorem tl_8 : chkTl 8 = true := by decide +kernel
theorem tl_9 : chkTl 9 = true := by decide +kernel
theorem tl_10 : chkTl 10 = true := by decide +kernel
theorem tl_11 : chkTl 11 = true := by decide +kernel
theorem tl_12 : chkTl 12 = true := by decide +kernel
theorem tl_13 : chkTl 13 = true := by decide +kernel
theorem tl_14 : chkTl 14 = true := by decide +kernel
theorem tl_15 : chkTl 15 = true := by decide +kernel
theorem tl_16 : chkTl 16 = true := by decide +kernel
theorem tl_17 : chkTl 17 = true := by decide +kernel
theorem tl_18 : chkTl 18 = true := by decide +kernel
theorem tl_19 : chkTl 19 = true := by decide +kernel
theorem tl_20 : chkTl 20 = true := by decide +kernel
theorem tl_21 : chkTl 21 = true := by decide +kernel
theorem tl_22 : chkTl 22 = true := by decide +kernel
theorem tl_23 : chkTl 23 = true := by decide +kernel
theorem tl_24 : chkTl 24 = true := by decide +kernel
theorem tl_25 : chkTl 25 = true := by decide +kernel
theorem tl_26 : chkTl 26 = true := by decide +kernel

theorem chkTl_all : ∀ n < 27, chkTl n = true := by
  intro n hn
  match n, hn with
  | 0, _ => exact tl_0
  | 1, _ => exact tl_1
  | 2, _ => exact tl_2
  | 3, _ => exact tl_3
  | 4, _ => exact tl_4
  | 5, _ => exact tl_5
  | 6, _ => exact tl_6
  | 7, _ => exact tl_7
  | 8, _ => exact tl_8
  | 9, _ => exact tl_9
  | 10, _ => exact tl_10
  | 11, _ => exact tl_11
  | 12, _ => exact tl_12
  | 13, _ => exact tl_13
  | 14, _ => exact tl_14
  | 15, _ => exact tl_15
  | 16, _ => exact tl_16
  | 17, _ => exact tl_17
  | 18, _ => exact tl_18
  | 19, _ => exact tl_19
  | 20, _ => exact tl_20
  | 21, _ => exact tl_21
  | 22, _ => exact tl_22
  | 23, _ => exact tl_23
  | 24, _ => exact tl_24
  | 25, _ => exact tl_25
  | 26, _ => exact tl_26
  | n + 27, h => exact absurd h (by omega)

theorem tl_okE {n : Nat} (hn : n ≤ 26) : (nth tl [] n).all (fun t => okE t.1) = true := by
  have := chkTl_all n (by omega)
  unfold chkTl at this; rw [Bool.and_eq_true] at this; exact this.1

theorem tl_cov {n a b f : Nat} (hn : n ≤ 26) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) (h1 : n + a + b ≤ 30)
    (h2 : 2 * a + 2 * b + n ≤ 38 + f) (h3 : n ≤ 14 + (38 + f - (2 * a + 2 * b + n))) :
    ∃ t ∈ nth tl [] n, t.2.1 ≤ cE n a b f ∧ t.2.2 ≤ cI n a b f ∧
      covL (8 - a) (38 + f - (2 * a + 2 * b + n)) t.1 0 (min (8 - b) (38 + f - (2 * a + 2 * b + n)) + 1) = true := by
  have h := chkTl_all n (by omega)
  unfold chkTl at h; rw [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h.2 a (List.mem_range.2 (by omega))) b
    (List.mem_range.2 (by omega))) f (List.mem_range.2 (by rw [mn_eq]; omega))
  rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le h3] at h
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, mn_eq] at h
  obtain ⟨t, ht, a1, a2, a3⟩ := h
  exact ⟨t, ht, Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, a3⟩

end Chess.R5.T.Typ
