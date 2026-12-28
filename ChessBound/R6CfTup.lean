import ChessBound.R6TabChk
import ChessBound.R6CfList
import ChessBound.R6IfaceE
/-!
# Colour-free table for the new constants: every condition is covered by an entry of `tlX` or `tlE`
-/

namespace Chess.R5.T.Typ.Cf
open Count Typ
set_option maxRecDepth 100000

/-- The constant is an exact one. -/
def exB (n a b f : Nat) : Bool := Nat.ble 19 n && Nat.ble (min (38 + f - (2 * a + 2 * b + n)) (16 - a - b) + 12) n

noncomputable def cE (n a b f : Nat) : Nat := nth (nth (nth (nth R6.cXE [] n) [] a) [] b) 0 f
noncomputable def cI (n a b f : Nat) : Nat := nth (nth (nth (nth R6.cXI [] n) [] a) [] b) 0 f

theorem c6_eq (td n a b f : Nat) : R6.c6N td n a b f = if td < 3 then cE n a b f else cI n a b f := by
  unfold R6.c6N cE cI
  simp only [nth_getD]
  split <;> rfl

abbrev TL := List (List (List Nat × Nat × Nat))

noncomputable def chkTl (tl : TL) (ex : Bool) (n : Nat) : Bool :=
  (nth tl [] n).all (fun t => okE t.1) && (List.range 9).all fun a => (List.range 9).all fun b => (List.range (mn a b + 1)).all fun f =>
    !(Nat.ble (n + a + b) 30 && (Nat.ble (2 * a + 2 * b + n) (38 + f) && (Nat.ble n (14 + (38 + f - (2 * a + 2 * b + n))) && (Nat.ble (n + a + b) 30 && exB n a b f == ex)))) ||
    (nth tl [] n).any fun t => Nat.ble t.2.1 (cE n a b f) && (Nat.ble t.2.2 (cI n a b f) &&
      covL (8 - a) (38 + f - (2 * a + 2 * b + n)) t.1 0 (mn (8 - b) (38 + f - (2 * a + 2 * b + n)) + 1))

set_option Elab.async false
theorem tlX_0 : chkTl tlX false 0 = true := by decide +kernel
theorem tlX_1 : chkTl tlX false 1 = true := by decide +kernel
theorem tlX_2 : chkTl tlX false 2 = true := by decide +kernel
theorem tlX_3 : chkTl tlX false 3 = true := by decide +kernel
theorem tlX_4 : chkTl tlX false 4 = true := by decide +kernel
theorem tlX_5 : chkTl tlX false 5 = true := by decide +kernel
theorem tlX_6 : chkTl tlX false 6 = true := by decide +kernel
theorem tlX_7 : chkTl tlX false 7 = true := by decide +kernel
theorem tlX_8 : chkTl tlX false 8 = true := by decide +kernel
theorem tlX_9 : chkTl tlX false 9 = true := by decide +kernel
theorem tlX_10 : chkTl tlX false 10 = true := by decide +kernel
theorem tlX_11 : chkTl tlX false 11 = true := by decide +kernel
theorem tlX_12 : chkTl tlX false 12 = true := by decide +kernel
theorem tlX_13 : chkTl tlX false 13 = true := by decide +kernel
theorem tlX_14 : chkTl tlX false 14 = true := by decide +kernel
theorem tlX_15 : chkTl tlX false 15 = true := by decide +kernel
theorem tlX_16 : chkTl tlX false 16 = true := by decide +kernel
theorem tlX_17 : chkTl tlX false 17 = true := by decide +kernel
theorem tlX_18 : chkTl tlX false 18 = true := by decide +kernel
theorem tlX_19 : chkTl tlX false 19 = true := by decide +kernel
theorem tlX_20 : chkTl tlX false 20 = true := by decide +kernel
theorem tlX_21 : chkTl tlX false 21 = true := by decide +kernel
theorem tlX_22 : chkTl tlX false 22 = true := by decide +kernel
theorem tlX_23 : chkTl tlX false 23 = true := by decide +kernel
theorem tlX_24 : chkTl tlX false 24 = true := by decide +kernel
theorem tlX_25 : chkTl tlX false 25 = true := by decide +kernel
theorem tlX_26 : chkTl tlX false 26 = true := by decide +kernel

theorem tlX_all : ∀ n < 27, chkTl tlX false n = true := by
  intro n hn
  match n, hn with
  | 0, _ => exact tlX_0
  | 1, _ => exact tlX_1
  | 2, _ => exact tlX_2
  | 3, _ => exact tlX_3
  | 4, _ => exact tlX_4
  | 5, _ => exact tlX_5
  | 6, _ => exact tlX_6
  | 7, _ => exact tlX_7
  | 8, _ => exact tlX_8
  | 9, _ => exact tlX_9
  | 10, _ => exact tlX_10
  | 11, _ => exact tlX_11
  | 12, _ => exact tlX_12
  | 13, _ => exact tlX_13
  | 14, _ => exact tlX_14
  | 15, _ => exact tlX_15
  | 16, _ => exact tlX_16
  | 17, _ => exact tlX_17
  | 18, _ => exact tlX_18
  | 19, _ => exact tlX_19
  | 20, _ => exact tlX_20
  | 21, _ => exact tlX_21
  | 22, _ => exact tlX_22
  | 23, _ => exact tlX_23
  | 24, _ => exact tlX_24
  | 25, _ => exact tlX_25
  | 26, _ => exact tlX_26
  | n + 27, h => exact absurd h (by omega)

theorem tlE_0 : chkTl tlE true 0 = true := by decide +kernel
theorem tlE_1 : chkTl tlE true 1 = true := by decide +kernel
theorem tlE_2 : chkTl tlE true 2 = true := by decide +kernel
theorem tlE_3 : chkTl tlE true 3 = true := by decide +kernel
theorem tlE_4 : chkTl tlE true 4 = true := by decide +kernel
theorem tlE_5 : chkTl tlE true 5 = true := by decide +kernel
theorem tlE_6 : chkTl tlE true 6 = true := by decide +kernel
theorem tlE_7 : chkTl tlE true 7 = true := by decide +kernel
theorem tlE_8 : chkTl tlE true 8 = true := by decide +kernel
theorem tlE_9 : chkTl tlE true 9 = true := by decide +kernel
theorem tlE_10 : chkTl tlE true 10 = true := by decide +kernel
theorem tlE_11 : chkTl tlE true 11 = true := by decide +kernel
theorem tlE_12 : chkTl tlE true 12 = true := by decide +kernel
theorem tlE_13 : chkTl tlE true 13 = true := by decide +kernel
theorem tlE_14 : chkTl tlE true 14 = true := by decide +kernel
theorem tlE_15 : chkTl tlE true 15 = true := by decide +kernel
theorem tlE_16 : chkTl tlE true 16 = true := by decide +kernel
theorem tlE_17 : chkTl tlE true 17 = true := by decide +kernel
theorem tlE_18 : chkTl tlE true 18 = true := by decide +kernel
theorem tlE_19 : chkTl tlE true 19 = true := by decide +kernel
theorem tlE_20 : chkTl tlE true 20 = true := by decide +kernel
theorem tlE_21 : chkTl tlE true 21 = true := by decide +kernel
theorem tlE_22 : chkTl tlE true 22 = true := by decide +kernel
theorem tlE_23 : chkTl tlE true 23 = true := by decide +kernel
theorem tlE_24 : chkTl tlE true 24 = true := by decide +kernel
theorem tlE_25 : chkTl tlE true 25 = true := by decide +kernel
theorem tlE_26 : chkTl tlE true 26 = true := by decide +kernel

theorem tlE_all : ∀ n < 27, chkTl tlE true n = true := by
  intro n hn
  match n, hn with
  | 0, _ => exact tlE_0
  | 1, _ => exact tlE_1
  | 2, _ => exact tlE_2
  | 3, _ => exact tlE_3
  | 4, _ => exact tlE_4
  | 5, _ => exact tlE_5
  | 6, _ => exact tlE_6
  | 7, _ => exact tlE_7
  | 8, _ => exact tlE_8
  | 9, _ => exact tlE_9
  | 10, _ => exact tlE_10
  | 11, _ => exact tlE_11
  | 12, _ => exact tlE_12
  | 13, _ => exact tlE_13
  | 14, _ => exact tlE_14
  | 15, _ => exact tlE_15
  | 16, _ => exact tlE_16
  | 17, _ => exact tlE_17
  | 18, _ => exact tlE_18
  | 19, _ => exact tlE_19
  | 20, _ => exact tlE_20
  | 21, _ => exact tlE_21
  | 22, _ => exact tlE_22
  | 23, _ => exact tlE_23
  | 24, _ => exact tlE_24
  | 25, _ => exact tlE_25
  | 26, _ => exact tlE_26
  | n + 27, h => exact absurd h (by omega)

theorem tl_okE {tl : TL} {ex : Bool} {n : Nat} (h : chkTl tl ex n = true) : (nth tl [] n).all (fun t => okE t.1) = true := by
  unfold chkTl at h; rw [Bool.and_eq_true] at h; exact h.1

theorem tl_cov {tl : TL} {ex : Bool} {n a b f : Nat} (h : chkTl tl ex n = true) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) (h1 : n + a + b ≤ 30)
    (h2 : 2 * a + 2 * b + n ≤ 38 + f) (h3 : n ≤ 14 + (38 + f - (2 * a + 2 * b + n))) (h4 : exB n a b f = ex) :
    ∃ t ∈ nth tl [] n, t.2.1 ≤ cE n a b f ∧ t.2.2 ≤ cI n a b f ∧
      covL (8 - a) (38 + f - (2 * a + 2 * b + n)) t.1 0 (min (8 - b) (38 + f - (2 * a + 2 * b + n)) + 1) = true := by
  unfold chkTl at h; rw [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h.2 a (List.mem_range.2 (by omega))) b
    (List.mem_range.2 (by omega))) f (List.mem_range.2 (by rw [mn_eq]; omega))
  rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le h3, h4] at h
  simp only [BEq.rfl, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, mn_eq] at h
  obtain ⟨t, ht, a1, a2, a3⟩ := h
  exact ⟨t, ht, Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, a3⟩

end Chess.R5.T.Typ.Cf
