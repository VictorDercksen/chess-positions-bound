import ChessBound.CountBasic
import ChessBound.CountPeel
import ChessBound.CountEval
/-!
# Digits of packed numbers and truncation by masks
-/

namespace Chess.Count

/-- Digits of an explicit expansion. -/
theorem digits_lt (f : Nat → Nat) (B : Nat) (hf : ∀ j, f j < B) (n : Nat) :
    S (List.range n) (fun j => f j * B ^ j) < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_range_succ, Nat.pow_succ]
    have : f n * B ^ n + B ^ n ≤ B * B ^ n := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (hf n)
    rw [Nat.mul_comm (B ^ n) B]; omega

theorem digits_range (f : Nat → Nat) (B : Nat) (hf : ∀ j, f j < B) (n j : Nat) :
    S (List.range n) (fun j => f j * B ^ j) / B ^ j % B = if j < n then f j else 0 := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_range_succ]
    have hlt := digits_lt f B hf n
    by_cases h1 : j < n
    · have e : B ^ n = B ^ j * (B * B ^ (n - j - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [ite_eq_left (by omega : j < n + 1)]
      rw [ite_eq_left h1] at ih
      rw [← ih, e]
      rw [show f n * (B ^ j * (B * B ^ (n - j - 1))) = B ^ j * (B * (B ^ (n - j - 1) * f n)) by ac_rfl,
        Nat.add_mul_div_left _ _ (Nat.pow_pos hB), Nat.add_mul_mod_self_left]
    · by_cases h2 : j = n
      · subst h2
        rw [ite_eq_left (by omega), Nat.mul_comm (f j), Nat.add_mul_div_left _ _ (Nat.pow_pos hB),
          Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt (hf j)]
      · rw [ite_eq_right (by omega), Nat.div_eq_of_lt, Nat.zero_mod]
        have := digits_lt f B hf (n + 1)
        rw [S_range_succ] at this
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right hB (by omega))

/-- Numbers with equal digits are equal. -/
theorem eq_of_digits {B : Nat} (hB : 2 ≤ B) {x y : Nat} (h : ∀ j, x / B ^ j % B = y / B ^ j % B) :
    x = y := by
  have key : ∀ n x y : Nat, x ≤ n → (∀ j, x / B ^ j % B = y / B ^ j % B) → y ≤ n → x = y := by
    intro n
    induction n with
    | zero => intro x y hx _ hy; omega
    | succ n ih =>
      intro x y hx h hy
      have h0 := h 0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      have h1 : x / B = y / B := by
        apply ih
        · by_cases hx0 : x = 0
          · subst hx0; simp
          · have := Nat.div_lt_self (by omega : 0 < x) (by omega : 1 < B); omega
        · intro j
          have := h (j + 1)
          rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
        · by_cases hy0 : y = 0
          · subst hy0; simp
          · have := Nat.div_lt_self (by omega : 0 < y) (by omega : 1 < B); omega
      rw [← Nat.div_add_mod x B, ← Nat.div_add_mod y B, h0, h1]
  exact key (max x y) x y (Nat.le_max_left _ _) h (Nat.le_max_right _ _)

/-- A sum of weighted powers as an explicit expansion. -/
theorem S_group_digits {α : Type u} (l : List α) (w i : α → Nat) (B n : Nat)
    (hi : ∀ a ∈ l, i a < n ∨ w a = 0) :
    S l (fun a => w a * B ^ i a) =
      S (List.range n) (fun j => S l (fun a => if i a = j then w a else 0) * B ^ j) := by
  apply S_group l (List.range n) List.nodup_range i w (fun j => B ^ j)
  intro a ha
  rcases hi a ha with h | h
  · left; exact List.mem_range.2 h
  · right; rw [h, Nat.zero_mul]

/-- Mask with full digits at the positions `j < n` satisfying `keep`. -/
def maskS (β n : Nat) (keep : Nat → Bool) : Nat :=
  S (List.range n) fun j => (if keep j then 2 ^ β - 1 else 0) * (2 ^ β) ^ j

theorem land_mask {α : Type u} (l : List α) (w i : α → Nat) (β n : Nat) (keep : Nat → Bool)
    (hβ : 1 ≤ β) (hw : S l w < 2 ^ β) (hk : ∀ j, n ≤ j → keep j = false) :
    S l (fun a => w a * (2 ^ β) ^ i a) &&& maskS β n keep =
      S l (fun a => if keep (i a) then w a * (2 ^ β) ^ i a else 0) := by
  have hB : 2 ≤ 2 ^ β := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ β := Nat.pow_le_pow_right (by decide) hβ
  apply eq_of_digits hB
  intro j
  have e1 : (fun a => if keep (i a) = true then w a * (2 ^ β) ^ i a else 0) =
      fun a => (if keep (i a) = true then w a else 0) * (2 ^ β) ^ i a := by
    funext a; split <;> simp
  have hw' : S l (fun a => if keep (i a) = true then w a else 0) < 2 ^ β := by
    refine Nat.lt_of_le_of_lt (S_mono fun a _ => ?_) hw
    split <;> omega
  rw [e1, S_digit l _ i _ j hw', ← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow,
    Nat.pow_mul, S_digit l w i _ j hw]
  unfold maskS
  rw [digits_range (fun j => if keep j = true then 2 ^ β - 1 else 0) (2 ^ β) (by
    intro j; split <;> omega) n j]
  have hdl : S l (fun a => if i a = j then w a else 0) < 2 ^ β := by
    refine Nat.lt_of_le_of_lt (S_mono fun a _ => ?_) hw
    split <;> omega
  by_cases hj : keep j = true
  · have : j < n := by
      apply Classical.byContradiction; intro h
      rw [hk j (by omega)] at hj; cases hj
    rw [ite_eq_left this, ite_eq_left hj, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hdl]
    apply S_congr; intro a _
    by_cases h : i a = j
    · simp [h, hj]
    · simp [h]
  · have hj' : keep j = false := by simpa using hj
    simp only [hj', Bool.false_eq_true, ite_false, ite_self, Nat.and_zero]
    symm; apply S_eq_zero; intro a _
    by_cases h : i a = j
    · simp [h, hj']
    · simp [h]

/-- Total weight read off modulo `B - 1`. -/
theorem S_mod_pred {α : Type u} (l : List α) (w i : α → Nat) (B : Nat) (hB : 2 ≤ B)
    (hw : S l w < B - 1) : S l (fun a => w a * B ^ i a) % (B - 1) = S l w := by
  have hp : ∀ n, B ^ n % (B - 1) = 1 % (B - 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.one_mul]
      have : B = 1 + (B - 1) := by omega
      conv => lhs; rw [this]
      rw [Nat.add_sub_cancel_left, Nat.add_mod_right]
  have : S l (fun a => w a * B ^ i a) % (B - 1) = S l w % (B - 1) := by
    clear hw
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [S_cons, S_cons, Nat.add_mod, ih, Nat.mul_mod, hp, ← Nat.mul_mod, Nat.mul_one, ← Nat.add_mod]
  rw [this, Nat.mod_eq_of_lt hw]

end Chess.Count
