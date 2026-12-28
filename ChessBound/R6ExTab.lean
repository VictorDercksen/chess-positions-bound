import ChessBound.R6ExRec
/-!
# Exact constants, part 6: the table without classes at `M`'s king, forms for the kernel

`T0v_ok`: the number `T0v` is the packed table `T0` for `t` officers. `Uc_ok`: the check of an entry `u` of the table of `Kt`.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Sums over ranges -/

theorem S_one (n a : Nat) (f : Nat → Nat) : S (List.range n) (fun x => if a = x then f x else 0) = if a < n then f a else 0 := by
  rw [S_ite_eq (List.range n) List.nodup_range a f]; simp only [List.mem_range]

/-- Sum over `lo ≤ x < hi`. -/
noncomputable def rg (lo hi : Nat) (f : Nat → Nat) : Nat := Sr (List.range (Nat.sub hi lo)) fun j => f (Nat.add lo j)

theorem rg_eq {lo hi n : Nat} (h : hi ≤ n) (f : Nat → Nat) : rg lo hi f = S (List.range n) fun x => if lo ≤ x ∧ x < hi then f x else 0 := by
  unfold rg
  rw [Sr_eq]
  show S (List.range (hi - lo)) (fun j => f (lo + j)) = _
  by_cases hl : lo ≤ hi
  · have h1 := S_range_shift lo (n - lo) fun j => if j < hi - lo then f (lo + j) else 0
    rw [show lo + (n - lo) = n by omega] at h1
    have h2 : S (List.range n) (fun x => if lo ≤ x ∧ x < hi then f x else 0) =
        S (List.range n) fun F => if lo ≤ F then (fun j => if j < hi - lo then f (lo + j) else 0) (F - lo) else 0 := by
      apply S_congr; intro x _
      by_cases h3 : lo ≤ x
      · simp only [h3, true_and, ite_true]
        by_cases h4 : x < hi
        · rw [ite_eq_left h4, ite_eq_left (by omega), show lo + (x - lo) = x by omega]
        · rw [ite_eq_right h4, ite_eq_right (by omega)]
      · simp only [h3, false_and, ite_false]
    rw [h2, h1, S_ite_range (n - lo) (hi - lo) (by omega)]
  · rw [show hi - lo = 0 by omega]
    symm; apply S_eq_zero; intro x _; exact ite_eq_right (by omega)

theorem S_range_mul (a b : Nat) (f : Nat → Nat) : S (List.range (a * b)) f = S (List.range a) fun x => S (List.range b) fun y => f (b * x + y) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [S_range_succ, ← ih, Nat.succ_mul]
    have : ∀ c, S (List.range (a * b + c)) f = S (List.range (a * b)) f + S (List.range c) fun y => f (b * a + y) := by
      intro c
      induction c with
      | zero => simp
      | succ c ihc => rw [← Nat.add_assoc, S_range_succ, ihc, S_range_succ, Nat.add_assoc, Nat.mul_comm b a]
    exact this b

/-! ## The formula -/

section
variable (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)

/-- Class vectors with `u` officers and their positions. -/
def Iu (u : Nat) : List (Nat × Iv) := ((List.range 675).map fun k => (k, iv k)).filter fun x => Nat.beq x.2.s u

noncomputable def cnn (b : Bool) (x : Nat) : Nat := Bool.rec 0 x b

theorem cnn_eq {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) (x : Nat) : cnn b x = if p then x else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, h.2 hp]; rfl
  · rw [ite_eq_right hp]
    have : b = false := by cases b <;> simp_all
    rw [this]; rfl

/-- For one class vector: `b0, b1` of its men go to `D`. -/
noncomputable def PWi (i : Iv) (b0 b1 x0 x1 E : Nat) : Nat :=
  rg (Nat.sub b0 i.o0) (Nat.succ (mn b0 i.g)) fun r3 => rg (Nat.sub b1 i.o1) (Nat.succ (mn b1 i.h)) fun r4 =>
    Nat.mul (Nat.mul (chF i.o0 (Nat.sub b0 r3)) (Nat.mul (chF i.o1 (Nat.sub b1 r4)) (Nat.mul (chF i.g r3) (chF i.h r4))))
      (tb (Nat.sub i.o0 (Nat.sub b0 r3)) (Nat.sub i.o1 (Nat.sub b1 r4)) (Nat.sub i.g r3) (Nat.sub i.h r4) x0 x1 E)

noncomputable def PW (Il : List (Nat × Iv)) (b0 b1 x0 x1 E : Nat) : Nat :=
  Sr Il fun x => Nat.mul (PWi tb x.2 b0 b1 x0 x1 E) (Nat.pow Bx x.1)

/-- `pw u b0 b1 x0 x1 E` stands for `PW tb (Iu u) b0 b1 x0 x1 E`. -/
noncomputable def T0v (pw : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (t d0 d1 E : Nat) : Nat :=
  rg 0 (Nat.succ t) fun F0 => Nat.shiftLeft (rg (Nat.sub d0 F0) (mn (Nat.succ d0) 9) fun b0 => Sr (List.range (mn (Nat.succ d1) 13)) fun b1 =>
    rg 0 (mn 17 (Nat.sub (Nat.succ t) (Nat.add F0 (Nat.sub d1 b1)))) fun u =>
      Nat.mul (Nat.mul (chF F0 (Nat.sub d0 b0)) (chF (Nat.sub (Nat.sub t u) F0) (Nat.sub d1 b1)))
        (pw u b0 b1 (Nat.sub F0 (Nat.sub d0 b0)) (Nat.sub (Nat.sub (Nat.sub t u) F0) (Nat.sub d1 b1)) E)) (Nat.mul sh F0)

/-- Digit of `T0`. -/
def vT (t d0 d1 E p : Nat) : Nat :=
  if (iv (p % 675)).s + p / 675 ≤ t then T0 (wt tb) (il (iv (p % 675)) ++ fl (p / 675) (t - (iv (p % 675)).s - p / 675)) d0 d1 E else 0

def okIs : Bool := (List.range 675).all fun k => Nat.ble ((iv k).o0 + (iv k).g) 8 && (Nat.ble ((iv k).o1 + (iv k).h) 12 && (Nat.ble (iv k).s 16 &&
  (Nat.ble (iv k).o0 4 && (Nat.ble (iv k).o1 4 && (Nat.ble (iv k).g 4 && Nat.ble (iv k).h 8)))))

theorem mn_min (a b : Nat) : mn a b = min a b := mn_eq a b

theorem PWi_eq (i : Iv) (h0 : i.o0 ≤ 4) (h1 : i.o1 ≤ 4) (h2 : i.g ≤ 4) (h3 : i.h ≤ 8) (b0 b1 x0 x1 E : Nat) :
    PWi tb i b0 b1 x0 x1 E = S (List.range (i.o0 + 1)) fun r1 => S (List.range (i.o1 + 1)) fun r2 => S (List.range (i.g + 1)) fun r3 =>
      S (List.range (i.h + 1)) fun r4 => if r1 + r3 = b0 ∧ r2 + r4 = b1 then ch i.o0 r1 * (ch i.o1 r2 * (ch i.g r3 * ch i.h r4)) *
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) x0 x1 E else 0 := by
  unfold PWi
  simp only [mn_min]
  rw [rg_eq (n := i.g + 1) (by show min b0 i.g + 1 ≤ _; omega)]
  have sw : ∀ φ : Nat → Nat → Nat → Nat → Nat, (S (List.range (i.o0 + 1)) fun r1 => S (List.range (i.o1 + 1)) fun r2 => S (List.range (i.g + 1)) fun r3 =>
      S (List.range (i.h + 1)) fun r4 => φ r1 r2 r3 r4) = S (List.range (i.g + 1)) fun r3 => S (List.range (i.h + 1)) fun r4 =>
      S (List.range (i.o0 + 1)) fun r1 => S (List.range (i.o1 + 1)) fun r2 => φ r1 r2 r3 r4 := by
    intro φ
    rw [S_congr fun r1 _ => S_comm (List.range (i.o1 + 1)) (List.range (i.g + 1)) _, S_comm]
    apply S_congr; intro r3 _
    rw [S_congr fun r1 _ => S_comm (List.range (i.o1 + 1)) (List.range (i.h + 1)) _, S_comm]
  rw [sw]
  apply S_congr; intro r3 hr3
  rw [List.mem_range] at hr3
  rw [rg_eq (n := i.h + 1) (by show min b1 i.h + 1 ≤ _; omega)]
  have in1 : ∀ r4, (S (List.range (i.o0 + 1)) fun r1 => S (List.range (i.o1 + 1)) fun r2 => if r1 + r3 = b0 ∧ r2 + r4 = b1 then
        ch i.o0 r1 * (ch i.o1 r2 * (ch i.g r3 * ch i.h r4)) * tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) x0 x1 E else 0) =
      if r3 ≤ b0 ∧ b0 - r3 ≤ i.o0 then (if r4 ≤ b1 ∧ b1 - r4 ≤ i.o1 then
        ch i.o0 (b0 - r3) * (ch i.o1 (b1 - r4) * (ch i.g r3 * ch i.h r4)) * tb (i.o0 - (b0 - r3)) (i.o1 - (b1 - r4)) (i.g - r3) (i.h - r4) x0 x1 E
        else 0) else 0 := by
    intro r4
    have a : ∀ r1 r2, (if r1 + r3 = b0 ∧ r2 + r4 = b1 then ch i.o0 r1 * (ch i.o1 r2 * (ch i.g r3 * ch i.h r4)) *
          tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) x0 x1 E else 0) =
        if b1 - r4 = r2 then (if b0 - r3 = r1 then (if r3 ≤ b0 ∧ r4 ≤ b1 then ch i.o0 r1 * (ch i.o1 r2 * (ch i.g r3 * ch i.h r4)) *
          tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) x0 x1 E else 0) else 0) else 0 := by
      intro r1 r2
      by_cases h : r1 + r3 = b0 ∧ r2 + r4 = b1
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right h]
        split
        · split
          · rw [ite_eq_right (by omega)]
          · rfl
        · rfl
    simp only [a, S_one]
    have b : ∀ r1, (if b1 - r4 < i.o1 + 1 then (if b0 - r3 = r1 then (if r3 ≤ b0 ∧ r4 ≤ b1 then ch i.o0 r1 * (ch i.o1 (b1 - r4) * (ch i.g r3 * ch i.h r4)) *
          tb (i.o0 - r1) (i.o1 - (b1 - r4)) (i.g - r3) (i.h - r4) x0 x1 E else 0) else 0) else 0) =
        if b0 - r3 = r1 then (if b1 - r4 < i.o1 + 1 then (if r3 ≤ b0 ∧ r4 ≤ b1 then ch i.o0 r1 * (ch i.o1 (b1 - r4) * (ch i.g r3 * ch i.h r4)) *
          tb (i.o0 - r1) (i.o1 - (b1 - r4)) (i.g - r3) (i.h - r4) x0 x1 E else 0) else 0) else 0 := by
      intro r1; split <;> split <;> rfl
    simp only [b, S_one]
    by_cases h1 : r3 ≤ b0 ∧ b0 - r3 ≤ i.o0
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      by_cases h2 : r4 ≤ b1 ∧ b1 - r4 ≤ i.o1
      · rw [ite_eq_left (by omega), ite_eq_left ⟨h1.1, h2.1⟩, ite_eq_left h2]
      · rw [ite_eq_right h2]; split
        · rw [ite_eq_right (by omega)]
        · rfl
    · rw [ite_eq_right h1]; split
      · split
        · rw [ite_eq_right (by omega)]
        · rfl
      · rfl
  simp only [in1]
  have hb : ∀ n k, n ≤ 8 → chF n k = ch n k := fun n k h => chF_eq (by omega) k
  by_cases h1 : r3 ≤ b0 ∧ b0 - r3 ≤ i.o0
  · simp only [h1, and_self, ite_true]
    rw [ite_eq_left (by show b0 - i.o0 ≤ r3 ∧ r3 < min b0 i.g + 1; omega)]
    apply S_congr; intro r4 hr4
    rw [List.mem_range] at hr4
    by_cases h2 : r4 ≤ b1 ∧ b1 - r4 ≤ i.o1
    · rw [ite_eq_left (by show b1 - i.o1 ≤ r4 ∧ r4 < min b1 i.h + 1; omega), ite_eq_left h2, hb _ _ (by omega), hb _ _ (by omega), hb _ _ (by omega), hb _ _ h3]; rfl
    · rw [ite_eq_right (by show ¬ (b1 - i.o1 ≤ r4 ∧ r4 < min b1 i.h + 1); omega), ite_eq_right h2]
  · simp only [h1, ite_false, S_zero]
    exact ite_eq_right (by show ¬ (b0 - i.o0 ≤ r3 ∧ r3 < min b0 i.g + 1); omega)

theorem S_filter {α : Type} (l : List α) (q : α → Bool) (f : α → Nat) : S (l.filter q) f = S l fun a => if q a = true then f a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, S_cons, ← ih]
    cases q a <;> simp

theorem e80 (k F0 : Nat) : Bx ^ k * 2 ^ (sh * F0) = Bx ^ (675 * F0 + k) := by
  have h : ∀ B : Nat, B = 2 ^ 80 → B ^ k * 2 ^ (54000 * F0) = B ^ (675 * F0 + k) := by
    intro B hB
    rw [hB, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    exact congrArg (fun x => 2 ^ x) (by omega)
  exact h Bx Bx_eq

theorem sl_eq (a b : Nat) : Nat.shiftLeft a (Nat.mul sh b) = a * 2 ^ (sh * b) := Nat.shiftLeft_eq a _

theorem T0v_ok {pw : Nat → Nat → Nat → Nat → Nat → Nat → Nat} (ho : okIs = true) {t : Nat} (ht : t ≤ 26) (d0 d1 E : Nat)
    (hI : ∀ u < 17, ∀ b0 < 9, ∀ b1 < 13, ∀ x0 x1, pw u b0 b1 x0 x1 E = PW tb (Iu u) b0 b1 x0 x1 E) :
    T0v pw t d0 d1 E = Vs (vT tb t d0 d1 E) := by
  have hiv : ∀ k < 675, (iv k).o0 + (iv k).g ≤ 8 ∧ (iv k).o1 + (iv k).h ≤ 12 ∧ (iv k).s ≤ 16 ∧ (iv k).o0 ≤ 4 ∧ (iv k).o1 ≤ 4 ∧ (iv k).g ≤ 4 ∧ (iv k).h ≤ 8 := by
    intro k hk
    have := List.all_eq_true.1 ho k (List.mem_range.2 hk)
    simp only [Bool.and_eq_true] at this
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := this
    exact ⟨Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, Nat.le_of_ble_eq_true a3, Nat.le_of_ble_eq_true a4, Nat.le_of_ble_eq_true a5,
      Nat.le_of_ble_eq_true a6, Nat.le_of_ble_eq_true a7⟩
  -- the term of `F0`, `k`, `b0`, `b1` and the four numbers `r`
  let co : Nat → Nat → Nat → Nat → Nat → Nat → Nat := fun k r1 r2 r3 r4 _ => ch (iv k).o0 r1 * (ch (iv k).o1 r2 * (ch (iv k).g r3 * ch (iv k).h r4))
  let G : Nat → Nat → Nat → Nat → Nat → Nat → Nat := fun F0 k r1 r2 r3 r4 =>
    if (iv k).s + F0 ≤ t ∧ (r1 + r3 ≤ d0 ∧ d0 ≤ r1 + r3 + F0 ∧ r2 + r4 ≤ d1 ∧ d1 ≤ r2 + r4 + (t - (iv k).s - F0)) then
      ch F0 (d0 - (r1 + r3)) * ch (t - (iv k).s - F0) (d1 - (r2 + r4)) * (co k r1 r2 r3 r4 0 *
        tb ((iv k).o0 - r1) ((iv k).o1 - r2) ((iv k).g - r3) ((iv k).h - r4) (F0 - (d0 - (r1 + r3))) (t - (iv k).s - F0 - (d1 - (r2 + r4))) E) *
        Bx ^ (675 * F0 + k) else 0
  let RS : (Nat → Nat → Nat → Nat → Nat) → Nat → Nat := fun φ k => S (List.range ((iv k).o0 + 1)) fun r1 => S (List.range ((iv k).o1 + 1)) fun r2 =>
    S (List.range ((iv k).g + 1)) fun r3 => S (List.range ((iv k).h + 1)) fun r4 => φ r1 r2 r3 r4
  have R : Vs (vT tb t d0 d1 E) = S (List.range 27) fun F0 => S (List.range 675) fun k => RS (G F0 k) k := by
    unfold Vs
    rw [show PP = 27 * 675 from rfl, S_range_mul]
    apply S_congr; intro F0 _
    apply S_congr; intro k hk
    rw [List.mem_range] at hk
    unfold vT
    rw [show (675 * F0 + k) % 675 = k by omega, show (675 * F0 + k) / 675 = F0 by omega]
    by_cases h : (iv k).s + F0 ≤ t
    · rw [ite_eq_left h, T0_eq]
      simp only [RS, G, h, true_and, ← S_mul_right, ← S_mul_left]
      apply S_congr; intro r1 _
      apply S_congr; intro r2 _
      apply S_congr; intro r3 _
      apply S_congr; intro r4 _
      split
      · simp only [co]; generalize Bx ^ (675 * F0 + k) = Z; ac_rfl
      · simp only [Nat.mul_zero, Nat.zero_mul]
    · rw [ite_eq_right h, Nat.zero_mul]
      simp only [RS, G, h, false_and, ite_false, S_zero]
  have hb : ∀ n k, n ≤ 26 → chF n k = ch n k := fun n k h => chF_eq (by omega) k
  -- one term of the kernel's sum
  have K : ∀ b0 b1 F0 u, b0 < 9 → b1 < 13 → F0 < 27 → u < 17 → b0 ≤ d0 → b1 ≤ d1 → d0 - b0 ≤ F0 → u + F0 + (d1 - b1) ≤ t →
      Nat.mul (Nat.mul (chF F0 (Nat.sub d0 b0)) (chF (Nat.sub (Nat.sub t u) F0) (Nat.sub d1 b1)))
        (pw u b0 b1 (Nat.sub F0 (Nat.sub d0 b0)) (Nat.sub (Nat.sub (Nat.sub t u) F0) (Nat.sub d1 b1)) E) * 2 ^ (sh * F0) =
      S (List.range 675) fun k => if (iv k).s = u then RS (fun r1 r2 r3 r4 => if r1 + r3 = b0 then (if r2 + r4 = b1 then G F0 k r1 r2 r3 r4 else 0) else 0) k else 0 := by
    intro b0 b1 F0 u hb0 hb1 hF hu h1 h2 h3 h4
    show chF F0 (d0 - b0) * chF (t - u - F0) (d1 - b1) * pw u b0 b1 (F0 - (d0 - b0)) (t - u - F0 - (d1 - b1)) E * 2 ^ (sh * F0) = _
    rw [hb _ _ (by omega), hb _ _ (by omega), hI u hu b0 hb0 b1 hb1, Nat.mul_assoc]
    unfold PW Iu
    rw [Sr_eq, S_filter, S_map, ← S_mul_right, ← S_mul_left]
    apply S_congr; intro k hk
    rw [List.mem_range] at hk
    simp only [Nat.beq_eq]
    by_cases hs : (iv k).s = u
    · rw [ite_eq_left hs, ite_eq_left hs]
      obtain ⟨_, _, _, a4, a5, a6, a7⟩ := hiv k hk
      rw [PWi_eq tb _ a4 a5 a6 a7]
      rw [Nat.mul_eq, Nat.pow_eq, Nat.mul_assoc _ (Bx ^ k), e80 k F0]
      simp only [RS, ← S_mul_right, ← S_mul_left]
      apply S_congr; intro r1 _
      apply S_congr; intro r2 _
      apply S_congr; intro r3 _
      apply S_congr; intro r4 _
      by_cases e1 : r1 + r3 = b0
      · by_cases e2 : r2 + r4 = b1
        · rw [ite_eq_left ⟨e1, e2⟩, ite_eq_left e1, ite_eq_left e2]
          simp only [G, co]
          rw [hs, e1, e2, ite_eq_left (by omega)]
          generalize Bx ^ (675 * F0 + k) = Z
          ac_rfl
        · rw [ite_eq_right (fun h => e2 h.2), ite_eq_left e1, ite_eq_right e2, Nat.zero_mul, Nat.mul_zero]
      · rw [ite_eq_right (fun h => e1 h.1), ite_eq_right e1, Nat.zero_mul, Nat.mul_zero]
    · rw [ite_eq_right hs, ite_eq_right hs, Nat.zero_mul, Nat.mul_zero]
  -- the kernel's sum over full ranges
  have L : T0v pw t d0 d1 E = S (List.range 27) fun F0 => S (List.range 9) fun b0 => S (List.range 13) fun b1 => S (List.range 17) fun u =>
      if b0 ≤ d0 ∧ b1 ≤ d1 ∧ d0 - b0 ≤ F0 ∧ u + F0 + (d1 - b1) ≤ t then
        S (List.range 675) fun k => if (iv k).s = u then RS (fun r1 r2 r3 r4 => if r1 + r3 = b0 then (if r2 + r4 = b1 then G F0 k r1 r2 r3 r4 else 0) else 0) k else 0
      else 0 := by
    unfold T0v
    simp only [Nat.sub_eq, Nat.succ_eq_add_one, Nat.add_eq]
    rw [rg_eq (n := 27) (by show t + 1 ≤ 27; omega)]
    apply S_congr; intro F0 hF0
    rw [List.mem_range] at hF0
    by_cases q3 : F0 < t + 1
    · rw [ite_eq_left ⟨Nat.zero_le _, q3⟩, sl_eq, mn_min, rg_eq (n := 9) (Nat.min_le_right _ _), ← S_mul_right]
      apply S_congr; intro b0 hb0
      rw [List.mem_range] at hb0
      by_cases q0 : b0 ≤ d0 ∧ d0 - b0 ≤ F0
      · rw [ite_eq_left (show d0 - F0 ≤ b0 ∧ b0 < min (d0 + 1) 9 by omega)]
        rw [Sr_eq, mn_min, ← S_ite_range 13 (min (d1 + 1) 13) (Nat.min_le_right _ _), ← S_mul_right]
        apply S_congr; intro b1 hb1
        rw [List.mem_range] at hb1
        by_cases q1 : b1 ≤ d1
        · rw [ite_eq_left (show b1 < min (d1 + 1) 13 by omega), mn_min, rg_eq (n := 17) (Nat.min_le_left _ _), ← S_mul_right]
          apply S_congr; intro u hu
          rw [List.mem_range] at hu
          by_cases q4 : u + F0 + (d1 - b1) ≤ t
          · rw [ite_eq_left (show 0 ≤ u ∧ u < min 17 (t + 1 - (F0 + (d1 - b1))) by omega), ite_eq_left ⟨q0.1, q1, q0.2, q4⟩]
            exact K b0 b1 F0 u hb0 hb1 hF0 hu q0.1 q1 q0.2 q4
          · rw [ite_eq_right (show ¬ (0 ≤ u ∧ u < min 17 (t + 1 - (F0 + (d1 - b1)))) by omega), ite_eq_right (fun h => q4 h.2.2.2), Nat.zero_mul]
        · rw [ite_eq_right (show ¬ b1 < min (d1 + 1) 13 by omega), Nat.zero_mul]
          symm; apply S_eq_zero; intro u _; exact ite_eq_right fun h => q1 h.2.1
      · rw [ite_eq_right (show ¬ (d0 - F0 ≤ b0 ∧ b0 < min (d0 + 1) 9) by omega), Nat.zero_mul]
        symm; apply S_eq_zero; intro b1 _; apply S_eq_zero; intro u _; exact ite_eq_right fun h => q0 ⟨h.1, h.2.2.1⟩
    · rw [ite_eq_right (fun h => q3 h.2)]
      symm; apply S_eq_zero; intro b0 _; apply S_eq_zero; intro b1 _; apply S_eq_zero; intro u _; exact ite_eq_right (by omega)
  rw [L, R]
  -- the conditions are implied by those in `G`
  have M : ∀ b0 b1 F0 u, (if b0 ≤ d0 ∧ b1 ≤ d1 ∧ d0 - b0 ≤ F0 ∧ u + F0 + (d1 - b1) ≤ t then
        S (List.range 675) fun k => if (iv k).s = u then RS (fun r1 r2 r3 r4 => if r1 + r3 = b0 then (if r2 + r4 = b1 then G F0 k r1 r2 r3 r4 else 0) else 0) k else 0
      else 0) = S (List.range 675) fun k => RS (fun r1 r2 r3 r4 => if (iv k).s = u then (if r2 + r4 = b1 then (if r1 + r3 = b0 then G F0 k r1 r2 r3 r4 else 0) else 0) else 0) k := by
    intro b0 b1 F0 u
    by_cases h : b0 ≤ d0 ∧ b1 ≤ d1 ∧ d0 - b0 ≤ F0 ∧ u + F0 + (d1 - b1) ≤ t
    · rw [ite_eq_left h]
      apply S_congr; intro k _
      by_cases hs : (iv k).s = u
      · simp only [hs, ite_true, RS]
        apply S_congr; intro r1 _
        apply S_congr; intro r2 _
        apply S_congr; intro r3 _
        apply S_congr; intro r4 _
        split <;> split <;> rfl
      · simp only [hs, ite_false, RS, S_zero]
    · rw [ite_eq_right h]
      symm
      apply S_eq_zero; intro k _
      simp only [RS]
      apply S_eq_zero; intro r1 _
      apply S_eq_zero; intro r2 _
      apply S_eq_zero; intro r3 _
      apply S_eq_zero; intro r4 _
      split
      · split
        · split
          · simp only [G]; apply ite_eq_right; omega
          · rfl
        · rfl
      · rfl
  simp only [M]
  -- order of the sums
  apply S_congr; intro F0 _
  have sw : ∀ (n : Nat) (φ : Nat → Nat → Nat), (S (List.range n) fun x => S (List.range 675) fun k => φ x k) = S (List.range 675) fun k => S (List.range n) fun x => φ x k :=
    fun n φ => S_comm _ _ _
  simp only [sw]
  apply S_congr; intro k hk
  rw [List.mem_range] at hk
  obtain ⟨a1, a2, a3, _⟩ := hiv k hk
  simp only [RS]
  have sr : ∀ (n m : Nat) (φ : Nat → Nat → Nat), (S (List.range n) fun x => S (List.range m) fun r => φ x r) = S (List.range m) fun r => S (List.range n) fun x => φ x r :=
    fun n m φ => S_comm _ _ _
  have mv : ∀ (n : Nat) (φ : Nat → Nat → Nat → Nat → Nat → Nat), (S (List.range n) fun x => S (List.range ((iv k).o0 + 1)) fun r1 => S (List.range ((iv k).o1 + 1)) fun r2 =>
      S (List.range ((iv k).g + 1)) fun r3 => S (List.range ((iv k).h + 1)) fun r4 => φ x r1 r2 r3 r4) =
      S (List.range ((iv k).o0 + 1)) fun r1 => S (List.range ((iv k).o1 + 1)) fun r2 =>
      S (List.range ((iv k).g + 1)) fun r3 => S (List.range ((iv k).h + 1)) fun r4 => S (List.range n) fun x => φ x r1 r2 r3 r4 := by
    intro n φ
    rw [sr]; apply S_congr; intro r1 _
    rw [sr]; apply S_congr; intro r2 _
    rw [sr]; apply S_congr; intro r3 _
    rw [sr]
  simp only [mv]
  apply S_congr; intro r1 h1
  apply S_congr; intro r2 h2
  apply S_congr; intro r3 h3
  apply S_congr; intro r4 h4
  rw [List.mem_range] at h1 h2 h3 h4
  have g1 : (iv k).s < 17 := by omega
  have g2 : r2 + r4 < 13 := by omega
  have g3 : r1 + r3 < 9 := by omega
  simp only [S_one, g1, g2, g3, ite_true]

end

end Chess.R5.T.Ex
