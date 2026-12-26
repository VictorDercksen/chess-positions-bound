import ChessBound.R5TableSum
import ChessBound.R5TableData
import ChessBound.R5Const
/-!
# Table of constants, part 4: the check for the kernel

`chkV m v` compares, for the class vector `v` at `D`'s king and `m` other officers, all class vectors at `M`'s king and all
material conditions with the constants `cT`. `PDt` is a table of auxiliary numbers, `PDok` its specification.
-/

namespace Chess.R5.T
open Count

set_option exponentiation.threshold 1000000

/-! ## Lists by recursors -/

noncomputable def nth {α : Type} (l : List α) (d : α) : Nat → α :=
  List.rec (fun _ => d) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l

noncomputable def Sr {α : Type} (l : List α) (f : α → Nat) : Nat := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l

/-- Scalar product; terms with first factor zero are skipped. -/
noncomputable def dot (a : List Nat) : List Nat → Nat :=
  List.rec (fun _ => 0) (fun x _ ih b => List.rec 0 (fun y ys _ => Nat.rec (ih ys) (fun _ _ => Nat.add (Nat.mul x y) (ih ys)) x) b) a

noncomputable def cnd1 (c : Bool) (x : Nat) : Nat := Bool.rec 0 x c

/-- Sum over the members with `p`. -/
noncomputable def SrIf {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) : Nat :=
  List.rec 0 (fun a _ ih => Bool.rec ih (Nat.add (f a) ih) (p a)) l

theorem SrIf_eq {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) : SrIf l p f = S l fun a => if p a = true then f a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [S_cons, ← ih]
    show (Bool.rec (SrIf l p f) (f a + SrIf l p f) (p a) : Nat) = _
    cases p a <;> simp

@[simp] theorem nth_nil {α : Type} (d : α) (i : Nat) : nth [] d i = d := rfl
@[simp] theorem nth_zero {α : Type} (a : α) (l : List α) (d : α) : nth (a :: l) d 0 = a := rfl
@[simp] theorem nth_succ {α : Type} (a : α) (l : List α) (d : α) (i : Nat) : nth (a :: l) d (i + 1) = nth l d i := rfl

theorem nth_len {α : Type} (l : List α) (d : α) (i : Nat) (h : l.length ≤ i) : nth l d i = d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i => rw [nth_succ]; exact ih i (by simpa using h)

theorem nth_getD {α : Type} (l : List α) (d : α) (i : Nat) : nth l d i = l.getD i d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => rw [nth_succ, ih]; simp

theorem nth_map {α : Type} (n i : Nat) (h : i < n) (f : Nat → α) (d : α) : nth ((List.range n).map f) d i = f i := by
  rw [nth_getD]; exact getD_map_range n i 0 h f d

theorem nth_map0 (n i : Nat) (f : Nat → Nat) : nth ((List.range n).map f) 0 i = if i < n then f i else 0 := by
  by_cases h : i < n
  · rw [ite_eq_left h, nth_map n i h]
  · rw [ite_eq_right h, nth_len _ _ _ (by simpa using h)]

theorem Sr_eq {α : Type} (l : List α) (f : α → Nat) : Sr l f = S l f := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a + Sr l f = _; rw [ih]; rfl

theorem dot_cons (x y : Nat) (a b : List Nat) : dot (x :: a) (y :: b) = x * y + dot a b := by
  cases x with
  | zero => show dot a b = _; omega
  | succ x => rfl

theorem dot_eq (a b : List Nat) (K : Nat) (h : a.length ≤ K) : dot a b = S (List.range K) fun i => nth a 0 i * nth b 0 i := by
  induction a generalizing b K with
  | nil => symm; simp only [nth_nil, Nat.zero_mul, S_zero]; rfl
  | cons x a ih =>
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at h; omega⟩
    cases b with
    | nil => symm; simp only [nth_nil, Nat.mul_zero, S_zero]; rfl
    | cons y b =>
      rw [dot_cons, S_range_succ', ih b K (by simpa using h)]
      simp only [nth_zero, nth_succ]
      try omega

theorem cnd1_eq (p : Prop) [Decidable p] (c : Bool) (h : c = true ↔ p) (x : Nat) : cnd1 c x = if p then x else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, h.2 hp]; rfl
  · rw [ite_eq_right hp]
    have : c = false := by cases c <;> simp_all
    rw [this]; rfl

theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

/-! ## The bounds for one side -/

def Zb : Nat := 2 ^ 48

noncomputable def cf (F k E : Nat) : Nat := if F < 16 ∧ E < 9 then nth cmP 0 k / Zb ^ (16 * E + F) % Zb else 0
noncomputable def wf (F k e : Nat) : Nat := nth wdP 0 F / (2 ^ 32) ^ (9 * k + e) % 2 ^ 32

/-- The digits of `cmP` are small. -/
noncomputable def chkCm : Bool :=
  Nat.ble cmP.length 225 && cmP.all fun x => Nat.blt x (Zb ^ 144) && (List.range 144).all fun d => Nat.blt (x / Zb ^ d % Zb) (2 ^ 32)

theorem cf_16 (F k E : Nat) (h : 16 ≤ F) : cf F k E = 0 := by unfold cf; exact ite_eq_right (by omega)

theorem wf_lt (F k E : Nat) : wf F k E < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem wf_16 (hl : wdP.length = 16) (F k E : Nat) (h : 16 ≤ F) : wf F k E = 0 := by
  unfold wf; rw [nth_len _ _ _ (by omega)]; simp

theorem nth_mem {α : Type} (l : List α) (d : α) (i : Nat) : nth l d i ∈ l ∨ nth l d i = d := by
  induction l generalizing i with
  | nil => exact .inr rfl
  | cons a l ih =>
    cases i with
    | zero => exact .inl List.mem_cons_self
    | succ i => rcases ih i with h | h
                · exact .inl (List.mem_cons_of_mem _ h)
                · exact .inr h

theorem cmP_ok (h : chkCm = true) (k : Nat) :
    nth cmP 0 k < Zb ^ 144 ∧ ∀ d < 144, nth cmP 0 k / Zb ^ d % Zb < 2 ^ 32 := by
  unfold chkCm at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  rcases nth_mem cmP 0 k with h1 | h1
  · have := h.2 _ h1
    rw [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at this
    exact ⟨this.1, fun d hd => by have := this.2 d (List.mem_range.2 hd); rwa [Nat.blt_eq] at this⟩
  · rw [h1]
    exact ⟨Nat.pow_pos (by decide), fun d _ => by simp⟩

theorem cf_lt (h : chkCm = true) (F k E : Nat) : cf F k E < 2 ^ 32 := by
  unfold cf
  split
  · exact (cmP_ok h k).2 _ (by omega)
  · decide

theorem num_digits (B : Nat) (n x : Nat) (h : x < B ^ n) :
    x = S (List.range n) fun d => x / B ^ d % B * B ^ d := by
  have : ∀ n, S (List.range n) (fun d => x / B ^ d % B * B ^ d) = x % B ^ n := by
    intro n
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [S_range_succ, ih, Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (B ^ n)]
  rw [this, Nat.mod_eq_of_lt h]

/-- Letters of `M`, `s` of the men with a class at `D`'s king go to `D`, packed. -/
noncomputable def pkM (v s : Nat) : Nat := Sr (ent (tri v)) fun y => cnd1 (Nat.beq y.2.2 s) (Nat.mul y.1 (nth cmP 0 (ix y.2.1)))

/-- The digits of `x` in base `Zb`, without zeros at the end. -/
noncomputable def dgs (n : Nat) : Nat → List Nat :=
  Nat.rec (fun _ => []) (fun _ ih x => Nat.rec [] (fun _ _ => Nat.mod x Zb :: ih (Nat.div x Zb)) x) n

theorem dgs_ok (n x : Nat) : (dgs n x).length ≤ n ∧ ∀ i < n, nth (dgs n x) 0 i = x / Zb ^ i % Zb := by
  induction n generalizing x with
  | zero => exact ⟨Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    cases x with
    | zero => exact ⟨Nat.zero_le _, fun i _ => by
      show nth [] 0 i = _; simp⟩
    | succ x =>
      have e : dgs (n + 1) (x + 1) = (x + 1) % Zb :: dgs n ((x + 1) / Zb) := rfl
      rw [e]
      refine ⟨by have := (ih ((x + 1) / Zb)).1; simp; omega, fun i hi => ?_⟩
      cases i with
      | zero => simp
      | succ i => rw [nth_succ, (ih _).2 i (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm Zb]

def Zb16 : Nat := Zb ^ 16

noncomputable def PMl (v s E : Nat) : List Nat := dgs 16 (Nat.mod (Nat.div (pkM v s) (Nat.pow Zb16 E)) Zb16)

theorem PMl_dig (v s E F : Nat) (hF : F < 16) : nth (PMl v s E) 0 F = pkM v s / Zb ^ (16 * E + F) % Zb := by
  unfold PMl
  rw [(dgs_ok 16 _).2 F hF]
  show pkM v s / (Zb ^ 16) ^ E % Zb ^ 16 / Zb ^ F % Zb = _
  rw [← Nat.pow_mul]
  generalize pkM v s = x
  have h1 : (16 : Nat) = F + (1 + (15 - F)) := by omega
  rw [Nat.pow_add Zb (16 * E) F, ← Nat.div_div_eq_div_mul]
  generalize x / Zb ^ (16 * E) = y
  rw [show Zb ^ 16 = Zb ^ F * (Zb * Zb ^ (15 - F)) by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem PMl_ok (h : chkCm = true) {v s E F : Nat} (hv : v < 225) (hE : E < 9) (hF : F < 16) :
    nth (PMl v s E) 0 F = PM cf (tri v) s F E := by
  rw [PMl_dig v s E F hF]
  have e1 : pkM v s = S (List.range 144) fun d =>
      (S (ent (tri v)) fun y => if y.2.2 = s then y.1 * (nth cmP 0 (ix y.2.1) / Zb ^ d % Zb) else 0) * Zb ^ d := by
    unfold pkM
    rw [Sr_eq]
    simp only [← S_mul_right]
    rw [S_comm]
    apply S_congr; intro y _
    rw [cnd1_eq _ _ (beq_iff y.2.2 s)]
    by_cases h1 : y.2.2 = s
    · simp only [ite_eq_left h1]
      show y.1 * _ = _
      simp only [Nat.mul_assoc]
      rw [S_mul_left, ← num_digits Zb 144 _ (cmP_ok h _).1]
    · simp only [ite_eq_right h1, Nat.zero_mul, S_zero]
  have e2 : pkM v s = S (List.range 144) fun d => (if d < 144 then
      (S (ent (tri v)) fun y => if y.2.2 = s then y.1 * (nth cmP 0 (ix y.2.1) / Zb ^ d % Zb) else 0) else 0) * Zb ^ d := by
    rw [e1]; apply S_congr; intro d hd; rw [ite_eq_left (List.mem_range.1 hd)]
  rw [e2, digits_range _ Zb, ite_eq_left (by omega), ite_eq_left (by omega)]
  · unfold PM
    apply S_congr; intro y _
    unfold cf
    simp only [ite_eq_left (show F < 16 ∧ E < 9 from ⟨hF, hE⟩)]
  · intro d
    split
    · rename_i hd
      have h1 : (S (ent (tri v)) fun y => if y.2.2 = s then y.1 * (nth cmP 0 (ix y.2.1) / Zb ^ d % Zb) else 0) ≤
          S (ent (tri v)) fun y => y.1 * (2 ^ 32 - 1) := by
        apply S_mono; intro y _
        split
        · apply Nat.mul_le_mul_left
          have := (cmP_ok h (ix y.2.1)).2 d hd; omega
        · exact Nat.zero_le _
      rw [S_mul_right] at h1
      have h2 := Nat.le_trans (S_ent_w (tri v)) (Nat.pow_le_pow_right (n := 2) (by decide) (sz_le v hv))
      have h3 := Nat.mul_le_mul_right (2 ^ 32 - 1) h2
      exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h3) (by decide)
    · decide

/-! ## The part of `D` -/

noncomputable def wdB (F k : Nat) : Nat := Sr (List.range 9) fun e => Nat.mul (wf F k e) (CC ^ e)

def vsl (u : Nat) : List Nat := (List.range 225).filter fun v => Nat.beq (sz v) u

/-- Vectors with `u` classes, `r` of the men go to `M`, `F` men of `D` without a class. -/
noncomputable def PD (u r F : Nat) : Nat := Sr (vsl u) fun v =>
  Nat.mul (Nat.mul (lamD v) (B ^ v)) (SrIf (ent (tri v)) (fun y => Nat.beq y.2.2 r) fun y => Nat.mul y.1 (wdB F (ix y.2.1)))

/-- Specification of the table of auxiliary numbers. -/
def PDok (T : List (List (List Nat))) : Prop := ∀ g u r, g < 32 → u < 17 → r < 17 →
  nth (nth (nth T [] g) [] u) 0 r = if u ≤ g + r ∧ g + r - u < 16 then PD u r (g + r - u) else 0

noncomputable def chkPD (T : List (List (List Nat))) (F u : Nat) : Bool :=
  (List.range (u + 1)).all fun r => Nat.beq (nth (nth (nth T [] (F + u - r)) [] u) 0 r) (PD u r F)

noncomputable def chkPD0 (T : List (List (List Nat))) : Bool :=
  (List.range 32).all fun g => (List.range 17).all fun u => (List.range 17).all fun r =>
    (Nat.ble r u && Nat.ble u (g + r) && Nat.blt (g + r - u) 16) || Nat.beq (nth (nth (nth T [] g) [] u) 0 r) 0

theorem PD_eq (u r F : Nat) : PD u r F = S (vsl u) fun v => S (ent (tri v)) fun y =>
    if y.2.2 = r then lamD v * y.1 * wdB F (ix y.2.1) * B ^ v else 0 := by
  unfold PD
  rw [Sr_eq]
  apply S_congr; intro v _
  rw [SrIf_eq]
  show lamD v * B ^ v * _ = _
  rw [← S_mul_left]
  apply S_congr; intro y _
  simp only [beq_iff]
  split
  · show _ * (y.1 * _) = _; ac_rfl
  · rfl

theorem PD_big {u r F : Nat} (h : u < r) : PD u r F = 0 := by
  rw [PD_eq]
  apply S_eq_zero; intro v hv
  apply S_eq_zero; intro y hy
  apply ite_eq_right
  have h1 := (ent_mem hy).1
  have h2 := (List.mem_filter.1 hv).2
  rw [beq_iff] at h2
  unfold sz at h2; omega

theorem PDok_of {T : List (List (List Nat))} (h0 : chkPD0 T = true) (h : ∀ F < 16, ∀ u < 17, chkPD T F u = true) : PDok T := by
  intro g u r hg hu hr
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h0 g (List.mem_range.2 hg)) u (List.mem_range.2 hu)) r (List.mem_range.2 hr)
  rw [Bool.or_eq_true, beq_iff] at h1
  by_cases hc : u ≤ g + r ∧ g + r - u < 16
  · rw [ite_eq_left hc]
    by_cases hru : r ≤ u
    · have h2 := List.all_eq_true.1 (h (g + r - u) hc.2 u hu) r (List.mem_range.2 (by omega))
      rw [beq_iff, show g + r - u + u - r = g by omega] at h2
      exact h2
    · rw [PD_big (by omega)]
      rcases h1 with h1 | h1
      · simp only [Bool.and_eq_true] at h1
        exact absurd (Nat.le_of_ble_eq_true h1.1.1) hru
      · exact h1
  · rw [ite_eq_right hc]
    rcases h1 with h1 | h1
    · simp only [Bool.and_eq_true] at h1
      have a1 := Nat.le_of_ble_eq_true h1.1.2
      have a2 := h1.2
      rw [Nat.blt_eq] at a2
      exact absurd ⟨a1, a2⟩ hc
    · exact h1

section
variable (T : List (List (List Nat)))

/-- Binomial coefficients: for `u` classes and `r` of these men on the side of `M`. -/
noncomputable def blF (m F : Nat) : List (List Nat) :=
  (List.range (min m 16 + 1)).map fun u => (List.range (F + 1)).map fun r => chF (m - u) (F - r)

noncomputable def Xt (m F s : Nat) : Nat :=
  Bool.rec 0 (Sr (List.range (min m 16 + 1)) fun u => dot (nth (blF m F) [] u) (nth (nth T [] (s + m - F)) [] u)) (Nat.ble F (s + m))

theorem Xn_eq (m F s : Nat) : Xn wf m F s = S (List.range (min m 16 + 1)) fun u => S (List.range 17) fun r =>
    if r ≤ F then ch (m - u) (F - r) * PD u r (s + (m - u - (F - r))) else 0 := by
  have h1 : Xn wf m F s = S (List.range 225) fun v => S (ent (tri v)) fun y =>
      if sz v ≤ m then (if y.2.2 ≤ F then ch (m - sz v) (F - y.2.2) *
        (lamD v * y.1 * wdB (s + (m - sz v - (F - y.2.2))) (ix y.2.1) * B ^ v) else 0) else 0 := by
    unfold Xn dX XV
    simp only [← S_mul_right]
    rw [S_comm]
    apply S_congr; intro v _
    by_cases hv : sz v ≤ m
    · simp only [ite_eq_left hv]
      simp only [← S_mul_left, ← S_mul_right]
      rw [S_comm]
      apply S_congr; intro y _
      by_cases hy : y.2.2 ≤ F
      · simp only [ite_eq_left hy]
        unfold wdB
        rw [Sr_eq]
        rw [← S_mul_left, ← S_mul_right, ← S_mul_left]
        apply S_congr; intro e _
        simp only [Nat.mul_eq]; ac_rfl
      · simp only [ite_eq_right hy, Nat.mul_zero, Nat.zero_mul, S_zero]
    · simp only [ite_eq_right hv, Nat.zero_mul, S_zero]
  rw [h1]
  have h2 : ∀ v ∈ List.range 225, (S (ent (tri v)) fun y =>
      if sz v ≤ m then (if y.2.2 ≤ F then ch (m - sz v) (F - y.2.2) *
        (lamD v * y.1 * wdB (s + (m - sz v - (F - y.2.2))) (ix y.2.1) * B ^ v) else 0) else 0) =
      (fun u v => if u ≤ m then S (List.range 17) fun r => if r ≤ F then ch (m - u) (F - r) * S (ent (tri v)) (fun y =>
        if y.2.2 = r then lamD v * y.1 * wdB (s + (m - u - (F - r))) (ix y.2.1) * B ^ v else 0) else 0 else 0) (sz v) v := by
    intro v hv
    rw [List.mem_range] at hv
    simp only
    by_cases hm : sz v ≤ m
    · simp only [ite_eq_left hm]
      rw [S_key (ent (tri v)) (fun y => y.2.2) 17 (fun y hy => by
        have := (ent_mem hy).1; have := sz_le v hv; unfold sz at this; omega) fun r y =>
          if r ≤ F then ch (m - sz v) (F - r) * (lamD v * y.1 * wdB (s + (m - sz v - (F - r))) (ix y.2.1) * B ^ v) else 0]
      apply S_congr; intro r _
      by_cases hr : r ≤ F
      · simp only [ite_eq_left hr]
        rw [← S_mul_left]
        apply S_congr; intro y _
        split
        · rfl
        · rw [Nat.mul_zero]
      · simp only [ite_eq_right hr]; apply S_eq_zero; intro y _; split <;> rfl
    · simp only [ite_eq_right hm, S_zero]
  rw [S_congr h2, S_key (List.range 225) sz 17 (fun v hv => by have := sz_le v (List.mem_range.1 hv); omega)
    fun u v => if u ≤ m then S (List.range 17) fun r => if r ≤ F then ch (m - u) (F - r) * S (ent (tri v)) (fun y =>
        if y.2.2 = r then lamD v * y.1 * wdB (s + (m - u - (F - r))) (ix y.2.1) * B ^ v else 0) else 0 else 0]
  rw [← S_ite_range 17 (min m 16 + 1) (by omega)]
  apply S_congr; intro u hu
  rw [List.mem_range] at hu
  by_cases hm : u ≤ m
  · rw [ite_eq_left (show u < min m 16 + 1 by omega)]
    simp only [ite_eq_left hm]
    have h3 : ∀ G : Nat → Nat, S (List.range 225) (fun v => if sz v = u then G v else 0) = S (vsl u) G := by
      intro G
      unfold vsl
      generalize List.range 225 = l
      induction l with
      | nil => rfl
      | cons v l ih =>
        rw [S_cons, List.filter_cons, ih]
        by_cases hv : sz v = u
        · rw [ite_eq_left hv, ite_eq_left ((beq_iff _ _).2 hv)]; rfl
        · rw [ite_eq_right hv, ite_eq_right (fun h => hv ((beq_iff _ _).1 h)), Nat.zero_add]
    rw [h3, S_comm]
    apply S_congr; intro r _
    by_cases hr : r ≤ F
    · simp only [ite_eq_left hr]; rw [S_mul_left, PD_eq]
    · simp only [ite_eq_right hr, S_zero]
  · rw [ite_eq_right (show ¬ u < min m 16 + 1 by omega)]
    simp only [ite_eq_right hm]
    apply S_eq_zero; intro v _; split <;> rfl

variable {T}

theorem PD_16 (hl : wdP.length = 16) {u r F : Nat} (h : 16 ≤ F) : PD u r F = 0 := by
  rw [PD_eq]
  apply S_eq_zero; intro v _
  apply S_eq_zero; intro y _
  have : wdB F (ix y.2.1) = 0 := by
    unfold wdB; rw [Sr_eq]; apply S_eq_zero; intro e _; rw [wf_16 hl _ _ _ h]; exact Nat.zero_mul _
  rw [this]; simp

theorem Xt_eq (hT : PDok T) (hTl : T.length ≤ 32) (hl : wdP.length = 16) {m F s : Nat} (hm : m ≤ 30) (hF : F < 16) :
    Xt T m F s = Xn wf m F s := by
  rw [Xn_eq]
  unfold Xt
  by_cases h : F ≤ s + m
  · rw [Nat.ble_eq_true_of_le h]
    show Sr _ _ = _
    rw [Sr_eq]
    apply S_congr; intro u hu
    rw [List.mem_range] at hu
    unfold blF
    rw [nth_map _ _ hu, dot_eq _ _ 17 (by simp; omega)]
    apply S_congr; intro r hr
    rw [List.mem_range] at hr
    rw [nth_map0]
    by_cases hrF : r ≤ F
    · rw [ite_eq_left (by omega), ite_eq_left hrF, chF_eq (by omega)]
      by_cases hz : m - u < F - r
      · rw [ch_eq_zero hz, Nat.zero_mul, Nat.zero_mul]
      · congr 1
        have e : s + (m - u - (F - r)) = s + m - F + r - u := by omega
        rw [e]
        by_cases hg : s + m - F < 32
        · rw [hT _ u r hg (by omega) hr]
          by_cases h2 : u ≤ s + m - F + r ∧ s + m - F + r - u < 16
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2, PD_16 hl (by omega)]
        · rw [nth_len T [] _ (by omega), nth_nil, nth_nil, PD_16 hl (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hrF, Nat.zero_mul]
  · have : Nat.ble F (s + m) = false := by
      cases hb : Nat.ble F (s + m) with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [this]
    symm
    apply S_eq_zero; intro u hu
    apply S_eq_zero; intro r hr
    rw [List.mem_range] at hu hr
    split
    · by_cases hru : r ≤ u
      · rw [ch_eq_zero (by omega), Nat.zero_mul]
      · rw [PD_big (by omega), Nat.mul_zero]
    · rfl

/-- The table `X` contains the packed columns for `m` officers. -/
def XOk (X : List (List Nat)) (m : Nat) : Prop := ∀ s < 17, ∀ F < 16, nth (nth X [] s) 0 F = Xn wf m F s

variable (T) in
noncomputable def chkX (X : List (List Nat)) (m s : Nat) : Bool :=
  (List.range 16).all fun F => Nat.beq (nth (nth X [] s) 0 F) (Xt T m F s)

theorem XOk_of (hT : PDok T) (hTl : T.length ≤ 32) (hl : wdP.length = 16) {X : List (List Nat)} {m : Nat} (hm : m ≤ 30)
    (h : ∀ s < 17, chkX T X m s = true) : XOk X m := by
  intro s hs F hF
  have := List.all_eq_true.1 (h s hs) F (List.mem_range.2 hF)
  rw [beq_iff] at this
  rw [this, Xt_eq hT hTl hl hm hF]

end

/-! ## The check -/

section
variable (X : List (List Nat))

/-- Row of the vector `v` for `E`, all `e`. -/
noncomputable def Uv (p v E : Nat) : Nat := Sr (List.range (p + 1)) fun s => dot (PMl v s E) (nth X [] s)

def CC1 : Nat := CC - 1

/-- Block of 225 digits. -/
def blk (x e : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul 32400 e)) CC1

theorem blk_eq (x e : Nat) : blk x e = x / CC ^ e % CC := by
  have h1 : CC = 2 ^ 32400 := by unfold CC B; rw [← Nat.pow_mul]
  show (x >>> (32400 * e)) &&& CC1 = _
  unfold CC1
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

noncomputable def Ud (p v : Nat) : List (List Nat) :=
  (List.range 9).map fun E => (List.range 9).map fun e => blk (Uv X p v E) e

noncomputable def mn (a b : Nat) : Nat := Bool.rec b a (Nat.ble a b)

noncomputable def rowr (U : List (List Nat)) (A M C : Nat) : Nat :=
  Sr (List.range (Nat.succ M)) fun e => nth (nth U [] (mn A (Nat.sub C e))) 0 e

noncomputable def ctab (n a b f : Nat) : Nat := nth (nth (nth (nth cT [] n) [] a) [] b) 0 f

def lim (v c : Nat) : Nat :=
  c * (29 ^ (v / 45 + v / 9 % 5) * 61 ^ (v % 9) * (3 ^ 8 * 7 ^ 8)) / (32 ^ (v / 45 + v / 9 % 5) * 64 ^ (v % 9))

noncomputable def chkT (U : List (List Nat)) (n v a b f : Nat) : Bool :=
  !(Nat.ble (n + a + b) 30 && Nat.ble (2 * a + 2 * b + n) (38 + f)) ||
    ((Nat.blt 0 f && Nat.blt (16 - a - b) (38 + f - (2 * a + 2 * b + n)) && Nat.beq (ctab n a b f) (ctab n a b (f - 1))) ||
      cmpB (rowr U (8 - a) (mn (8 - b) (38 + f - (2 * a + 2 * b + n))) (38 + f - (2 * a + 2 * b + n))) (lim v (ctab n a b f)))

/-- Check for the vector `v` with `p` classes and `m` other officers. -/
noncomputable def chkV (m p v : Nat) : Bool :=
  let U := Ud X p v
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range (mn a b + 1)).all fun f => chkT U (m + p) v a b f

variable {X}

theorem mn_eq (a b : Nat) : mn a b = min a b := by
  unfold mn
  cases h : Nat.ble a b with
  | true => have := Nat.le_of_ble_eq_true h; show a = _; omega
  | false =>
    have : ¬ a ≤ b := fun h2 => by rw [Nat.ble_eq_true_of_le h2] at h; cases h
    show b = _; omega

theorem Uv_eq {m : Nat} (hX : XOk X m) (hc : chkCm = true) {v E : Nat} (hv : v < 225)
    (hE : E < 9) : Uv X (sz v) v E =
      S (List.range 9) fun e => (S (List.range 225) fun j => uval cf wf m v E e j * B ^ j) * CC ^ e := by
  rw [← U_eq cf wf cf_16]
  unfold Uv
  rw [Sr_eq]
  apply S_congr; intro s hs
  rw [List.mem_range] at hs
  rw [dot_eq (PMl v s E) _ 16 (dgs_ok _ _).1]
  apply S_congr; intro F hF
  rw [List.mem_range] at hF
  rw [PMl_ok hc hv hE hF]
  rw [hX s (by have := sz_le v hv; omega) F hF]

theorem TT_C (cm wd : (Fl → Nat) → Nat → Nat) (A M C : Nat) (h : A + M ≤ C) (l : List (Fl × Fl)) :
    TT cm wd A M (C + 1) l = TT cm wd A M C l := by
  unfold TT
  apply S_congr; intro p _
  apply S_congr; intro e he
  rw [List.mem_range] at he
  rw [show min A (C + 1 - e) = min A (C - e) by omega]

theorem chkV_ok {m : Nat} (hX : XOk X m) (hc : chkCm = true) {v : Nat} (hv : v < 225)
    (hm : m + sz v ≤ 30) (h : chkV X m (sz v) v = true) {a b : Nat} (ha : a ≤ 8) (hb : b ≤ 8) (f : Nat) (hfa : f ≤ a) (hfb : f ≤ b)
    (h1 : m + sz v + a + b ≤ 30) (h2 : 2 * a + 2 * b + (m + sz v) ≤ 38 + f) {j : Nat} (hj : j < 225) (hjm : sz j ≤ m) :
    lamD j * TT (liftK cf) (liftK wf) (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (m + sz v)))) (38 + f - (2 * a + 2 * b + (m + sz v)))
      (canon (tri v) (tri j) (m - sz j)) ≤ lim v (ctab (m + sz v) a b f) := by
  induction f with
  | zero => exact go 0 hfa hfb h2 fun h => absurd h (by omega)
  | succ f ih =>
    refine go (f + 1) hfa hfb h2 fun h3 => ?_
    have h4 := ih (by omega) (by omega) (by omega)
    rw [show f + 1 - 1 = f by omega]
    rw [show 38 + (f + 1) - (2 * a + 2 * b + (m + sz v)) = 38 + f - (2 * a + 2 * b + (m + sz v)) + 1 by omega]
    rw [show min (8 - b) (38 + f - (2 * a + 2 * b + (m + sz v)) + 1) = min (8 - b) (38 + f - (2 * a + 2 * b + (m + sz v))) by omega,
      TT_C _ _ _ _ _ (by omega)]
    exact h4
where
  go (f : Nat) (hfa : f ≤ a) (hfb : f ≤ b) (h2 : 2 * a + 2 * b + (m + sz v) ≤ 38 + f)
      (ih : 0 < f ∧ 16 - a - b < 38 + f - (2 * a + 2 * b + (m + sz v)) →
        lamD j * TT (liftK cf) (liftK wf) (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (m + sz v)))) (38 + f - (2 * a + 2 * b + (m + sz v)))
          (canon (tri v) (tri j) (m - sz j)) ≤ lim v (ctab (m + sz v) a b (f - 1))) :
      lamD j * TT (liftK cf) (liftK wf) (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (m + sz v)))) (38 + f - (2 * a + 2 * b + (m + sz v)))
        (canon (tri v) (tri j) (m - sz j)) ≤ lim v (ctab (m + sz v) a b f) := by
    unfold chkV at h
    have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h a (List.mem_range.2 (by omega))) b
      (List.mem_range.2 (by omega))) f (List.mem_range.2 (by rw [mn_eq]; omega))
    unfold chkT at h
    rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2] at h
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff] at h
    rcases h with h | h
    · rw [h.2]; exact ih h.1
    · generalize 38 + f - (2 * a + 2 * b + (m + sz v)) = C at *
      rw [mn_eq] at h
      have hr : rowr (Ud X (sz v) v) (8 - a) (min (8 - b) C) C =
          S (List.range 225) fun j => (if sz j ≤ m then lamD j *
            TT (liftK cf) (liftK wf) (8 - a) (min (8 - b) C) C (canon (tri v) (tri j) (m - sz j)) else 0) * B ^ j := by
        rw [← row_sum]
        unfold rowr
        rw [Sr_eq]
        apply S_congr; intro e he
        rw [List.mem_range] at he
        unfold Ud
        rw [mn_eq]
        show nth (nth _ [] (min (8 - a) (C - e))) 0 e = _
        rw [nth_map _ _ (by omega), nth_map _ _ (by omega)]
        rw [blk_eq, Uv_eq hX hc hv (by omega),
          row_digit cf wf (cf_lt hc) wf_lt hm _ (by omega)]
      rw [hr] at h
      have hr2 : (S (List.range 225) fun j => (if sz j ≤ m then lamD j *
            TT (liftK cf) (liftK wf) (8 - a) (min (8 - b) C) C (canon (tri v) (tri j) (m - sz j)) else 0) * B ^ j) =
          S (List.range 225) fun j => (if j < 225 ∧ sz j ≤ m then lamD j *
            TT (liftK cf) (liftK wf) (8 - a) (min (8 - b) C) C (canon (tri v) (tri j) (m - sz j)) else 0) * B ^ j := by
        apply S_congr; intro j hj
        rw [List.mem_range] at hj
        simp only [hj, true_and]
      rw [hr2] at h
      have := cmpB_ok _ _ (fun j => ?_) h j hj
      · rwa [ite_eq_left ⟨hj, hjm⟩] at this
      · split
        · rename_i hj
          rw [TT_T1, ← S_mul_left]
          refine Nat.lt_of_le_of_lt (S_le_const _ _ (2 ^ 134) fun e _ => ?_) ?_
          · have := uval_le cf wf (cf_lt hc) wf_lt hm (min (8 - a) (C - e)) e j hj.1
            unfold uval at this
            rwa [ite_eq_left hj.2] at this
          · rw [List.length_range]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show min (8 - b) C + 1 ≤ 9 by omega)) (by decide)
        · decide

end

end Chess.R5.T
