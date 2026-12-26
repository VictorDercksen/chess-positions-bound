import ChessBound.R5TableClass
/-!
# Table of constants, part 3: the sum for a normal form, sorted for the evaluation

`cf F k E`, `wf F k e`: bounds for the letters of `M` (at most `E` promoted) and `D` (exactly `e` promoted, after summation by
parts) for `F` men without a class and the class vector `k` (a number below 225). For a fixed vector `i` of classes at `D`'s
king the sum over all vectors `j` at `M`'s king is packed into one number.
-/

namespace Chess.R5.T
open Count

set_option exponentiation.threshold 1000000

/-- Class vectors as numbers. -/
def tri (v : Nat) : Nat × Nat × Nat := (v / 45, v / 9 % 5, v % 9)
def ix (i : Nat × Nat × Nat) : Nat := 45 * i.1 + 9 * i.2.1 + i.2.2
def sz3 (i : Nat × Nat × Nat) : Nat := i.1 + i.2.1 + i.2.2
def sz (v : Nat) : Nat := sz3 (tri v)

theorem sz_le (v : Nat) (h : v < 225) : sz v ≤ 16 := by unfold sz sz3 tri; simp only; omega

theorem tri_ix {i : Nat × Nat × Nat} {F : Nat} (h : Lim (kf i F)) : tri (ix i) = i ∧ ix i < 225 := by
  obtain ⟨x, y, z⟩ := i
  obtain ⟨h1, h2, h3⟩ := h
  simp only [kf] at h1 h2 h3
  unfold tri ix
  simp only [Prod.mk.injEq]
  omega

/-- The bounds as functions of the numbers of men per class. -/
def liftK (cf : Nat → Nat → Nat → Nat) (κ : Fl → Nat) (E : Nat) : Nat := cf (κ .n) (ix (κ .o, κ .g, κ .h)) E

section
variable (cf wf : Nat → Nat → Nat → Nat)

/-- The part of the sum with exactly `e` promoted men of `D`. -/
def T1 (i j : Nat × Nat × Nat) (F0 E e : Nat) : Nat :=
  S (ent i) fun x => x.1 * S (ent j) fun y => y.1 * S (List.range (F0 + 1)) fun t => ch F0 t *
    (wf (x.2.2 + (F0 - t)) (ix y.2.1) e * cf (y.2.2 + t) (ix x.2.1) E)

theorem TT_T1 (A M C : Nat) (i j : Nat × Nat × Nat) (F : Nat) :
    TT (liftK cf) (liftK wf) A M C (canon i j F) = S (List.range (M + 1)) fun e => T1 cf wf i j F (min A (C - e)) e := by
  rw [TT_canon]
  unfold T1
  rw [S_comm]
  apply S_congr; intro x _
  rw [S_mul_left]; congr 1
  rw [S_comm]
  apply S_congr; intro y _
  rw [S_mul_left]; congr 1
  rw [S_comm]
  apply S_congr; intro t _
  rw [S_mul_left]; rfl

/-- Part for `M`: `s` men with a class at `D`'s king go to `D`, `F` men without a class are of `M`. -/
def PM (i : Nat × Nat × Nat) (s F E : Nat) : Nat := S (ent i) fun y => if y.2.2 = s then y.1 * cf F (ix y.2.1) E else 0

/-- Part for `D`. -/
def XV (j : Nat × Nat × Nat) (F0 F s e : Nat) : Nat :=
  S (ent j) fun y => if y.2.2 ≤ F then y.1 * (ch F0 (F - y.2.2) * wf (s + (F0 - (F - y.2.2))) (ix y.2.1) e) else 0

theorem S_range_zero {n m : Nat} (h : n ≤ m) {f : Nat → Nat} (h0 : ∀ i, n ≤ i → f i = 0) :
    S (List.range m) f = S (List.range n) f :=
  Nat.le_antisymm (S_range_le n h0) (S_range_mono h f)

theorem S_range_shift (r k : Nat) (ψ : Nat → Nat) :
    S (List.range (r + k)) (fun F => if r ≤ F then ψ (F - r) else 0) = S (List.range k) ψ := by
  induction k with
  | zero =>
    rw [Nat.add_zero]; simp only [List.range_zero, S_nil]
    apply S_eq_zero; intro F hF; rw [List.mem_range] at hF; exact ite_eq_right (by omega)
  | succ k ih => rw [← Nat.add_assoc, S_range_succ, S_range_succ, ih, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem reidx (F0 r : Nat) (φ : Nat → Nat → Nat) (h0 : ∀ t F, 16 ≤ F → φ t F = 0) :
    S (List.range (F0 + 1)) (fun t => ch F0 t * φ t (r + t)) =
      S (List.range 16) fun F => if r ≤ F then ch F0 (F - r) * φ (F - r) F else 0 := by
  have h1 : S (List.range (r + (F0 + 1 + 16))) (fun F => if r ≤ F then (fun t => ch F0 t * φ t (r + t)) (F - r) else 0) =
      S (List.range (F0 + 1 + 16)) fun t => ch F0 t * φ t (r + t) :=
    S_range_shift r _ fun t => ch F0 t * φ t (r + t)
  have h2 : S (List.range (F0 + 1 + 16)) (fun t => ch F0 t * φ t (r + t)) = S (List.range (F0 + 1)) fun t => ch F0 t * φ t (r + t) :=
    S_range_zero (by omega) fun i hi => by rw [ch_eq_zero (by omega), Nat.zero_mul]
  rw [h2] at h1
  rw [← h1, S_range_zero (n := 16) (by omega)]
  · apply S_congr; intro F _
    by_cases h : r ≤ F
    · rw [ite_eq_left h, ite_eq_left h]; simp only; rw [show r + (F - r) = F by omega]
    · rw [ite_eq_right h, ite_eq_right h]
  · intro F hF
    by_cases h : r ≤ F
    · rw [ite_eq_left h]; simp only; rw [show r + (F - r) = F by omega, h0 _ _ hF, Nat.mul_zero]
    · rw [ite_eq_right h]

/-- Sorting a sum by a key. -/
theorem S_key {α : Type} (l : List α) (key : α → Nat) (N : Nat) (hk : ∀ a ∈ l, key a < N) (G : Nat → α → Nat) :
    S l (fun a => G (key a) a) = S (List.range N) fun u => S l fun a => if key a = u then G u a else 0 := by
  rw [S_comm]
  apply S_congr; intro a ha
  rw [S_ite_eq (List.range N) List.nodup_range (key a) fun u => G u a, ite_eq_left (List.mem_range.2 (hk a ha))]

theorem ent_mem {i : Nat × Nat × Nat} {y : Nat × (Nat × Nat × Nat) × Nat} (h : y ∈ ent i) :
    y.2.2 ≤ sz3 i ∧ (y.2.1.1 ≤ i.1 ∧ y.2.1.2.1 ≤ i.2.1 ∧ y.2.1.2.2 ≤ i.2.2) := by
  unfold ent at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  unfold sz3; simp only; omega

theorem T1_eq (hc : ∀ F k E, 16 ≤ F → cf F k E = 0) (i j : Nat × Nat × Nat) (F0 E e : Nat) :
    T1 cf wf i j F0 E e = S (List.range (sz3 i + 1)) fun s => S (List.range 16) fun F => PM cf i s F E * XV wf j F0 F s e := by
  have h1 : T1 cf wf i j F0 E e = S (List.range 16) fun F => S (ent i) fun x =>
      x.1 * cf F (ix x.2.1) E * XV wf j F0 F x.2.2 e := by
    unfold T1
    rw [S_comm]
    apply S_congr; intro x _
    have : ∀ y : Nat × (Nat × Nat × Nat) × Nat, S (List.range (F0 + 1)) (fun t => ch F0 t *
        (wf (x.2.2 + (F0 - t)) (ix y.2.1) e * cf (y.2.2 + t) (ix x.2.1) E)) = _ := fun y =>
      reidx F0 y.2.2 (fun t F => wf (x.2.2 + (F0 - t)) (ix y.2.1) e * cf F (ix x.2.1) E)
        fun t F hF => by rw [hc F _ _ hF, Nat.mul_zero]
    simp only [this]
    simp only [← S_mul_left]
    rw [S_comm]
    apply S_congr; intro F _
    unfold XV
    rw [← S_mul_left]
    apply S_congr; intro y _
    by_cases h : y.2.2 ≤ F
    · rw [ite_eq_left h, ite_eq_left h]; ac_rfl
    · rw [ite_eq_right h, ite_eq_right h]; simp only [Nat.mul_zero]
  rw [h1, S_comm (List.range (sz3 i + 1))]
  apply S_congr; intro F _
  rw [S_key (ent i) (fun x => x.2.2) (sz3 i + 1) (fun a ha => by have := (ent_mem ha).1; omega)
    fun s x => x.1 * cf F (ix x.2.1) E * XV wf j F0 F s e]
  apply S_congr; intro s _
  unfold PM
  rw [← S_mul_right]
  apply S_congr; intro x _
  split
  · rfl
  · rw [Nat.zero_mul]

theorem S_ent_w (i : Nat × Nat × Nat) : S (ent i) (fun y => y.1) ≤ 2 ^ sz3 i := by
  have h := S_ent i fun _ _ => 1
  simp only [Nat.mul_one] at h
  rw [h]
  unfold sz3
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  refine S_mul_le _ _ _ _ _ (S_ch_le _ _) fun x => S_mul_le _ _ _ _ _ (S_ch_le _ _) fun y => S_ch_le _ _

theorem T1_le (hcb : ∀ F k E, cf F k E < 2 ^ 32) (hwb : ∀ F k E, wf F k E < 2 ^ 32) (i j : Nat × Nat × Nat) (F0 E e : Nat) :
    T1 cf wf i j F0 E e ≤ 2 ^ (sz3 i + sz3 j + F0) * 2 ^ 64 := by
  unfold T1
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc]
  refine S_mul_le _ _ _ _ _ (S_ent_w i) fun x => S_mul_le _ _ _ _ _ (S_ent_w j) fun y => S_mul_le _ _ _ _ _ (S_ch_le _ _) fun t => ?_
  rw [show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl]
  exact Nat.mul_le_mul (Nat.le_of_lt (hwb _ _ _)) (Nat.le_of_lt (hcb _ _ _))

/-! ## Packing -/

/-- Base of the digits, and of blocks of 225 digits. -/
def B : Nat := 2 ^ 144
def CC : Nat := B ^ 225

/-- Factor that clears the denominators of the weights at `M`'s king. -/
def lamD (v : Nat) : Nat :=
  4 ^ (v / 45 + v / 9 % 5) * 8 ^ (v % 9) * (3 ^ (8 - (v / 45 + v / 9 % 5)) * 7 ^ (8 - v % 9))

/-- Digit of column `v` for `m` officers without a class at `D`'s king. -/
def dX (m F s v e : Nat) : Nat := if sz v ≤ m then lamD v * XV wf (tri v) (m - sz v) F s e else 0

def Xn (m F s : Nat) : Nat := S (List.range 9) fun e => (S (List.range 225) fun v => dX wf m F s v e * B ^ v) * CC ^ e

/-- Digit of the row. -/
def uval (m i E e v : Nat) : Nat := if sz v ≤ m then lamD v * T1 cf wf (tri i) (tri v) (m - sz v) E e else 0

theorem uval_eq (hc : ∀ F k E, 16 ≤ F → cf F k E = 0) (m i E e v : Nat) : uval cf wf m i E e v =
    S (List.range (sz i + 1)) fun s => S (List.range 16) fun F => PM cf (tri i) s F E * dX wf m F s v e := by
  unfold uval dX
  by_cases h : sz v ≤ m
  · simp only [ite_eq_left h]
    rw [T1_eq cf wf hc, ← S_mul_left]
    apply S_congr; intro s _
    rw [← S_mul_left]
    apply S_congr; intro F _; ac_rfl
  · simp only [ite_eq_right h, Nat.mul_zero, S_zero]

theorem U_eq (hc : ∀ F k E, 16 ≤ F → cf F k E = 0) (m i E : Nat) :
    (S (List.range (sz i + 1)) fun s => S (List.range 16) fun F => PM cf (tri i) s F E * Xn wf m F s) =
      S (List.range 9) fun e => (S (List.range 225) fun v => uval cf wf m i E e v * B ^ v) * CC ^ e := by
  simp only [uval_eq cf wf hc]
  unfold Xn
  have h1 : ∀ s F, PM cf (tri i) s F E * (S (List.range 9) fun e => (S (List.range 225) fun v => dX wf m F s v e * B ^ v) * CC ^ e) =
      S (List.range 9) fun e => S (List.range 225) fun v => PM cf (tri i) s F E * dX wf m F s v e * B ^ v * CC ^ e := by
    intro s F
    rw [← S_mul_left]; apply S_congr; intro e _
    rw [← S_mul_right, ← S_mul_left]; apply S_congr; intro v _; ac_rfl
  simp only [h1]
  simp only [S_comm (List.range 16) (List.range 9), S_comm (List.range (sz i + 1)) (List.range 9),
    S_comm (List.range 16) (List.range 225), S_comm (List.range (sz i + 1)) (List.range 225)]
  apply S_congr; intro e _
  rw [← S_mul_right]; apply S_congr; intro v _
  simp only [← S_mul_right]

theorem lamD_le (v : Nat) (h : v < 225) : lamD v ≤ 2 ^ 40 := by
  have := lam_le 1000 v h
  unfold lam Count.oOf Count.gOf Count.hOf at this
  rw [ite_eq_left (by omega)] at this
  have h2 : (4 : Nat) ^ (v / 45 + v / 9 % 5) * 3 ^ (8 - (v / 45 + v / 9 % 5)) ≤ 4 ^ 8 := by
    have e : (4 : Nat) ^ 8 = 4 ^ (v / 45 + v / 9 % 5) * 4 ^ (8 - (v / 45 + v / 9 % 5)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have h3 : (8 : Nat) ^ (v % 9) * 7 ^ (8 - v % 9) ≤ 8 ^ 8 := by
    have e : (8 : Nat) ^ 8 = 8 ^ (v % 9) * 8 ^ (8 - v % 9) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  unfold lamD
  calc _ = (4 ^ (v / 45 + v / 9 % 5) * 3 ^ (8 - (v / 45 + v / 9 % 5))) * (8 ^ (v % 9) * 7 ^ (8 - v % 9)) := by ac_rfl
    _ ≤ 4 ^ 8 * 8 ^ 8 := Nat.mul_le_mul h2 h3
    _ = 2 ^ 40 := by decide

theorem uval_le (hcb : ∀ F k E, cf F k E < 2 ^ 32) (hwb : ∀ F k E, wf F k E < 2 ^ 32) {m i : Nat} (hn : m + sz i ≤ 30) (E e v : Nat)
    (hv : v < 225) : uval cf wf m i E e v ≤ 2 ^ 134 := by
  unfold uval
  split
  · rename_i h
    refine Nat.le_trans (Nat.mul_le_mul (lamD_le v hv) (T1_le cf wf hcb hwb _ _ _ _ _)) ?_
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 2) (j := 30) (by decide) ?_))) (by decide)
    show sz i + sz v + (m - sz v) ≤ 30
    omega
  · exact Nat.zero_le _

/-- One digit of a row for a set of material conditions. -/
theorem row_digit (hcb : ∀ F k E, cf F k E < 2 ^ 32) (hwb : ∀ F k E, wf F k E < 2 ^ 32) {m i : Nat} (hn : m + sz i ≤ 30)
    (E : Nat) {e : Nat} (he : e < 9) :
    (S (List.range 9) fun e => (S (List.range 225) fun v => uval cf wf m i E e v * B ^ v) * CC ^ e) / CC ^ e % CC =
      S (List.range 225) fun v => uval cf wf m i E e v * B ^ v := by
  rw [digits_range (fun e => S (List.range 225) fun v => uval cf wf m i E e v * B ^ v) CC _ 9 e, ite_eq_left he]
  intro e
  have h1 : (S (List.range 225) fun v => uval cf wf m i E e v * B ^ v) =
      S (List.range 225) fun v => (if v < 225 then uval cf wf m i E e v else 0) * B ^ v := by
    apply S_congr; intro v hv; rw [ite_eq_left (List.mem_range.1 hv)]
  rw [h1]
  refine digits_lt _ B (fun v => ?_) 225
  split
  · rename_i hv
    exact Nat.lt_of_le_of_lt (uval_le cf wf hcb hwb hn E e v hv) (by decide)
  · decide

theorem row_sum (m i A M C : Nat) :
    (S (List.range (M + 1)) fun e => S (List.range 225) fun v => uval cf wf m i (min A (C - e)) e v * B ^ v) =
      S (List.range 225) fun v => (if sz v ≤ m then lamD v *
        TT (liftK cf) (liftK wf) A M C (canon (tri i) (tri v) (m - sz v)) else 0) * B ^ v := by
  rw [S_comm]
  apply S_congr; intro v _
  rw [S_mul_right]; congr 1
  unfold uval
  by_cases h : sz v ≤ m
  · simp only [ite_eq_left h]; rw [S_mul_left, TT_T1]
  · simp only [ite_eq_right h, S_zero]

end

/-! ## Comparison of all digits -/

def onesB : Nat := (CC - 1) / (B - 1)

theorem geom (b n : Nat) (hb : 2 ≤ b) : (S (List.range n) fun j => 1 * b ^ j) = (b ^ n - 1) / (b - 1) := by
  symm; apply Nat.div_eq_of_eq_mul_left (by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_range_succ, Nat.add_mul, ← ih, Nat.one_mul, Nat.pow_succ]
    have : 0 < b ^ n := Nat.pow_pos (by omega)
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    generalize (c + 1) ^ n = x at *
    rw [Nat.mul_add, Nat.mul_one]; omega

def cmpB (x L : Nat) : Bool :=
  Nat.blt L (2 ^ 143) && Nat.beq (Nat.land (Nat.add x (Nat.mul (2 ^ 143 - 1 - L) onesB)) (onesB <<< 143)) 0

theorem cmpB_ok (d : Nat → Nat) (L : Nat) (hd : ∀ j, d j < 2 ^ 143)
    (h : cmpB (S (List.range 225) fun j => d j * B ^ j) L = true) (j : Nat) (hj : j < 225) : d j ≤ L := by
  unfold cmpB at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hL, h⟩ := h
  have h := Nat.eq_of_beq_eq_true h
  have hone : onesB = S (List.range 225) fun j => 1 * B ^ j := (geom B 225 (by decide)).symm
  have e1 : Nat.add (S (List.range 225) fun j => d j * B ^ j) (Nat.mul (2 ^ 143 - 1 - L) onesB) =
      S (List.range 225) fun j => (d j + (2 ^ 143 - 1 - L)) * B ^ j := by
    show (S (List.range 225) fun j => d j * B ^ j) + (2 ^ 143 - 1 - L) * onesB = _
    rw [hone, ← S_mul_left, ← S_add]
    apply S_congr; intro i _; rw [Nat.one_mul, Nat.add_mul]
  have e2 : onesB <<< 143 = S (List.range 225) fun j => 2 ^ 143 * B ^ j := by
    rw [hone, Nat.shiftLeft_eq, ← S_mul_right]
    apply S_congr; intro i _; rw [Nat.one_mul, Nat.mul_comm]
  rw [e1, e2] at h
  have hland : ∀ x y : Nat, Nat.land x y = x &&& y := fun _ _ => rfl
  rw [hland] at h
  have h1 := congrArg (fun x => x / 2 ^ (144 * j) % 2 ^ 144) h
  simp only [Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.zero_div, Nat.zero_mod] at h1
  rw [Nat.pow_mul] at h1
  have hc : (2 : Nat) ^ 144 = B := rfl
  have hp : (2 : Nat) ^ 144 = 2 ^ 143 + 2 ^ 143 := by decide
  rw [hc, digits_range _ _ (fun i => by have := hd i; rw [← hc]; omega),
    digits_range (fun _ => 2 ^ 143) _ (fun _ => by rw [← hc]; omega), ite_eq_left hj, ite_eq_left hj] at h1
  have := top_bit (i := 143) (by have := hd j; omega) h1
  omega

end Chess.R5.T
