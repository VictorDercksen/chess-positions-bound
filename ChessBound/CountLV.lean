import ChessBound.CountLetter
/-!
# Evaluating the letter sums

`LV` is packed over (men, excess); the check of `LetterBound` packs all class sizes into one
number.
-/

namespace Chess.Count

set_option exponentiation.threshold 100000

theorem ch_le_pow (n k : Nat) : ch n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => rw [ch_zero]; exact Nat.pow_pos (by decide)
    | succ k => rw [ch_succ, Nat.pow_succ]; have := ih k; have := ih (k + 1); omega

theorem bw_le_pow (n b s : Nat) : bw n b s ≤ 2 ^ n := by
  unfold bw; split
  · exact Nat.le_trans (Nat.sub_le _ _) (ch_le_pow _ _)
  · exact Nat.le_trans (mono_le' _ _) (ch_le_pow _ _)
where
  mono_le' (n b : Nat) : mono n b ≤ ch n b := by
    unfold mono
    split
    · exact Nat.zero_le _
    · rename_i hb
      have : ∀ x y b, 1 ≤ b → ch x b + ch y b ≤ ch (x + y) b := by
        intro x y b hb
        induction y generalizing b with
        | zero => rw [Nat.add_zero, ch_eq_zero (show 0 < b by omega)]; omega
        | succ y ih =>
          obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          rw [← Nat.add_assoc, ch_succ, ch_succ]
          have := ih (b + 1) (by omega)
          have := ch_mono b (show y ≤ x + y by omega)
          omega
      have h2 := this (n / 2) (n - n / 2) b (by omega)
      rwa [show n / 2 + (n - n / 2) = n by omega] at h2

/-! ## `LV` as a weighted list -/

/-- Representation of a linear functional by weights, men and excess. -/
def IsLin (N : (Nat → Nat → Nat) → Nat) (l : List (Nat × Nat × Nat)) : Prop :=
  ∀ φ, N φ = S l fun t => t.1 * φ t.2.1 t.2.2

theorem IsLin.sum {α : Type} (xs : List α) (N : α → (Nat → Nat → Nat) → Nat)
    (h : ∀ x, ∃ l, IsLin (N x) l ∧ ∀ t ∈ l, t.2.1 ≤ t.2.2 + 7) :
    ∃ l, IsLin (fun φ => S xs fun x => N x φ) l ∧ ∀ t ∈ l, t.2.1 ≤ t.2.2 + 7 := by
  induction xs with
  | nil => exact ⟨[], fun φ => rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨l', h3, h4⟩ := h x
    refine ⟨l' ++ l, fun φ => ?_, fun t ht => ?_⟩
    · have := h1 φ
      simp only at this
      show S (x :: xs) (fun x => N x φ) = _
      rw [S_cons, this, h3 φ, S_append]
    · rcases List.mem_append.1 ht with h | h
      · exact h4 t h
      · exact h2 t h

theorem IsLin.mul (c : Nat) (N : (Nat → Nat → Nat) → Nat)
    (h : ∃ l, IsLin N l ∧ ∀ t ∈ l, t.2.1 ≤ t.2.2 + 7) :
    ∃ l, IsLin (fun φ => c * N φ) l ∧ ∀ t ∈ l, t.2.1 ≤ t.2.2 + 7 := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l.map fun t => (c * t.1, t.2), fun φ => ?_, fun t ht => ?_⟩
  · simp only [S_map]; rw [h1 φ, ← S_mul_left]
    apply S_congr; intro t _; rw [Nat.mul_assoc]
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact h2 u hu

theorem IsLin.one (k e : Nat) (h : k ≤ e + 7) :
    ∃ l, IsLin (fun φ => φ k e) l ∧ ∀ t ∈ l, t.2.1 ≤ t.2.2 + 7 :=
  ⟨[(1, k, e)], fun φ => by simp, by simpa using h⟩

theorem LV_lin (K o g h : Nat) :
    ∃ l, IsLin (LV K o g h) l ∧ ∀ t ∈ l, t.2.1 ≤ t.2.2 + 7 := by
  unfold LV Bsum
  apply IsLin.sum; intro x; apply IsLin.mul
  apply IsLin.sum; intro y; apply IsLin.mul
  apply IsLin.sum; intro w; apply IsLin.mul
  apply IsLin.sum; intro q; apply IsLin.mul
  apply IsLin.sum; intro z; apply IsLin.mul
  apply IsLin.sum; intro v; apply IsLin.mul
  apply IsLin.sum; intro b
  apply IsLin.sum; intro s; apply IsLin.mul
  apply IsLin.one
  unfold exk; omega

/-! ## Packing over men and excess -/

/-- Base for packing; every sum of weights is below it. -/
def B3 : Nat := 2 ^ 160

theorem S_le_const {α : Type u} (l : List α) (f : α → Nat) (c : Nat) (h : ∀ a ∈ l, f a ≤ c) :
    S l f ≤ l.length * c := by rw [← S_const]; exact S_mono h

theorem LV_one_lt (K o g h : Nat) (hK : K ≤ 30) (ho : o ≤ 4) (hg : g ≤ 4) :
    LV K o g h (fun _ _ => 1) < B3 := by
  have p30 : ∀ n k, n ≤ 30 → ch n k ≤ 2 ^ 30 := fun n k hn =>
    Nat.le_trans (ch_le_pow n k) (Nat.pow_le_pow_right (by decide) hn)
  have p4 : ∀ n k, n ≤ 4 → ch n k ≤ 2 ^ 4 := fun n k hn =>
    Nat.le_trans (ch_le_pow n k) (Nat.pow_le_pow_right (by decide) hn)
  have hB : ∀ n, n ≤ 30 → Bsum n (fun _ _ => 1) ≤ 11 * (2 * 2 ^ 30) := by
    intro n hn
    unfold Bsum
    refine Nat.le_trans (S_le_const _ _ (2 * 2 ^ 30) ?_) (by rw [List.length_range]; exact Nat.le_refl _)
    intro b _
    refine Nat.le_trans (S_le_const _ _ (2 ^ 30) ?_) (Nat.le_refl _)
    intro s _
    rw [Nat.mul_one]
    exact Nat.le_trans (bw_le_pow n b s) (Nat.pow_le_pow_right (by decide) hn)
  have key : LV K o g h (fun _ _ => 1) ≤ 5 * (2 ^ 4 * (5 * (2 ^ 4 * (11 * (2 ^ 30 *
      (10 * (2 ^ 30 * (5 * (2 ^ 4 * (11 * (2 ^ 30 * (11 * (2 * 2 ^ 30))))))))))))) := by
    unfold LV
    refine Nat.le_trans (S_le_const _ _ _ fun x _ => Nat.mul_le_mul (p4 _ _ ho) ?_)
      (Nat.mul_le_mul_right _ (by rw [List.length_range]; omega))
    refine Nat.le_trans (S_le_const _ _ _ fun y _ => Nat.mul_le_mul (p4 _ _ hg) ?_)
      (Nat.mul_le_mul_right _ (by rw [List.length_range]; omega))
    refine Nat.le_trans (S_le_const _ _ _ fun w _ => Nat.mul_le_mul (p30 _ _ (by omega)) ?_)
      (Nat.mul_le_mul_right _ (by rw [List.length_range]; omega))
    refine Nat.le_trans (S_le_const _ _ _ fun q _ => Nat.mul_le_mul (p30 _ _ (by omega)) ?_)
      (Nat.mul_le_mul_right _ (by rw [List.length_range]; omega))
    refine Nat.le_trans (S_le_const _ _ _ fun z _ => Nat.mul_le_mul (p4 _ _ (by omega)) ?_)
      (Nat.mul_le_mul_right _ (by rw [List.length_range]; omega))
    refine Nat.le_trans (S_le_const _ _ _ fun v _ => Nat.mul_le_mul (p30 _ _ (by omega)) ?_)
      (Nat.mul_le_mul_right _ (by rw [List.length_range]; omega))
    exact hB _ (by omega)
  refine Nat.lt_of_le_of_lt key ?_
  decide +kernel

/-- `LV` packed over the key `16 * excess + men`. -/
def LVp (K o g h : Nat) : Nat := LV K o g h fun k e => B3 ^ (16 * e + k)

theorem LV_digits (K o g h : Nat) (hK : K ≤ 30) (ho : o ≤ 4) (hg : g ≤ 4)
    (φ : Nat → Nat → Nat) (h0 : ∀ k e, 8 < e → φ k e = 0) :
    LV K o g h φ = S (List.range 144) fun j => LVp K o g h / B3 ^ j % B3 * φ (j % 16) (j / 16) := by
  obtain ⟨l, hl, hk⟩ := LV_lin K o g h
  have h1 := LV_one_lt K o g h hK ho hg
  rw [hl] at h1
  simp only [Nat.mul_one] at h1
  have e1 : LVp K o g h = S l fun t => t.1 * B3 ^ (16 * t.2.2 + t.2.1) := hl _
  rw [hl φ, e1]
  have e2 : S l (fun t => t.1 * φ t.2.1 t.2.2) =
      S l fun t => t.1 * (fun j => φ (j % 16) (j / 16)) (16 * t.2.2 + t.2.1) := by
    apply S_congr; intro t ht
    have := hk t ht
    simp only
    by_cases h8 : 8 < t.2.2
    · rw [h0 _ _ h8, h0 _ _ (by omega)]
    · rw [show (16 * t.2.2 + t.2.1) % 16 = t.2.1 by omega,
        show (16 * t.2.2 + t.2.1) / 16 = t.2.2 by omega]
  rw [e2, S_group l (List.range 144) List.nodup_range (fun t => 16 * t.2.2 + t.2.1) (fun t => t.1)
    (fun j => φ (j % 16) (j / 16))]
  · apply S_congr; intro j _
    rw [S_digit l (fun t => t.1) (fun t => 16 * t.2.2 + t.2.1) B3 j h1]
  · intro t ht
    have := hk t ht
    by_cases h8 : 8 < t.2.2
    · right; show _ * φ _ _ = 0; rw [h0 _ _ (by omega), Nat.mul_zero]
    · left; rw [List.mem_range]; omega

/-! ## Factored form -/

def kN (n : Nat) : Nat := 16 * (n - 2) + n
def kQ (n : Nat) : Nat := 16 * (n - 1) + n
def kB (b s : Nat) : Nat := 16 * (b - 2 + s) + b

/-- Bishops on `N` positions. -/
def Hp (N : Nat) : Nat := Bsum N fun b s => B3 ^ kB b s

/-- Queens, rooks and bishops on `len` positions. -/
def Fp (H : Nat → Nat) (len o g : Nat) : Nat :=
  S (List.range 10) fun q => ch (len - o - g) q * (B3 ^ kQ q *
    S (List.range (g + 1)) fun z => ch g z *
      S (List.range 11) fun v => ch (len - o - g - q) v * (B3 ^ kN (z + v) * H (len - q - v - g)))

def Ep (F : Nat → Nat → Nat → Nat) (K o g h : Nat) : Nat :=
  S (List.range (o + 1)) fun x => ch o x * S (List.range (g + 1)) fun y => ch g y *
    S (List.range 11) fun w => ch (K - o - g - h) w *
      (B3 ^ kN (x + y + w) * F (K - (x + y + w)) (o - x) (g - y))

theorem LVp_eq (K o g h : Nat) : LVp K o g h = Ep (Fp Hp) K o g h := by
  unfold LVp LV Ep Fp Hp Bsum
  simp only [← S_mul_left]
  apply S_congr; intro x _
  apply S_congr; intro y _
  apply S_congr; intro w _
  apply S_congr; intro q _
  apply S_congr; intro z _
  apply S_congr; intro v _
  apply S_congr; intro b _
  apply S_congr; intro s _
  have : 16 * exk b s q (z + v) (x + y + w) + (x + y + w + q + (z + v) + b) =
      kN (x + y + w) + (kQ q + (kN (z + v) + kB b s)) := by
    unfold exk kN kQ kB; omega
  rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  generalize B3 ^ kN (x + y + w) = p1
  generalize B3 ^ kQ q = p2
  generalize B3 ^ kN (z + v) = p3
  generalize B3 ^ kB b s = p4
  ac_rfl

/-! ## All class sizes at once -/

/-- Class sizes as one index. -/
def oOf (j : Nat) : Nat := j / 45
def gOf (j : Nat) : Nat := j / 9 % 5
def hOf (j : Nat) : Nat := j % 9

/-- Weight that turns the letter condition into a comparison with a constant. -/
def lam (K j : Nat) : Nat :=
  if oOf j + gOf j + hOf j ≤ K then
    4 ^ (oOf j + gOf j) * 8 ^ hOf j * (3 ^ (8 - (oOf j + gOf j)) * 7 ^ (8 - hOf j)) else 0

/-- Own men, by number and excess. -/
def Ao (N eo : Nat) : Nat := if N < 16 then A N (16 * eo + N) else 0

/-- Coefficients for `k` enemy men with excess `e`, packed over the class sizes in base `C`. -/
def EJ (E : Nat → Nat) (K C key : Nat) : Nat :=
  S (List.range 225) fun j => lam K j * (E j / B3 ^ key % B3) * C ^ j

/-- Both excesses. -/
def UJ (ej : Nat → Nat) (K e eo : Nat) : Nat :=
  S (List.range 16) fun k => ej (16 * e + k) * Ao (K - k) eo

def XJ (u : Nat → Nat → Nat) (c : Color) (a b m K : Nat) : Nat :=
  S (List.range 9) fun e => S (List.range 9) fun eo => if cnd c a b m K e eo then u e eo else 0

theorem ownV_eq (c : Color) (a b m K k e : Nat) :
    ownV c a b m K k e = S (List.range 9) fun eo =>
      Ao (K - k) eo * if cnd c a b m K e eo then 1 else 0 := by
  unfold ownV ownS Ao
  by_cases h : K - k < 16
  · simp only [h, ite_true]
  · simp only [h, ite_false, Nat.zero_mul, S_zero]

theorem XJ_eq (E : Nat → Nat) (K C : Nat) (c : Color) (a b m : Nat) (hK : K ≤ 30)
    (hE : ∀ j < 225, E j = LVp K (oOf j) (gOf j) (hOf j)) :
    XJ (UJ (EJ E K C) K) c a b m K = S (List.range 225) fun j =>
      lam K j * LV K (oOf j) (gOf j) (hOf j) (ownV c a b m K) * C ^ j := by
  have h1 : ∀ j ∈ List.range 225,
      lam K j * LV K (oOf j) (gOf j) (hOf j) (ownV c a b m K) * C ^ j =
      S (List.range 9) fun e => S (List.range 9) fun eo => S (List.range 16) fun k =>
        if cnd c a b m K e eo then lam K j * (E j / B3 ^ (16 * e + k) % B3) * C ^ j * Ao (K - k) eo
        else 0 := by
    intro j hj
    rw [List.mem_range] at hj
    rw [LV_digits K _ _ _ hK (by unfold oOf; omega) (by unfold gOf; omega) _
      (fun k e he => ownV_zero c a b m K k e he), ← hE j hj, show 144 = 16 * 9 from rfl,
      S_range_mul, ← S_mul_left, ← S_mul_right]
    apply S_congr; intro e _
    rw [S_comm (List.range 9) (List.range 16), ← S_mul_left, ← S_mul_right]
    apply S_congr; intro k hk
    rw [List.mem_range] at hk
    rw [show (16 * e + k) % 16 = k by omega, show (16 * e + k) / 16 = e by omega, ownV_eq,
      ← S_mul_left, ← S_mul_left, ← S_mul_right]
    apply S_congr; intro eo _
    split
    · rw [Nat.mul_one]; ac_rfl
    · simp
  rw [S_congr h1]
  clear h1
  unfold XJ UJ EJ
  generalize List.range 225 = R1
  generalize List.range 9 = R2
  generalize List.range 16 = R3
  rw [S_comm R1 R2]
  apply S_congr; intro e _
  rw [S_comm R1 R2]
  apply S_congr; intro eo _
  rw [S_comm R1 R3]
  by_cases h : cnd c a b m K e eo = true
  · simp only [h, ite_true]
    apply S_congr; intro k _
    rw [← S_mul_right]
  · simp [h, S_zero]

theorem pow_split (b : Nat) {n m : Nat} (h : m ≤ n) : b ^ n = b ^ m * b ^ (n - m) := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

/-- The bound on letterings follows from a comparison of digits. -/
theorem letter_of_digits (E : Nat → Nat) (K C : Nat) (c : Color) (a b m cc : Nat) (hK : K ≤ 30)
    (hE : ∀ j < 225, E j = LVp K (oOf j) (gOf j) (hOf j))
    (hC : XJ (UJ (EJ E K 1) K) c a b m K < C)
    (hd : ∀ j < 225, XJ (UJ (EJ E K C) K) c a b m K / C ^ j % C ≤ cc * (3 ^ 8 * 7 ^ 8))
    (o g h : Nat) (ho : o ≤ 4) (hg : g ≤ 4) (hh : h ≤ 8) (hs : o + g + h ≤ K) :
    LV K o g h (ownV c a b m K) * (4 ^ (o + g) * 8 ^ h) ≤ cc * (3 ^ (o + g) * 7 ^ h) := by
  let j := (o * 5 + g) * 9 + h
  have hj : j < 225 := by simp only [j]; omega
  have e1 : oOf j = o := by simp only [oOf, j]; omega
  have e2 : gOf j = g := by simp only [gOf, j]; omega
  have e3 : hOf j = h := by simp only [hOf, j]; omega
  have h1 := hd j hj
  rw [XJ_eq E K 1 c a b m hK hE] at hC
  simp only [Nat.one_pow, Nat.mul_one] at hC
  rw [XJ_eq E K C c a b m hK hE, S_digit _ _ _ C j hC] at h1
  have h2 := S_ite_eq (List.range 225) List.nodup_range j
    (fun j => lam K j * LV K (oOf j) (gOf j) (hOf j) (ownV c a b m K))
  have h3 : (fun x => if x = j then lam K x * LV K (oOf x) (gOf x) (hOf x) (ownV c a b m K) else 0) =
      fun x => if j = x then lam K x * LV K (oOf x) (gOf x) (hOf x) (ownV c a b m K) else 0 := by
    funext x; by_cases h : x = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]
  rw [h3, h2, ite_eq_left (List.mem_range.2 hj)] at h1
  rw [e1, e2, e3] at h1
  have hl : lam K j = 4 ^ (o + g) * 8 ^ h * (3 ^ (8 - (o + g)) * 7 ^ (8 - h)) := by
    unfold lam; rw [e1, e2, e3, ite_eq_left hs]
  rw [hl] at h1
  have hp : 0 < 3 ^ (8 - (o + g)) * 7 ^ (8 - h) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [pow_split 3 (show o + g ≤ 8 by omega), pow_split 7 hh] at h1
  calc _ = 4 ^ (o + g) * 8 ^ h * (3 ^ (8 - (o + g)) * 7 ^ (8 - h)) *
        LV K o g h (ownV c a b m K) := by ac_rfl
    _ ≤ _ := h1
    _ = _ := by ac_rfl

end Chess.Count
