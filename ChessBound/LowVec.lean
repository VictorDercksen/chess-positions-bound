/-!
# Vectors of counts packed in one natural number

`rd V q` is the field number `q` of `V`; each field has 96 bits. The kernel works on
such numbers with fast integer arithmetic, so a whole table is updated by a few operations.
-/

namespace Chess.Low

def bt : Nat := 96
def BB : Nat := 2 ^ 96

theorem BB_pos : 0 < BB := by decide

def rd (V q : Nat) : Nat := (V >>> (bt * q)) % BB

/-- `f n`, but the kernel first computes the numeral `n`. -/
def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

theorem rd_eq (V q : Nat) : rd V q = V / BB ^ q % BB := by
  simp [rd, BB, bt, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Joining two vectors, the first with `a` fields. -/
theorem rd_app {X : Nat} (Y : Nat) {a : Nat} (hX : X < BB ^ a) (q : Nat) :
    rd (X + Y <<< (bt * a)) q = if q < a then rd X q else rd Y (q - a) := by
  have e : (2 : Nat) ^ (bt * a) = BB ^ a := by simp [BB, bt, Nat.pow_mul]
  rw [Nat.shiftLeft_eq, e, rd_eq]
  split
  · have e2 : BB ^ a = BB ^ q * (BB * BB ^ (a - q - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [rd_eq, e2, Nat.mul_left_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos BB_pos),
      Nat.mul_left_comm, Nat.add_mul_mod_self_left]
  · have e2 : BB ^ q = BB ^ a * BB ^ (q - a) := by rw [← Nat.pow_add]; congr 1; omega
    rw [rd_eq, e2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos BB_pos),
      Nat.div_eq_of_lt hX, Nat.zero_add]

theorem app_lt {X Y a c : Nat} (hX : X < BB ^ a) (hY : Y < BB ^ c) :
    X + Y <<< (bt * a) < BB ^ (a + c) := by
  have e : (2 : Nat) ^ (bt * a) = BB ^ a := by simp [BB, bt, Nat.pow_mul]
  rw [Nat.shiftLeft_eq, e, Nat.add_comm a c, Nat.pow_add]
  have := Nat.mul_le_mul_right (BB ^ a) (Nat.succ_le_of_lt hY)
  rw [Nat.succ_mul] at this
  omega

/-- `n` copies of the block `p` of `w` fields. The recursion halves `n`, so that the kernel
meets only few different terms. -/
def rep (p w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, n =>
    if n = 0 then 0 else if n = 1 then p
    else rep p w d (n / 2) + rep p w d (n - n / 2) <<< (bt * (w * (n / 2)))

theorem rep_lt {p w : Nat} (hp : p < BB ^ w) : ∀ d n, rep p w d n < BB ^ (w * n)
  | 0, _ => Nat.pow_pos BB_pos
  | d + 1, n => by
    simp only [rep]
    split
    · exact Nat.pow_pos BB_pos
    · split
      · subst_vars; simpa using hp
      · have := app_lt (rep_lt hp d (n / 2)) (rep_lt hp d (n - n / 2))
        rw [← Nat.mul_add] at this
        rwa [show n / 2 + (n - n / 2) = n by omega] at this

theorem rd_rep {p w : Nat} (hp : p < BB ^ w) (hw : 0 < w) : ∀ d n q, n ≤ 2 ^ d → q < w * n →
    rd (rep p w (d + 1) n) q = rd p (q % w)
  | d, n, q, hn, hq => by
    simp only [rep]
    split
    · subst_vars; simp at hq
    · split
      · subst_vars; rw [Nat.mod_eq_of_lt (by simpa using hq)]
      · cases d with
        | zero => simp at hn; omega
        | succ d =>
          rw [Nat.pow_succ] at hn
          rw [rd_app _ (rep_lt hp (d + 1) (n / 2))]
          split
          · rename_i h; exact rd_rep hp hw d (n / 2) q (by omega) h
          · rename_i h
            have e : w * n = w * (n / 2) + w * (n - n / 2) := by
              rw [← Nat.mul_add]; congr 1; omega
            rw [rd_rep hp hw d (n - n / 2) (q - w * (n / 2)) (by omega) (by omega)]
            congr 1
            exact Nat.sub_mul_mod (by omega)

/-- `n` fields with all bits set. -/
def ones (n : Nat) : Nat := rep (BB - 1) 1 25 n

theorem ones_lt (n : Nat) : ones n < BB ^ n := by
  have := rep_lt (p := BB - 1) (w := 1) (by decide) 25 n
  rwa [Nat.one_mul] at this

theorem rd_ones {n q : Nat} (hn : n ≤ 2 ^ 24) : rd (ones n) q = if q < n then BB - 1 else 0 := by
  split
  · rename_i h
    rw [ones, rd_rep (by decide) (by decide) 24 n q hn (by omega), Nat.mod_one]; decide
  · rw [rd_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (ones_lt n)
      (Nat.pow_le_pow_right BB_pos (by omega)))]; rfl

/-- All bits are set in the fields `q < w * r * k` whose digit `q / w % r` is in `[a, a + n)`. -/
def digits (w r k a n : Nat) : Nat := rep (0 + ones (w * n) <<< (bt * (w * a))) (w * r) 25 k

theorem rd_digits {w r k a n q : Nat} (hw : 0 < w) (hr : a + n ≤ r) (hr0 : 0 < r)
    (hk : w * r * k ≤ 2 ^ 24) (hq : q < w * r * k) :
    rd (digits w r k a n) q = if a ≤ q / w % r ∧ q / w % r < a + n then BB - 1 else 0 := by
  have hwr : 0 < w * r := Nat.mul_pos hw hr0
  have hk' : k ≤ w * r * k := Nat.le_mul_of_pos_left _ hwr
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hq
    · exact h
  have hwn : w * n ≤ w * r := Nat.mul_le_mul_left _ (by omega)
  have hwn' : w * r ≤ w * r * k := Nat.le_mul_of_pos_right _ hk0
  have h1 : 0 + ones (w * n) <<< (bt * (w * a)) < BB ^ (w * r) := by
    refine Nat.lt_of_lt_of_le (app_lt (Nat.pow_pos BB_pos) (ones_lt _))
      (Nat.pow_le_pow_right BB_pos ?_)
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hr
  rw [digits, rd_rep h1 hwr 24 k q (by omega) hq, rd_app _ (Nat.pow_pos BB_pos),
    rd_ones (by omega), ← Nat.mod_mul_right_div_self]
  generalize q % (w * r) = u
  have e1 : a ≤ u / w ↔ w * a ≤ u := by rw [Nat.le_div_iff_mul_le hw, Nat.mul_comm]
  have e2 : u / w < a + n ↔ u < w * (a + n) := by rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm]
  simp only [e1, e2, Nat.mul_add]
  by_cases h : u < w * a
  · simp [h, rd]; omega
  · rw [ite_eq_right h]
    by_cases h' : u < w * a + w * n
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rd_land (X Y q : Nat) : rd (X &&& Y) q = rd X q &&& rd Y q := by
  simp only [rd, Nat.shiftRight_and_distrib, BB, Nat.and_mod_two_pow]

theorem rd_shift (V w q : Nat) : rd (V >>> (bt * w)) q = rd V (q + w) := by
  simp only [rd, ← Nat.shiftRight_add, ← Nat.mul_add, Nat.add_comm]

theorem rd_xor (X Y q : Nat) : rd (X ^^^ Y) q = rd X q ^^^ rd Y q := by
  simp only [rd, Nat.shiftRight_xor_distrib, BB, Nat.xor_mod_two_pow]

theorem rd_or (X Y q : Nat) : rd (X ||| Y) q = rd X q ||| rd Y q := by
  simp only [rd, Nat.shiftRight_or_distrib, BB, Nat.or_mod_two_pow]

theorem rd_lt (V q : Nat) : rd V q < BB := Nat.mod_lt _ BB_pos

/-- The sum of two vectors, or zero if some field is too large. `H` holds the top bits. -/
def vadd (H X Y : Nat) : Nat :=
  force X fun X => force Y fun Y => if (X ||| Y) &&& H = 0 then X + Y else 0

theorem vadd_eq (H X Y : Nat) : vadd H X Y = if (X ||| Y) &&& H = 0 then X + Y else 0 := by
  simp only [vadd, force_eq]

theorem half_of_land {x : Nat} (hx : x < BB) (h : x &&& 2 ^ 95 = 0) : x < 2 ^ 95 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases e : i = 95
  · subst e
    have := congrArg (fun z => Nat.testBit z 95) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
      (by omega)))

theorem low_sum {X Y : Nat} : ∀ q, (∀ i, i < q → rd X i < 2 ^ 95 ∧ rd Y i < 2 ^ 95) →
    X % BB ^ q + Y % BB ^ q < BB ^ q
  | 0, _ => by simp [Nat.mod_one]
  | q + 1, h => by
    have ih := low_sum q fun i hi => h i (by omega)
    obtain ⟨h1, h2⟩ := h q (by omega)
    rw [rd_eq] at h1 h2
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.pow_succ]
    have h3 : X / BB ^ q % BB + Y / BB ^ q % BB + 1 ≤ BB := by
      have : BB = 2 ^ 95 + 2 ^ 95 := by decide
      omega
    have := Nat.mul_le_mul_left (BB ^ q) h3
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
    omega

theorem rd_vadd {H X Y Q q : Nat} (hH : ∀ i, i < Q → rd H i = 2 ^ 95) (hq : q < Q) :
    rd (vadd H X Y) q ≤ rd X q + rd Y q := by
  rw [vadd_eq]
  split
  · rename_i h
    have g : ∀ i, i < Q → rd X i < 2 ^ 95 ∧ rd Y i < 2 ^ 95 := by
      intro i hi
      have h0 : (X &&& H) ||| (Y &&& H) = 0 := by rw [← Nat.and_or_distrib_right]; exact h
      obtain ⟨hX, hY⟩ := Nat.or_eq_zero_iff.mp h0
      constructor
      · apply half_of_land (rd_lt _ _)
        rw [← hH i hi, ← rd_land, hX]; simp [rd]
      · apply half_of_land (rd_lt _ _)
        rw [← hH i hi, ← rd_land, hY]; simp [rd]
    have low := low_sum q fun i hi => g i (by omega)
    have e : (X + Y) / BB ^ q = X / BB ^ q + Y / BB ^ q := by
      have p : 0 < BB ^ q := Nat.pow_pos BB_pos
      have hx := Nat.div_add_mod X (BB ^ q)
      have hy := Nat.div_add_mod Y (BB ^ q)
      generalize X % BB ^ q = u at *
      generalize Y % BB ^ q = v at *
      generalize BB ^ q = z at *
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm, Nat.mul_add]; omega
      · rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    rw [rd_eq, rd_eq, rd_eq, e, Nat.add_mod]
    exact Nat.mod_le _ _
  · simp [rd]

end Chess.Low
