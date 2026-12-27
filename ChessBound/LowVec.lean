/-!
# Vectors of counts packed in one natural number

`rd V q` is the field number `q` of `V`; each field has 128 bits. The kernel works on
such numbers with fast integer arithmetic, so a whole table is updated by a few operations.
-/

namespace Chess.Low

def bt : Nat := 128
def BB : Nat := 2 ^ 128

theorem BB_pos : 0 < BB := by decide

def rd (V q : Nat) : Nat := (V >>> (bt * q)) % BB

theorem rd_eq (V q : Nat) : rd V q = V / BB ^ q % BB := by
  simp [rd, BB, bt, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- The fields `f s, ..., f (s + n - 1)`. -/
def pack (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | d + 1, s, n =>
    if n = 0 then 0 else if n = 1 then f s % BB
    else pack f d s (n / 2) + (pack f d (s + n / 2) (n - n / 2)) <<< (bt * (n / 2))

theorem pack_lt (f : Nat → Nat) : ∀ d s n, pack f d s n < BB ^ n
  | 0, _, n => Nat.pow_pos BB_pos
  | d + 1, s, n => by
    simp only [pack]
    split
    · exact Nat.pow_pos BB_pos
    · split
      · subst_vars; rw [Nat.pow_one]; exact Nat.mod_lt _ BB_pos
      · have h1 := pack_lt f d s (n / 2)
        have h2 := pack_lt f d (s + n / 2) (n - n / 2)
        have e : (2 : Nat) ^ (bt * (n / 2)) = BB ^ (n / 2) := by simp [BB, bt, Nat.pow_mul]
        rw [Nat.shiftLeft_eq, e]
        have e2 : BB ^ n = BB ^ (n - n / 2) * BB ^ (n / 2) := by
          rw [← Nat.pow_add]; congr 1; omega
        have := Nat.mul_le_mul_right (BB ^ (n / 2)) (Nat.succ_le_of_lt h2)
        rw [Nat.succ_mul] at this
        omega

theorem rd_pack (f : Nat → Nat) : ∀ d s n q, n ≤ 2 ^ d → q < n →
    rd (pack f (d + 1) s n) q = f (s + q) % BB
  | d, s, n, q, hn, hq => by
    simp only [pack]
    split
    · omega
    · split
      · have : q = 0 := by omega
        subst this; simp [rd_eq]
      · cases d with
        | zero => simp at hn; omega
        | succ d =>
          rw [Nat.pow_succ] at hn
          have h1 := pack_lt f (d + 1) s (n / 2)
          have e : (2 : Nat) ^ (bt * (n / 2)) = BB ^ (n / 2) := by simp [BB, bt, Nat.pow_mul]
          rw [Nat.shiftLeft_eq, e, rd_eq]
          by_cases h : q < n / 2
          · have ih := rd_pack f d s (n / 2) q (by omega) h
            rw [rd_eq] at ih
            rw [← ih]
            have e2 : BB ^ (n / 2) = BB ^ q * (BB * BB ^ (n / 2 - q - 1)) := by
              rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
            rw [e2, Nat.mul_left_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos BB_pos),
              Nat.mul_left_comm, Nat.add_mul_mod_self_left]
          · have ih := rd_pack f d (s + n / 2) (n - n / 2) (q - n / 2) (by omega) (by omega)
            rw [rd_eq] at ih
            have e2 : BB ^ q = BB ^ (n / 2) * BB ^ (q - n / 2) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [e2, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos BB_pos),
              Nat.div_eq_of_lt h1, Nat.zero_add, ih]
            congr 2; omega

theorem rd_land (X Y q : Nat) : rd (X &&& Y) q = rd X q &&& rd Y q := by
  simp only [rd, Nat.shiftRight_and_distrib, BB, Nat.and_mod_two_pow]

theorem rd_shift (V w q : Nat) : rd (V >>> (bt * w)) q = rd V (q + w) := by
  simp only [rd, ← Nat.shiftRight_add, ← Nat.mul_add, Nat.add_comm]

theorem rd_lt (V q : Nat) : rd V q < BB := Nat.mod_lt _ BB_pos

/-- The sum of two vectors, or zero if some field is too large. `H` holds the top bits. -/
def vadd (H X Y : Nat) : Nat := if (X ||| Y) &&& H = 0 then X + Y else 0

theorem half_of_land {x : Nat} (hx : x < BB) (h : x &&& 2 ^ 127 = 0) : x < 2 ^ 127 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases e : i = 127
  · subst e
    have := congrArg (fun z => Nat.testBit z 127) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
      (by omega)))

theorem low_sum {X Y : Nat} : ∀ q, (∀ i, i < q → rd X i < 2 ^ 127 ∧ rd Y i < 2 ^ 127) →
    X % BB ^ q + Y % BB ^ q < BB ^ q
  | 0, _ => by simp [Nat.mod_one]
  | q + 1, h => by
    have ih := low_sum q fun i hi => h i (by omega)
    obtain ⟨h1, h2⟩ := h q (by omega)
    rw [rd_eq] at h1 h2
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.pow_succ]
    have h3 : X / BB ^ q % BB + Y / BB ^ q % BB + 1 ≤ BB := by
      have : BB = 2 ^ 127 + 2 ^ 127 := by decide
      omega
    have := Nat.mul_le_mul_left (BB ^ q) h3
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
    omega

theorem rd_vadd {H X Y Q q : Nat} (hH : ∀ i, i < Q → rd H i = 2 ^ 127) (hq : q < Q) :
    rd (vadd H X Y) q ≤ rd X q + rd Y q := by
  unfold vadd
  split
  · rename_i h
    have g : ∀ i, i < Q → rd X i < 2 ^ 127 ∧ rd Y i < 2 ^ 127 := by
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
