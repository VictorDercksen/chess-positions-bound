import ChessBound.CountMask
/-!
# Digits of packed numbers

`Dg β x g`: the digits of `x` in base `2 ^ β` are the values of `g`. The lemmas say how the operations of the
evaluation act on the digits.
-/

namespace Chess.R5
open Count

/-- Digit `i` of `x` in base `2 ^ β`. -/
def dig (β x i : Nat) : Nat := x / (2 ^ β) ^ i % 2 ^ β

def Dg (β x : Nat) (g : Nat → Nat) : Prop := ∀ i, dig β x i = g i

theorem Dg.self (β x : Nat) : Dg β x (dig β x) := fun _ => rfl

theorem two_le_pow {β : Nat} (hβ : 1 ≤ β) : 2 ≤ 2 ^ β := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ β := Nat.pow_le_pow_right (by decide) hβ

theorem Dg.lt {β x : Nat} {g : Nat → Nat} (h : Dg β x g) (i : Nat) : g i < 2 ^ β := by
  rw [← h i]; exact Nat.mod_lt _ (Nat.two_pow_pos β)

theorem Dg.congr {β x : Nat} {g g' : Nat → Nat} (h : Dg β x g) (e : ∀ i, g i = g' i) : Dg β x g' :=
  fun i => (h i).trans (e i)

theorem Dg.inj {β x y : Nat} {g : Nat → Nat} (hβ : 1 ≤ β) (h : Dg β x g) (h' : Dg β y g) : x = y :=
  eq_of_digits (two_le_pow hβ) fun j => (h j).trans (h' j).symm

/-- Digits beyond the size of a number vanish. -/
theorem dig_big {β x n : Nat} (h : x < (2 ^ β) ^ n) {i : Nat} (hi : n ≤ i) : dig β x i = 0 := by
  unfold dig
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (Nat.two_pow_pos β) hi)), Nat.zero_mod]

theorem lt_base_pow {β : Nat} (hβ : 1 ≤ β) (x : Nat) : x < (2 ^ β) ^ x :=
  Nat.lt_pow_self (by have := two_le_pow hβ; omega)

/-- A number with digits `g` is the packed sum, for every sufficiently large length. -/
theorem Dg.sum {β x n : Nat} {g : Nat → Nat} (hβ : 1 ≤ β) (h : Dg β x g) (hn : x < (2 ^ β) ^ n) :
    x = S (List.range n) fun j => g j * (2 ^ β) ^ j := by
  apply eq_of_digits (two_le_pow hβ)
  intro j
  rw [digits_range g (2 ^ β) h.lt n j]
  split
  · exact h j
  · rename_i hj; exact dig_big hn (by omega)

theorem Dg.of_sum {β n : Nat} (g : Nat → Nat) (hg : ∀ i, g i < 2 ^ β) (h0 : ∀ i, n ≤ i → g i = 0) :
    Dg β (S (List.range n) fun j => g j * (2 ^ β) ^ j) g := by
  intro i
  unfold dig
  rw [digits_range g (2 ^ β) hg n i]
  split
  · rfl
  · exact (h0 i (by omega)).symm

theorem Dg.zero (β : Nat) : Dg β 0 fun _ => 0 := by
  intro i; simp [dig]

theorem Dg.add {β x y : Nat} {g h : Nat → Nat} (hβ : 1 ≤ β) (hx : Dg β x g) (hy : Dg β y h)
    (hs : ∀ i, g i + h i < 2 ^ β) : Dg β (x + y) fun i => g i + h i := by
  have h1 : x < (2 ^ β) ^ (x + y) := Nat.lt_of_lt_of_le (lt_base_pow hβ x)
    (Nat.pow_le_pow_right (Nat.two_pow_pos β) (by omega))
  have h2 : y < (2 ^ β) ^ (x + y) := Nat.lt_of_lt_of_le (lt_base_pow hβ y)
    (Nat.pow_le_pow_right (Nat.two_pow_pos β) (by omega))
  have e : ∀ n, x = S (List.range n) (fun j => g j * (2 ^ β) ^ j) →
      y = S (List.range n) (fun j => h j * (2 ^ β) ^ j) →
      x + y = S (List.range n) fun j => (g j + h j) * (2 ^ β) ^ j := by
    intro n e1 e2
    rw [S_congr (g := fun j => g j * (2 ^ β) ^ j + h j * (2 ^ β) ^ j) (fun j _ => Nat.add_mul _ _ _),
      S_add, ← e1, ← e2]
  rw [e _ (hx.sum hβ h1) (hy.sum hβ h2)]
  apply Dg.of_sum _ hs
  intro i hi
  rw [← hx i, ← hy i, dig_big h1 hi, dig_big h2 hi]

theorem Dg.mul {β x : Nat} {g : Nat → Nat} (hβ : 1 ≤ β) (hx : Dg β x g) (c : Nat)
    (hs : ∀ i, g i * c < 2 ^ β) : Dg β (x * c) fun i => g i * c := by
  have h1 := lt_base_pow hβ x
  have e : x * c = S (List.range x) fun j => (g j * c) * (2 ^ β) ^ j := by
    rw [S_congr (g := fun j => g j * (2 ^ β) ^ j * c) (fun j _ => by ac_rfl), S_mul_right,
      ← hx.sum hβ h1]
  rw [e]
  apply Dg.of_sum _ hs
  intro i hi
  rw [← hx i, dig_big h1 hi, Nat.zero_mul]

theorem Dg.mul' {β x : Nat} {g : Nat → Nat} (hβ : 1 ≤ β) (hx : Dg β x g) (c : Nat)
    (hs : ∀ i, c * g i < 2 ^ β) : Dg β (c * x) fun i => c * g i := by
  rw [Nat.mul_comm]
  exact (hx.mul hβ c (fun i => by rw [Nat.mul_comm]; exact hs i)).congr fun i => Nat.mul_comm _ _

/-- Shift down by `t` digits. -/
theorem Dg.shr {β x : Nat} {g : Nat → Nat} (hx : Dg β x g) (t : Nat) :
    Dg β (x >>> (β * t)) fun i => g (i + t) := by
  intro i
  show _ = g (i + t)
  rw [← hx (i + t)]
  unfold dig
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_mul, ← Nat.pow_add, Nat.add_comm t i]

/-- Shift up by `t` digits. -/
theorem Dg.shl {β x : Nat} {g : Nat → Nat} (hx : Dg β x g) (t : Nat) :
    Dg β (x <<< (β * t)) fun i => if t ≤ i then g (i - t) else 0 := by
  intro i
  have hp : 0 < (2 ^ β) ^ t := Nat.pow_pos (Nat.two_pow_pos β)
  unfold dig
  dsimp only
  rw [Nat.shiftLeft_eq, Nat.pow_mul]
  split
  · rename_i h
    rw [← hx (i - t)]; unfold dig
    have : (2 ^ β) ^ i = (2 ^ β) ^ t * (2 ^ β) ^ (i - t) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hp]
  · rename_i h
    have : (2 ^ β) ^ t = 2 ^ β * (2 ^ β) ^ (t - i - 1) * (2 ^ β) ^ i := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
    rw [this, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (Nat.two_pow_pos β)),
      ← Nat.mul_assoc, Nat.mul_comm x, Nat.mul_assoc, Nat.mul_mod_right]

/-- A number whose digits are 0 or `2 ^ β - 1` works as a mask. -/
theorem Dg.land {β x m : Nat} {g : Nat → Nat} {q : Nat → Bool} (hx : Dg β x g)
    (hm : Dg β m fun i => if q i then 2 ^ β - 1 else 0) :
    Dg β (x &&& m) fun i => if q i then g i else 0 := by
  intro i
  have h1 := hx i
  have h2 := hm i
  unfold dig at h1 h2 ⊢
  rw [← Nat.pow_mul] at h1 h2 ⊢
  dsimp only at h2 ⊢
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, h1, h2]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hx.lt i)]
  · rw [Nat.and_zero]

/-- Division of every digit by `2 ^ s`, followed by the mask `2 ^ (β - s) - 1` in every digit below `n`. -/
theorem Dg.sdiv {β x m s : Nat} {g : Nat → Nat} (hs : s ≤ β) (hx : Dg β x g) {n : Nat}
    (hm : Dg β m fun i => if i < n then 2 ^ (β - s) - 1 else 0) :
    Dg β ((x >>> s) &&& m) fun i => if i < n then g i / 2 ^ s else 0 := by
  intro i
  have h1 := hx i
  have h2 := hm i
  unfold dig at h1 h2 ⊢
  rw [← Nat.pow_mul] at h1 h2 ⊢
  dsimp only at h2 ⊢
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, h2]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.sub_le β s)), ← h1,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ s), ← Nat.div_div_eq_div_mul]
    have e : 2 ^ β = 2 ^ s * 2 ^ (β - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self]
  · rw [Nat.and_zero]

end Chess.R5
