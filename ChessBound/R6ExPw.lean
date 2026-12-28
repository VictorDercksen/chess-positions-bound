import ChessBound.R6ExTab
/-!
# Exact constants, part 7: the letters of `M` on class vectors, packed by size

`PW tb (Iu u) b0 b1 x0 x1 E` has a digit for every class vector with `u` officers. One number of the data holds these digits for all nine `E`;
`pw_eq` says how to read it, `PWn` is the formula with which the kernel checks it.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-- Largest number of class vectors of one size. -/
abbrev Nb : Nat := 75

/-- Class vectors with `u` officers, from position `a` on. -/
def Jr (a c : Nat) : List (Nat × Iv) := (List.range c).map fun j => (j, iv (a + j))

section
variable (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)

theorem rg_S {α : Type} (l : List α) (lo hi : Nat) (f : Nat → α → Nat) :
    rg lo hi (fun j => S l (f j)) = S l fun e => rg lo hi fun j => f j e := by
  unfold rg; simp only [Sr_eq]; exact S_comm _ _ _

theorem rg_mul (lo hi c : Nat) (f : Nat → Nat) : rg lo hi (fun j => f j * c) = rg lo hi f * c := by
  unfold rg; simp only [Sr_eq]; exact S_mul_right _ _ _

/-- All `E` in one number, with base `Q`. -/
noncomputable def tE (Q : Nat) (o0 o1 g h x0 x1 _E : Nat) : Nat := S (List.range 9) fun E => tb o0 o1 g h x0 x1 E * Q ^ E

theorem PWi_lin (Q : Nat) (i : Iv) (b0 b1 x0 x1 : Nat) :
    PWi (tE tb Q) i b0 b1 x0 x1 0 = S (List.range 9) fun E => PWi tb i b0 b1 x0 x1 E * Q ^ E := by
  unfold PWi tE
  simp only [Nat.mul_eq, ← S_mul_left, rg_S]
  apply S_congr; intro E _
  rw [← rg_mul]
  congr 1; funext r3
  rw [← rg_mul]
  congr 1; funext r4
  simp only [Nat.mul_assoc]

theorem PW_lin (Q : Nat) (J : List (Nat × Iv)) (b0 b1 x0 x1 : Nat) :
    PW (tE tb Q) J b0 b1 x0 x1 0 = S (List.range 9) fun E => PW tb J b0 b1 x0 x1 E * Q ^ E := by
  unfold PW
  simp only [Sr_eq, Nat.mul_eq, Nat.pow_eq, PWi_lin, ← S_mul_right]
  rw [S_comm]
  apply S_congr; intro E _
  apply S_congr; intro x _
  exact Nat.mul_right_comm _ _ _

theorem PW_Jr (a c b0 b1 x0 x1 E : Nat) :
    PW tb (Jr a c) b0 b1 x0 x1 E = S (List.range c) fun j => PWi tb (iv (a + j)) b0 b1 x0 x1 E * Bx ^ j := by
  unfold PW Jr
  rw [Sr_eq, S_map]; rfl

theorem PWi_lt (ho : okIs = true) (ht : ∀ o0 o1 g h x0 x1 E, tb o0 o1 g h x0 x1 E < 2 ^ 40) {k : Nat} (hk : k < 675) (b0 b1 x0 x1 E : Nat) :
    PWi tb (iv k) b0 b1 x0 x1 E < Bx := by
  have := List.all_eq_true.1 ho k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at this
  obtain ⟨_, _, a3, a4, a5, a6, a7⟩ := this
  have a3 := Nat.le_of_ble_eq_true a3
  rw [PWi_eq tb _ (Nat.le_of_ble_eq_true a4) (Nat.le_of_ble_eq_true a5) (Nat.le_of_ble_eq_true a6) (Nat.le_of_ble_eq_true a7)]
  generalize iv k = i at a3
  have h1 : (S (List.range (i.o0 + 1)) fun r1 => S (List.range (i.o1 + 1)) fun r2 => S (List.range (i.g + 1)) fun r3 =>
      S (List.range (i.h + 1)) fun r4 => if r1 + r3 = b0 ∧ r2 + r4 = b1 then ch i.o0 r1 * (ch i.o1 r2 * (ch i.g r3 * ch i.h r4)) *
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) x0 x1 E else 0) ≤
      S (List.range (i.o0 + 1)) fun r1 => ch i.o0 r1 * S (List.range (i.o1 + 1)) fun r2 => ch i.o1 r2 * S (List.range (i.g + 1)) fun r3 => ch i.g r3 *
        S (List.range (i.h + 1)) fun r4 => ch i.h r4 * 2 ^ 40 := by
    simp only [← S_mul_left]
    apply S_mono; intro r1 _
    apply S_mono; intro r2 _
    apply S_mono; intro r3 _
    apply S_mono; intro r4 _
    split
    · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (ht _ _ _ _ _ _ _))) (Nat.le_of_eq ?_)
      generalize (2 : Nat) ^ 40 = z; ac_rfl
    · exact Nat.zero_le _
  refine Nat.lt_of_le_of_lt h1 ?_
  simp only [S_mul_right]
  have h2 : ∀ n, S (List.range (n + 1)) (ch n) ≤ 2 ^ n := fun n => S_ch_le _ _
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul (h2 _) (Nat.mul_le_mul (h2 _) (Nat.mul_le_mul (h2 _) (Nat.mul_le_mul_right _ (h2 _))))) ?_
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, Bx_eq]
  exact Nat.pow_lt_pow_right (by decide) (by unfold Iv.s at a3; omega)

/-- Reads the digits for `E` and puts them in their place. -/
noncomputable def pwr (P a E : Nat) : Nat := Nat.shiftLeft (Nat.mod (Nat.shiftRight P (Nat.mul 6000 E)) (Nat.pow Bx Nb)) (Nat.mul 80 a)

theorem pw_eq (ho : okIs = true) (ht : ∀ o0 o1 g h x0 x1 E, tb o0 o1 g h x0 x1 E < 2 ^ 40) {u a c : Nat}
    (hI : Iu u = (Jr a c).map fun x => (a + x.1, x.2)) (hc : c ≤ Nb) (ha : a + c ≤ 675) {b0 b1 x0 x1 E : Nat} (hE : E < 9) :
    pwr (PW (tE tb (Bx ^ Nb)) (Jr a c) b0 b1 x0 x1 0) a E = PW tb (Iu u) b0 b1 x0 x1 E := by
  have hlt : ∀ E, PW tb (Jr a c) b0 b1 x0 x1 E < Bx ^ Nb := by
    intro E
    rw [PW_Jr]
    have h1 : (S (List.range c) fun j => PWi tb (iv (a + j)) b0 b1 x0 x1 E * Bx ^ j) =
        S (List.range c) fun j => (if j < c then PWi tb (iv (a + j)) b0 b1 x0 x1 E else 0) * Bx ^ j := by
      apply S_congr; intro j hj; rw [ite_eq_left (List.mem_range.1 hj)]
    rw [h1]
    refine Nat.lt_of_lt_of_le (digits_lt _ Bx (fun j => ?_) c) (Nat.pow_le_pow_right Bx_pos hc)
    split
    · exact PWi_lt tb ho ht (by omega) _ _ _ _ _
    · exact Bx_pos
  have e1 : PW tb (Iu u) b0 b1 x0 x1 E = PW tb (Jr a c) b0 b1 x0 x1 E * Bx ^ a := by
    rw [hI]
    unfold PW
    rw [Sr_eq, Sr_eq, S_map, ← S_mul_right]
    apply S_congr; intro x _
    show PWi tb x.2 b0 b1 x0 x1 E * Bx ^ (a + x.1) = PWi tb x.2 b0 b1 x0 x1 E * Bx ^ x.1 * Bx ^ a
    rw [Nat.pow_add, Nat.mul_comm (Bx ^ a), Nat.mul_assoc]
  have e2 : (2 : Nat) ^ (6000 * E) = (Bx ^ Nb) ^ E := by
    rw [Bx_eq, ← Nat.pow_mul, ← Nat.pow_mul]; exact congrArg (fun x => 2 ^ x) (show 6000 * E = 80 * (75 * E) by omega)
  have e3 : (2 : Nat) ^ (80 * a) = Bx ^ a := by rw [Bx_eq, ← Nat.pow_mul]
  rw [PW_lin, e1]
  show ((S (List.range 9) fun E => PW tb (Jr a c) b0 b1 x0 x1 E * (Bx ^ Nb) ^ E) >>> (6000 * E) % Bx ^ Nb) <<< (80 * a) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, e2, e3, digits_range _ _ hlt 9 E, ite_eq_left hE]

end

end Chess.R5.T.Ex
