import ChessBound.R6ExPv
/-!
# Exact constants: comparison of a whole row with its limits

A row is a number `R` whose digits are the numbers of letterings for all class vectors at `D`'s king and all colors of the free officers. For one type `td` of
`D`'s king the limits are `c' * VV`, where `VV` has the weights as digits. With `SB = 2^79 - 1` and `TP = 2^79` at the digits that `td` allows, all of them are
small enough if `R + (SB - c' * VV)` has no digit bit `2^79` there.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Numbers with digits that only depend on the class vector -/

noncomputable def dsum (g : Iv → Nat) : Nat := List.rec 0 (fun i _ ih => Nat.add (g i) (Nat.shiftLeft ih 80)) ISl
noncomputable def repl (x : Nat) : Nat := Sr (List.range 27) fun F0 => Nat.shiftLeft x (Nat.mul sh F0)

theorem dsum_eq (g : Iv → Nat) : dsum g = S (List.range 675) fun k => g (iv k) * Bx ^ k := by
  have h : ∀ L : List Iv, (List.rec 0 (fun i _ ih => Nat.add (g i) (Nat.shiftLeft ih 80)) L : Nat) =
      S (List.range L.length) fun k => g (L.getD k ⟨0, 0, 0, 0⟩) * Bx ^ k := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      show g i + Nat.shiftLeft _ 80 = _
      rw [ih, List.length_cons, S_range_succ']
      show g i + _ <<< 80 = g i * Bx ^ 0 + _
      rw [Nat.pow_zero, Nat.mul_one, Nat.shiftLeft_eq, ← Bx_eq, ← S_mul_right]
      congr 1
      apply S_congr; intro k _
      rw [Nat.pow_succ, Nat.mul_assoc]; rfl
  unfold dsum
  rw [h, ISl_len, iv_fun]

theorem repl_eq (g : Iv → Nat) : repl (dsum g) = Vs fun p => g (iv (p % 675)) := by
  unfold repl Vs
  rw [Sr_eq, show PP = 27 * 675 from rfl, S_range_mul]
  apply S_congr; intro F0 _
  show dsum g <<< (sh * F0) = _
  rw [Nat.shiftLeft_eq, dsum_eq, ← S_mul_right]
  apply S_congr; intro k hk
  rw [List.mem_range] at hk
  show _ = g (iv ((675 * F0 + k) % 675)) * _
  rw [show (675 * F0 + k) % 675 = k by omega, Nat.mul_assoc, e80]

/-! ## Weights and allowed vectors -/

/-- Allowed for a king of type `td`. -/
noncomputable def alw (td : Nat) (i : Iv) : Bool :=
  and (Nat.ble (Nat.add i.o0 i.o1) (R6.lim6 td .o)) (and (Nat.ble i.g (R6.lim6 td .g)) (Nat.ble i.h (R6.lim6 td .h)))

/-- Weight with 26 bits, `q = (line, knight, unit)`. -/
noncomputable def Vd (q : Nat × Nat × Nat) (td : Nat) (i : Iv) : Nat :=
  Bool.rec 0 (Nat.div (Nat.mul (Nat.mul (Nat.pow q.1 (Nat.add i.o0 (Nat.add i.o1 i.g))) (Nat.pow q.2.1 i.h)) 67108864) (Nat.pow q.2.2 i.s)) (alw td i)
noncomputable def Tp1 (td : Nat) (i : Iv) : Nat := Bool.rec 0 604462909807314587353088 (alw td i)
noncomputable def Sb1 (td : Nat) (i : Iv) : Nat := Bool.rec 0 604462909807314587353087 (alw td i)

/-- The row against the limits for one type. -/
noncomputable def cmpR (V Sb Tp c R : Nat) : Bool :=
  and (Nat.ble (Nat.mul c 67108864) 604462909807314587353087) (Nat.beq (Nat.land (Nat.add R (Nat.sub Sb (Nat.mul c V))) Tp) 0)

theorem Vs_and {f g : Nat → Nat} (hf : ∀ p, f p < Bx) (hg : ∀ p, g p < Bx) : Nat.land (Vs f) (Vs g) = Vs fun p => f p &&& g p := by
  show Vs f &&& _ = _
  refine Vs_ext (Nat.lt_of_le_of_lt Nat.and_le_left (Vs_lt hf)) fun p hp => ?_
  have e : ∀ x y : Nat, (x &&& y) / Bx ^ p % Bx = (x / Bx ^ p % Bx) &&& (y / Bx ^ p % Bx) := by
    intro x y
    rw [Bx_eq, ← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rw [e, Vs_dig hf, Vs_dig hg, ite_eq_left hp, ite_eq_left hp]

theorem Vs_zero {f : Nat → Nat} (hf : ∀ p, f p < Bx) (h : Vs f = 0) {p : Nat} (hp : p < PP) : f p = 0 := by
  have := Vs_dig hf p
  rw [h, ite_eq_left hp, Nat.zero_div, Nat.zero_mod] at this
  exact this.symm

theorem Vd_le (q : Nat × Nat × Nat) (hq : q.1 ≤ q.2.2 ∧ q.2.1 ≤ q.2.2 ∧ 0 < q.2.2) (td : Nat) (i : Iv) : Vd q td i ≤ 67108864 := by
  unfold Vd
  cases alw td i with
  | false => exact Nat.zero_le _
  | true =>
    show q.1 ^ (i.o0 + (i.o1 + i.g)) * q.2.1 ^ i.h * 67108864 / q.2.2 ^ i.s ≤ _
    apply Nat.div_le_of_le_mul
    apply Nat.mul_le_mul_right
    refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hq.1 _) (Nat.pow_le_pow_left hq.2.1 _)) (Nat.le_of_eq ?_)
    rw [← Nat.pow_add]; congr 1; unfold Iv.s; omega

theorem cmpR_ok {q : Nat × Nat × Nat} (hq : q.1 ≤ q.2.2 ∧ q.2.1 ≤ q.2.2 ∧ 0 < q.2.2) {td V Sb Tp c : Nat} (hV : V = repl (dsum (Vd q td)))
    (hS : Sb = repl (dsum (Sb1 td))) (hT : Tp = repl (dsum (Tp1 td))) {f : Nat → Nat} (hf : ∀ p, f p < 2 ^ 79) (h : cmpR V Sb Tp c (Vs f) = true)
    {p : Nat} (hp : p < PP) (ha : alw td (iv (p % 675)) = true) : f p ≤ c * Vd q td (iv (p % 675)) := by
  unfold cmpR at h
  have h : (Nat.ble (c * 67108864) 604462909807314587353087 && Nat.beq (Nat.land (Vs f + (Sb - c * V)) Tp) 0) = true := h
  rw [Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := (beq_iff _ _).1 h.2
  rw [hV, hS, hT, repl_eq, repl_eq, repl_eq] at h2
  have hc : ∀ i, c * Vd q td i ≤ 604462909807314587353087 := fun i => Nat.le_trans (Nat.mul_le_mul_left _ (Vd_le q hq td i)) h1
  have hcs : ∀ i, c * Vd q td i ≤ Sb1 td i := by
    intro i
    have := hc i
    unfold Sb1
    cases ha : alw td i with
    | false => unfold Vd; rw [ha]; exact Nat.le_refl _
    | true => exact this
  have hs : ∀ i, Sb1 td i ≤ 604462909807314587353087 := by intro i; unfold Sb1; cases alw td i <;> decide
  have e1 : (Vs fun p => Sb1 td (iv (p % 675))) - c * Vs (fun p => Vd q td (iv (p % 675))) =
      Vs fun p => Sb1 td (iv (p % 675)) - c * Vd q td (iv (p % 675)) := by
    rw [Vs_mulc]
    apply Nat.sub_eq_of_eq_add
    rw [Vs_add]
    apply Vs_congr; intro p _
    exact (Nat.sub_add_cancel (hcs _)).symm
  rw [e1, Vs_add] at h2
  have hB : Bx = 1208925819614629174706176 := rfl
  have b1 : ∀ p, f p + (Sb1 td (iv (p % 675)) - c * Vd q td (iv (p % 675))) < Bx := by
    intro p
    have q1 := hf p
    have q2 := hs (iv (p % 675))
    rw [hB]; omega
  have b2 : ∀ p : Nat, Tp1 td (iv (p % 675)) < Bx := by intro p; unfold Tp1; cases alw td (iv (p % 675)) <;> decide
  rw [Vs_and b1 b2] at h2
  have h3 : (f p + (Sb1 td (iv (p % 675)) - c * Vd q td (iv (p % 675)))) &&& Tp1 td (iv (p % 675)) = 0 :=
    Vs_zero (fun p => Nat.lt_of_le_of_lt Nat.and_le_left (b1 p)) h2 hp
  have e2 : Tp1 td (iv (p % 675)) = 2 ^ 79 := by unfold Tp1; rw [ha]
  have e3 : Sb1 td (iv (p % 675)) = 2 ^ 79 - 1 := by unfold Sb1; rw [ha]
  have b3 := b1 p
  have b4 := hc (iv (p % 675))
  rw [e2] at h3
  rw [e3] at h3 b3
  rw [Bx_eq] at b3
  generalize f p = x at *
  generalize c * Vd q td (iv (p % 675)) = y at *
  -- the bit 79 is 0
  have h4 : (x + (2 ^ 79 - 1 - y)).testBit 79 = false := by
    have := congrArg (fun z => Nat.testBit z 79) h3
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    exact this
  have h5 : x + (2 ^ 79 - 1 - y) < 2 ^ 79 := by
    apply Nat.lt_of_not_le; intro h6
    have h7 := Nat.testBit_two_pow_add_eq (x + (2 ^ 79 - 1 - y) - 2 ^ 79) 79
    rw [Nat.add_sub_cancel' h6, h4, Nat.testBit_lt_two_pow (by omega)] at h7
    cases h7
  omega

end Chess.R5.T.Ex
