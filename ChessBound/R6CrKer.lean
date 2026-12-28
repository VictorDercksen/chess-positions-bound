import ChessBound.R6CfEnd
import ChessBound.R6IfaceE
/-!
# Castling: the certificate with any table `W` for the letters of `D`

Copy of the parts of `R5TableKer`, `R6TabKer`, `R6TabChk`, `R6TabEnd` that use the table `wdP`, with `W` instead (written by `research/r6t/gcr.py`). `gw W` reads the digits.
-/

namespace Chess.R5.T.Typ.Cr
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

noncomputable def gw (W : List Nat) (F k e : Nat) : Nat := nth W 0 F / (2 ^ 32) ^ (9 * k + e) % 2 ^ 32

theorem gw_lt (W : List Nat) (F k E : Nat) : gw W F k E < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem gw_16 {W : List Nat} (hl : W.length = 16) (F k E : Nat) (h : 16 ≤ F) : gw W F k E = 0 := by
  unfold gw; rw [nth_len _ _ _ (by omega)]; simp

/-! ## The part of `D` -/

noncomputable def wdB (W : List Nat) (F k : Nat) : Nat := Sr (List.range 9) fun e => Nat.mul (gw W F k e) (CC ^ e)

/-- Vectors with `u` classes, `r` of the men go to `M`, `F` men of `D` without a class. -/
noncomputable def PD (W : List Nat) (u r F : Nat) : Nat := Sr (vsl u) fun v =>
  Nat.mul (Nat.mul (lamD v) (B ^ v)) (SrIf (ent (tri v)) (fun y => Nat.beq y.2.2 r) fun y => Nat.mul y.1 (wdB W F (ix y.2.1)))

/-- Specification of the table of auxiliary numbers. -/
def PDok (W : List Nat) (T : List (List (List Nat))) : Prop := ∀ g u r, g < 32 → u < 17 → r < 17 →
  nth (nth (nth T [] g) [] u) 0 r = if u ≤ g + r ∧ g + r - u < 16 then PD W u r (g + r - u) else 0

noncomputable def chkPD (W : List Nat) (T : List (List (List Nat))) (F u : Nat) : Bool :=
  (List.range (u + 1)).all fun r => Nat.beq (nth (nth (nth T [] (F + u - r)) [] u) 0 r) (PD W u r F)

theorem PD_eq {W : List Nat} (u r F : Nat) : PD W u r F = S (vsl u) fun v => S (ent (tri v)) fun y =>
    if y.2.2 = r then lamD v * y.1 * wdB W F (ix y.2.1) * B ^ v else 0 := by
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

theorem PD_big {W : List Nat} {u r F : Nat} (h : u < r) : PD W u r F = 0 := by
  rw [PD_eq]
  apply S_eq_zero; intro v hv
  apply S_eq_zero; intro y hy
  apply ite_eq_right
  have h1 := (ent_mem hy).1
  have h2 := (List.mem_filter.1 hv).2
  rw [beq_iff] at h2
  unfold sz at h2; omega

theorem PDok_of {W : List Nat} {T : List (List (List Nat))} (h0 : chkPD0 T = true) (h : ∀ F < 16, ∀ u < 17, chkPD W T F u = true) : PDok W T := by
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

theorem Xn_eq {W : List Nat} (m F s : Nat) : Xn (gw W) m F s = S (List.range (min m 16 + 1)) fun u => S (List.range 17) fun r =>
    if r ≤ F then ch (m - u) (F - r) * PD W u r (s + (m - u - (F - r))) else 0 := by
  have h1 : Xn (gw W) m F s = S (List.range 225) fun v => S (ent (tri v)) fun y =>
      if sz v ≤ m then (if y.2.2 ≤ F then ch (m - sz v) (F - y.2.2) *
        (lamD v * y.1 * wdB W (s + (m - sz v - (F - y.2.2))) (ix y.2.1) * B ^ v) else 0) else 0 := by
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
        (lamD v * y.1 * wdB W (s + (m - sz v - (F - y.2.2))) (ix y.2.1) * B ^ v) else 0) else 0) =
      (fun u v => if u ≤ m then S (List.range 17) fun r => if r ≤ F then ch (m - u) (F - r) * S (ent (tri v)) (fun y =>
        if y.2.2 = r then lamD v * y.1 * wdB W (s + (m - u - (F - r))) (ix y.2.1) * B ^ v else 0) else 0 else 0) (sz v) v := by
    intro v hv
    rw [List.mem_range] at hv
    simp only
    by_cases hm : sz v ≤ m
    · simp only [ite_eq_left hm]
      rw [S_key (ent (tri v)) (fun y => y.2.2) 17 (fun y hy => by
        have := (ent_mem hy).1; have := sz_le v hv; unfold sz at this; omega) fun r y =>
          if r ≤ F then ch (m - sz v) (F - r) * (lamD v * y.1 * wdB W (s + (m - sz v - (F - r))) (ix y.2.1) * B ^ v) else 0]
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
        if y.2.2 = r then lamD v * y.1 * wdB W (s + (m - u - (F - r))) (ix y.2.1) * B ^ v else 0) else 0 else 0]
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

theorem PD_16 {W : List Nat} (hl : W.length = 16) {u r F : Nat} (h : 16 ≤ F) : PD W u r F = 0 := by
  rw [PD_eq]
  apply S_eq_zero; intro v _
  apply S_eq_zero; intro y _
  have : wdB W F (ix y.2.1) = 0 := by
    unfold wdB; rw [Sr_eq]; apply S_eq_zero; intro e _; rw [gw_16 hl _ _ _ h]; exact Nat.zero_mul _
  rw [this]; simp

theorem Xt_eq {W : List Nat} (hT : PDok W T) (hTl : T.length ≤ 32) (hl : W.length = 16) {m F s : Nat} (hm : m ≤ 30) (hF : F < 16) :
    Xt T m F s = Xn (gw W) m F s := by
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
def XOk (W : List Nat) (X : List (List Nat)) (m : Nat) : Prop := ∀ s < 17, ∀ F < 16, nth (nth X [] s) 0 F = Xn (gw W) m F s

theorem XOk_of {W : List Nat} (hT : PDok W T) (hTl : T.length ≤ 32) (hl : W.length = 16) {X : List (List Nat)} {m : Nat} (hm : m ≤ 30)
    (h : ∀ s < 17, chkX T X m s = true) : XOk W X m := by
  intro s hs F hF
  have := List.all_eq_true.1 (h s hs) F (List.mem_range.2 hF)
  rw [beq_iff] at this
  rw [this, Xt_eq hT hTl hl hm hF]

end


/-! ## Rows -/

theorem Uq_eq {W : List Nat} {P : List Nat} {X : List (List Nat)} {m : Nat} (hX : XOk W X m) (hc : chkP0 P = true) {v E : Nat} (hv : v < 225)
    (hE : E < 9) : Uq P X (sz v) v E =
      S (List.range 9) fun e => (S (List.range 225) fun j => uval (cfP P) (gw W) m v E e j * B ^ j) * CC ^ e := by
  rw [← U_eq (cfP P) (gw W) (cfP_16 P)]
  unfold Uq
  rw [Sr_eq]
  apply S_congr; intro s hs
  rw [List.mem_range] at hs
  rw [dot_eq (PMp P v s E) _ 16 (dgs_ok _ _).1]
  apply S_congr; intro F hF
  rw [List.mem_range] at hF
  rw [PMp_ok hc hv hE hF]
  rw [hX s (by have := sz_le v hv; omega) F hF]


/-- The digits of a row. -/
theorem rowE_eq {W : List Nat} {P : List Nat} {X : List (List Nat)} {m : Nat} (hX : XOk W X m) (hc : chkP0 P = true) {v : Nat} (hv : v < 225)
    (hm : m + sz v ≤ 30) (es : List Nat) (h8 : ∀ E ∈ es, E ≤ 8) (e : Nat) (he : e + es.length ≤ 9) :
    rowE (Udq P X (sz v) v) es e = S (List.range 225) fun j => along (fun E e => uval (cfP P) (gw W) m v E e j) es e * B ^ j := by
  induction es generalizing e with
  | nil => symm; simp only [along, Nat.zero_mul, S_zero]; rfl
  | cons E es ih =>
    show nth (nth (Udq P X (sz v) v) [] E) 0 e + rowE (Udq P X (sz v) v) es (e + 1) = _
    simp only [List.length_cons] at he
    have hE := h8 E List.mem_cons_self
    rw [ih (fun x hx => h8 x (List.mem_cons_of_mem _ hx)) (e + 1) (by omega)]
    unfold Udq
    rw [nth_map _ _ (by omega), nth_map _ _ (by omega)]
    rw [blk_eq, Uq_eq hX hc hv (by omega), row_digit (cfP P) (gw W) (cfP_lt hc) (gw_lt W) hm _ (by omega), ← S_add]
    apply S_congr; intro j _
    simp only [along]; rw [Nat.add_mul]

/-- What the check gives: a bound for every `tm`, `td` and `j`. -/
theorem chkR_ok {W : List Nat} {c : Ct} {X : List (List Nat)} {m v n : Nat} {T : List (List Nat × Nat × Nat)} (hX : XOk W X m) (hc : chkP0 c.P = true)
    (hv : v < 225) (hm : m + sz v ≤ 30) (hT : T.all (fun t => okE t.1) = true) (h : chkR c X (sz v) v n T = true)
    {t : List Nat × Nat × Nat} (ht : t ∈ T) {tm td j : Nat} (htm : tm < 6) (htd : td < 6) (hj : j < 225) (h1 : lmt tm j = true)
    (h2 : lmt td v = true) :
    along (fun E e => uval (cfP c.P) (gw W) m v E e j) t.1 0 ≤ (if td < 3 then t.2.1 else t.2.2) * Qv c (R6.grp6 tm) v n td := by
  have h8 := List.all_eq_true.1 hT t ht
  unfold okE at h8
  rw [Bool.and_eq_true, List.all_eq_true] at h8
  have hl := Nat.le_of_ble_eq_true h8.1
  have h8 : ∀ E ∈ t.1, E ≤ 8 := fun E hE => Nat.le_of_ble_eq_true (h8.2 E hE)
  have hb : ∀ j, along (fun E e => if j < 225 then uval (cfP c.P) (gw W) m v E e j else 0) t.1 0 < 2 ^ 143 := fun j => by
    refine Nat.lt_of_le_of_lt (along_lt (K := 2 ^ 134) (fun E e => ?_) _ _) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by decide))
    split
    · rename_i hj; exact uval_le _ (gw W) (cfP_lt hc) (gw_lt W) hm E e j hj
    · exact Nat.zero_le _
  have e1 : rowE (Udq c.P X (sz v) v) t.1 0 = S (List.range 225) fun j =>
      along (fun E e => if j < 225 then uval (cfP c.P) (gw W) m v E e j else 0) t.1 0 * B ^ j := by
    rw [rowE_eq hX hc hv hm t.1 h8 0 (by omega)]
    apply S_congr; intro j hj
    rw [List.mem_range] at hj
    simp only [hj, ite_true]
  obtain ⟨hE, hI⟩ := tst_ok h t ht
  by_cases h3 : td < 3
  · rw [ite_eq_left h3]
    have hbE : (lmt 0 v || (lmt 1 v || lmt 2 v)) = true := by
      rcases (show td = 0 ∨ td = 1 ∨ td = 2 by omega) with rfl | rfl | rfl <;> simp [h2]
    have h4 := hE hbE
    rw [e1] at h4
    have h5 := one_ok hb h4 hj
    simp only [hj, ite_true] at h5
    refine Nat.le_trans h5 (Nat.mul_le_mul_left _ (Nat.le_trans (gq_le htm h1 fun g => qmin c [0, 1, 2] g v n) ?_))
    exact mnl_le (ok := fun t => lmt t v) (φ := Qv c (R6.grp6 tm) v n)
      (by rcases (show td = 0 ∨ td = 1 ∨ td = 2 by omega) with rfl | rfl | rfl <;> simp) h2
  · rw [ite_eq_right h3]
    have h4 := hI rfl
    rw [e1] at h4
    have h5 := one_ok hb h4 hj
    simp only [hj, ite_true] at h5
    refine Nat.le_trans h5 (Nat.mul_le_mul_left _ (Nat.le_trans (gq_le htm h1 fun g => qmin c [3, 4, 5] g v n) ?_))
    exact mnl_le (ok := fun t => lmt t v) (φ := Qv c (R6.grp6 tm) v n)
      (by rcases (show td = 3 ∨ td = 4 ∨ td = 5 by omega) with rfl | rfl | rfl <;> simp) h2

end Chess.R5.T.Typ.Cr
