import ChessBound.R6TabTup
import ChessBound.R6TabTy
/-!
# Table for typed squares, part 8: from a certificate to the inequality for good shapes

`cert_main`: if the rows of a certificate `c` are checked, the sum over the splits (`SP`) is bounded by constant, factor and weights.
-/

namespace Chess.R5.T.Typ
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

/-- The sum over the splits, `W` for the letters of `M`. -/
def SP (W : Nat → List Of → Nat) (A M C : Nat) (l : List Of) : Nat :=
  S (spl l) fun p => S (pi (p.2.map fun _ => K4)) fun v =>
    if noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ M then W (min A (C - ex1 (p.2.zip v))) p.1 else 0

/-! ## Too many men -/

theorem len_ex1 (z : List (Of × Kind)) (hz : ∀ y ∈ z, y.2 ∈ K4) : z.length ≤ ex1 z + 7 := by
  have e : ex1 z = exS 0 0 0 0 0 (z.map fun y => ((y.1.m, y.1.dark), y.2)) := by
    simp only [exS, ex1, List.countP_map, Function.comp_def, Nat.zero_add]
  have := (len_exS (z.map fun y => ((y.1.m, y.1.dark), y.2)) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hz x hx).1
  rw [List.length_map] at this
  omega

theorem pi_K4o (X : List Of) : ∀ u ∈ pi (X.map fun _ => K4), (∀ k ∈ u, k ∈ K4) ∧ u.length = X.length := by
  intro u hu
  refine ⟨?_, by simpa using length_of_mem_pi hu⟩
  have := pi_K4' (X.map fun x => (x.m, x.dark)) u (by rw [List.map_map]; exact hu)
  exact this

theorem wm_zero {E : Nat} {X : List Of} (h : E + 7 < X.length) : wm E X = 0 := by
  unfold wm
  apply S_eq_zero; intro u hu
  obtain ⟨h1, h2⟩ := pi_K4o X u hu
  apply ite_eq_right
  rintro ⟨_, h3⟩
  have := len_ex1 (X.zip u) fun y hy => h1 _ (List.of_mem_zip hy).2
  rw [List.length_zip, h2] at this; omega

theorem wm2_zero {mk : List R6.Mark} (hK : okK (mk.map (·.1)) = true) {E : Nat} {X : List Of} (h : E + 7 < X.length + mk.length) :
    wm2 mk E X = 0 := by
  unfold wm2
  apply S_eq_zero; intro u hu
  obtain ⟨h1, h2⟩ := pi_K4o X u hu
  apply S_eq_zero; intro κ hκ
  have h4 := pi_K4 hK κ hκ
  have h5 : κ.length = mk.length := by simpa using length_of_mem_pi hκ
  apply ite_eq_right
  rintro ⟨_, h3⟩
  have := len_ex1 (X.zip u ++ mz mk κ) fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact h1 _ (List.of_mem_zip hy).2
    · unfold mz at hy; obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy; exact h4 _ (List.of_mem_zip hw).2
  have h6 : (mz mk κ).length = mk.length := by unfold mz; rw [List.length_map, List.length_zip, h5, Nat.min_self]
  rw [List.length_append, List.length_zip, h2, h6] at this; omega

theorem SP_zero {W : Nat → List Of → Nat} {μ A M C : Nat} {l : List Of} (hW : ∀ X E, E + 7 < X.length + μ → W E X = 0)
    (hM : M ≤ C) (h : C + 14 < l.length + μ) : SP W A M C l = 0 := by
  unfold SP
  apply S_eq_zero; intro p hp
  apply S_eq_zero; intro v hv
  split
  · rename_i h1
    obtain ⟨h2, h3⟩ := pi_K4o p.2 v hv
    have h4 := len_ex1 (p.2.zip v) fun y hy => h2 _ (List.of_mem_zip hy).2
    rw [List.length_zip, h3] at h4
    have h5 := spl_length hp
    apply hW; omega
  · rfl

/-! ## Weights -/

/-- Weights at `D`'s king from the lists of a certificate. -/
noncomputable def qC (c : Ct) (td : Nat) : Fl → Nat | .n => c.D | .h => nth c.wh 0 td | _ => nth c.wo 0 td

theorem weightsC (c : Ct) {T k v w F td n g : Nat} (hw : w < 225)
    (h : lamD w * T ≤ k * Qv c g v n td) :
    T * (c.den * 2 ^ 20 * (8 * c.D) ^ (sz v + sz w + F)) ≤
      k * (c.num * nth (nth (nth c.fac [] g) [] td) 0 n * wG R6.wM (qC c td) (canon (tri v) (tri w) F)) := by
  unfold Qv at h
  generalize nth (nth (nth c.fac [] g) [] td) 0 n = φ at *
  rw [wG_canon]
  simp only [R6.wM, qC]
  generalize nth c.wo 0 td = wo at *
  generalize nth c.wh 0 td = wh at *
  unfold sz sz3 tri
  simp only
  have h1 : lamD w * T * (c.den * 2 ^ 20 * c.D ^ (v / 45 + v / 9 % 5 + v % 9)) ≤
      k * (c.num * φ * (wo ^ (v / 45 + v / 9 % 5) * wh ^ (v % 9)) * (3 ^ 8 * 7 ^ 8)) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  clear h
  unfold lamD at h1
  generalize c.den = den at *
  generalize c.num = num at *
  generalize c.D = D at *
  generalize v / 45 = a1 at *
  generalize v / 9 % 5 = a2 at *
  generalize v % 9 = a3 at *
  have hq1 : w / 45 + w / 9 % 5 ≤ 8 := by omega
  have hq2 : w % 9 ≤ 8 := by omega
  generalize w / 45 = b1 at *
  generalize w / 9 % 5 = b2 at *
  generalize w % 9 = b3 at *
  have e3 : (3 : Nat) ^ 8 = 3 ^ (b1 + b2) * 3 ^ (8 - (b1 + b2)) := by rw [← Nat.pow_add]; congr 1; omega
  have e7 : (7 : Nat) ^ 8 = 7 ^ b3 * 7 ^ (8 - b3) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e3, e7] at h1
  have hK : 0 < 3 ^ (8 - (b1 + b2)) * 7 ^ (8 - b3) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have h2 : T * (4 ^ (b1 + b2) * 8 ^ b3 * (den * 2 ^ 20 * D ^ (a1 + a2 + a3))) ≤
      k * (num * φ * (wo ^ (a1 + a2) * wh ^ a3) * (3 ^ (b1 + b2) * 7 ^ b3)) := by
    apply Nat.le_of_mul_le_mul_right _ hK
    calc _ = 4 ^ (b1 + b2) * 8 ^ b3 * (3 ^ (8 - (b1 + b2)) * 7 ^ (8 - b3)) * T * (den * 2 ^ 20 * D ^ (a1 + a2 + a3)) := by ac_rfl
      _ ≤ _ := h1
      _ = _ := by ac_rfl
  have h3 := Nat.mul_le_mul_right (8 ^ (a1 + a2 + a3) * ((2 * D) ^ (b1 + b2) * D ^ b3 * (8 * D) ^ F)) h2
  calc T * (den * 2 ^ 20 * (8 * D) ^ (a1 + a2 + a3 + (b1 + b2 + b3) + F))
      = T * (den * 2 ^ 20 * ((8 * D) ^ (a1 + a2 + a3) * ((4 * (2 * D)) ^ (b1 + b2) * (8 * D) ^ b3) * (8 * D) ^ F)) := by
        rw [show 4 * (2 * D) = 8 * D by omega, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    _ = T * (4 ^ (b1 + b2) * 8 ^ b3 * (den * 2 ^ 20 * D ^ (a1 + a2 + a3))) *
          (8 ^ (a1 + a2 + a3) * ((2 * D) ^ (b1 + b2) * D ^ b3 * (8 * D) ^ F)) := by
        rw [Nat.mul_pow 8 D (a1 + a2 + a3), Nat.mul_pow 4 (2 * D), Nat.mul_pow 8 D b3]; ac_rfl
    _ ≤ _ := h3
    _ = _ := by
        rw [show 6 = 3 * 2 from rfl]
        simp only [Nat.pow_add, Nat.mul_pow]; ac_rfl

theorem lim6_le {t : Nat} (ht : t < 6) : R6.lim6 t .o ≤ 4 ∧ R6.lim6 t .g ≤ 4 ∧ R6.lim6 t .h ≤ 8 := by
  have : ∀ t < 6, R6.lim6 t .o ≤ 4 ∧ R6.lim6 t .g ≤ 4 ∧ R6.lim6 t .h ≤ 8 := by decide
  exact this t ht

/-! ## The certificate -/

/-- All rows of a certificate. -/
def Rows (c : Ct) : Prop := ∀ m ≤ 26, ∃ X, XOk X m ∧ ∀ v < 225, m + sz v + c.μ ≤ 26 →
  chkR c X (sz v) v (m + sz v + c.μ) (nth tl [] (m + sz v + c.μ)) = true

theorem lmt_ok {t : Nat} {i : Nat × Nat × Nat} {v : Nat} (hv : tri v = i) (h1 : i.1 ≤ R6.lim6 t .o) (h2 : i.2.1 ≤ R6.lim6 t .g)
    (h3 : i.2.2 ≤ R6.lim6 t .h) : lmt t v = true := by
  subst hv
  unfold lmt
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le h3⟩

theorem cert_main {c : Ct} (hP : chkP0 c.P = true) (hm : chkMonoP c.P = true) (hT : Tp (liftK (cfP c.P)) (liftK wf)) (hR : Rows c)
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} (hF : R6.Few6 tm td l)
    (hg : R6.dbl6 l ≤ R6.fre6 l) {α β : Nat} {W : Nat → List Of → Nat}
    (hW : ∀ X E, (∀ x ∈ X, x ∈ l) → E ≤ 8 → Lim (kd (X.map fl2)) → α * W E X ≤ β * liftK (cfP c.P) (kd (X.map fl2)) E)
    (hW0 : ∀ X E, E + 7 < X.length + c.μ → W E X = 0)
    (hDs : ∀ Y E, (∀ x ∈ Y, x ∈ l) → E ≤ 8 → Lim (km (Y.map fl2)) → wdx E Y ≤ S (List.range (E + 1)) (liftK wf (km (Y.map fl2))))
    {a b f : Nat} (h30 : l.length + c.μ + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b)
    (hG : 2 * a + 2 * b + (l.length + c.μ) ≤ 38 + f) :
    α * SP W (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ)))) (38 + f - (2 * a + 2 * b + (l.length + c.μ))) l *
        (c.den * 2 ^ 20 * (8 * c.D) ^ l.length) ≤
      β * (R6.c6 td (l.length + c.μ) a b f * (c.num * nth (nth (nth c.fac [] (R6.grp6 tm)) [] td) 0 (l.length + c.μ) *
        wG R6.wM (qC c td) (l.map fl2))) := by
  by_cases h0 : 38 + f - (2 * a + 2 * b + (l.length + c.μ)) + 14 < l.length + c.μ
  · rw [SP_zero hW0 (Nat.min_le_right _ _) h0, Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
  have ek : ∀ f, km (l.map fl2) f = l.countP fun x => decide (x.m = f) := by intro f; unfold km; rw [List.countP_map]; rfl
  have ed : ∀ f, kd (l.map fl2) f = l.countP fun x => decide (x.d = f) := by intro f; unfold kd; rw [List.countP_map]; rfl
  obtain ⟨m1, m2, m3⟩ := lim6_le htm
  obtain ⟨d1, d2, d3⟩ := lim6_le htd
  have k1 := hF.m .o (by decide); have k2 := hF.m .g (by decide); have k3 := hF.m .h (by decide)
  have k4 := hF.d .o (by decide); have k5 := hF.d .g (by decide); have k6 := hF.d .h (by decide)
  rw [← ek] at k1 k2 k3
  rw [← ed] at k4 k5 k6
  have h3 : Lim (km (l.map fl2)) := ⟨by omega, by omega, by omega⟩
  have h4 : Lim (kd (l.map fl2)) := ⟨by omega, by omega, by omega⟩
  have hd : dbl (l.map fl2) ≤ fre (l.map fl2) := by
    unfold dbl fre; rw [List.countP_map, List.countP_map]; exact hg
  have hs := split_le_TT hT (α := α) (β := β) (A := 8 - a) (M := min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))))
    (C := 38 + f - (2 * a + 2 * b + (l.length + c.μ))) (by omega) (by omega) l hW hDs h3 h4
  obtain ⟨F, e1, e2, h5⟩ := TT_norm hT (A := 8 - a) (M := min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))))
    (C := 38 + f - (2 * a + 2 * b + (l.length + c.μ))) (by omega) (by omega) (l.map fl2) hd h3 h4
  rw [List.length_map] at e1
  rw [← e2 R6.wM (qC c td)]
  generalize hi : tr3 (kd (l.map fl2)) = i at *
  generalize hj : tr3 (km (l.map fl2)) = j at *
  obtain ⟨t1, v1⟩ := tri_ix (i := i) (F := 0) (by rw [← hi]; exact h4)
  obtain ⟨t2, v2⟩ := tri_ix (i := j) (F := 0) (by rw [← hj]; exact h3)
  have s1 : sz (ix i) = sz3 i := by unfold sz; rw [t1]
  have s2 : sz (ix j) = sz3 j := by unfold sz; rw [t2]
  have q1 : lmt td (ix i) = true := lmt_ok t1 (by rw [← hi]; exact k4) (by rw [← hi]; exact k5) (by rw [← hi]; exact k6)
  have q2 : lmt tm (ix j) = true := lmt_ok t2 (by rw [← hj]; exact k1) (by rw [← hj]; exact k2) (by rw [← hj]; exact k3)
  obtain ⟨X, hX, hrow⟩ := hR (sz (ix j) + F) (by omega)
  have hrow := hrow (ix i) v1 (by omega)
  have hn : sz (ix j) + F + sz (ix i) + c.μ = l.length + c.μ := by omega
  rw [hn] at hrow
  obtain ⟨t, ht, c1, c2, c3⟩ := tl_cov (n := l.length + c.μ) (by omega) ha hb hfa hfb h30 hG (by omega)
  have hk := chkR_ok hX hP v1 (by omega) (tl_okE (by omega)) hrow ht htm htd v2 q2 q1
  have hlen : c.P.length ≤ 225 := by unfold chkP0 at hP; rw [Bool.and_eq_true] at hP; exact Nat.le_of_ble_eq_true hP.1
  have hcov := covL_ok (φ := fun E e => uval (cfP c.P) wf (sz (ix j) + F) (ix i) E e (ix j)) (fun E E' e hE hE' => by
    unfold uval T1
    split
    · apply Nat.mul_le_mul_left
      apply S_mono; intro x _
      apply Nat.mul_le_mul_left
      apply S_mono; intro y _
      apply Nat.mul_le_mul_left
      apply S_mono; intro s _
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact cfP_mono hlen hm _ _ _ _ hE hE'
    · exact Nat.le_refl _) t.1 (fun E hE => by
      have := List.all_eq_true.1 (tl_okE (n := l.length + c.μ) (by omega)) t ht
      unfold okE at this
      rw [Bool.and_eq_true, List.all_eq_true] at this
      exact Nat.le_of_ble_eq_true (this.2 E hE)) 0 _ c3
  have hu : (S (List.range (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))) + 1)) fun e =>
      uval (cfP c.P) wf (sz (ix j) + F) (ix i) (min (8 - a) (38 + f - (2 * a + 2 * b + (l.length + c.μ)) - (0 + e))) (0 + e) (ix j)) =
      lamD (ix j) * TT (liftK (cfP c.P)) (liftK wf) (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))))
        (38 + f - (2 * a + 2 * b + (l.length + c.μ))) (canon i j F) := by
    rw [TT_T1, ← S_mul_left]
    apply S_congr; intro e _
    unfold uval
    rw [ite_eq_left (by omega), t1, t2, Nat.add_sub_cancel_left, Nat.zero_add]
  rw [hu] at hcov
  have hc6 : (if td < 3 then t.2.1 else t.2.2) ≤ R6.c6 td (l.length + c.μ) a b f := by
    rw [c6_eq]; split <;> assumption
  have hfin := weightsC c (F := F) v2
    (Nat.le_trans hcov (Nat.le_trans hk (Nat.mul_le_mul_right _ hc6)))
  rw [show sz (ix i) + sz (ix j) + F = l.length by omega, t1, t2] at hfin
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hs (Nat.mul_le_mul_left _ h5))) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hfin

end Chess.R5.T.Typ
