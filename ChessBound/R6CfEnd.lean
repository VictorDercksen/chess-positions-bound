import ChessBound.R6CfTup
import ChessBound.R6TabEnd
import ChessBound.R6TabCt
/-!
# Colour-free table for the new constants: certificates (`cert_main` as in `R6TabEnd`, for a list `tl` and constants `c6N`)

`cS`, `cA`, `cB`, `cQ` with the factors for shapes that are good in both colors, `dS`, ... with those for the others.
-/

namespace Chess.R5.T.Typ.Cf
open Count Typ
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-- All rows of a certificate. -/
def Rows (tl : TL) (c : Ct) : Prop := ∀ m ≤ 26, ∃ X, XOk X m ∧ ∀ v < 225, m + sz v + c.μ ≤ 26 →
  chkR c X (sz v) v (m + sz v + c.μ) (nth tl [] (m + sz v + c.μ)) = true

theorem cert_main {tl : TL} {ex : Bool} (htl : ∀ n < 27, chkTl tl ex n = true) {c : Ct} (hP : chkP0 c.P = true) (hm : chkMonoP c.P = true) (hT : Tp (liftK (cfP c.P)) (liftK wf)) (hR : Rows tl c)
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} (hF : R6.Few6 tm td l)
    (hg : R6.dbl6 l ≤ R6.fre6 l) {α β : Nat} {W : Nat → List Of → Nat}
    (hW : ∀ X E, (∀ x ∈ X, x ∈ l) → E ≤ 8 → Lim (kd (X.map fl2)) → α * W E X ≤ β * liftK (cfP c.P) (kd (X.map fl2)) E)
    (hW0 : ∀ X E, E + 7 < X.length + c.μ → W E X = 0)
    (hDs : ∀ Y E, (∀ x ∈ Y, x ∈ l) → E ≤ 8 → Lim (km (Y.map fl2)) → wdx E Y ≤ S (List.range (E + 1)) (liftK wf (km (Y.map fl2))))
    {a b f : Nat} (h30 : l.length + c.μ + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b)
    (hG : 2 * a + 2 * b + (l.length + c.μ) ≤ 38 + f) (hex : exB (l.length + c.μ) a b f = ex) :
    α * SP W (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ)))) (38 + f - (2 * a + 2 * b + (l.length + c.μ))) l *
        (c.den * 2 ^ 20 * (8 * c.D) ^ l.length) ≤
      β * (R6.c6N td (l.length + c.μ) a b f * (c.num * nth (nth (nth c.fac [] (R6.grp6 tm)) [] td) 0 (l.length + c.μ) *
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
  obtain ⟨t, ht, c1, c2, c3⟩ := tl_cov (htl (l.length + c.μ) (by omega)) ha hb hfa hfb h30 hG (by omega) hex
  have hk := chkR_ok hX hP v1 (by omega) (tl_okE (htl _ (by omega))) hrow ht htm htd v2 q2 q1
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
      have := List.all_eq_true.1 (tl_okE (htl (l.length + c.μ) (by omega))) t ht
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
  have hc6 : (if td < 3 then t.2.1 else t.2.2) ≤ R6.c6N td (l.length + c.μ) a b f := by
    rw [c6_eq]; split <;> assumption
  have hfin := weightsC c (F := F) v2
    (Nat.le_trans hcov (Nat.le_trans hk (Nat.mul_le_mul_right _ hc6)))
  rw [show sz (ix i) + sz (ix j) + F = l.length by omega, t1, t2] at hfin
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hs (Nat.mul_le_mul_left _ h5))) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hfin

abbrev woS : List Nat := [915, 895, 880, 875, 860, 855]
abbrev whS : List Nat := [952, 940, 935, 930, 923, 920]

abbrev cS : Ct := ⟨cmS, 0, 1, 1, 1000, woS, whS, R6.fX⟩
abbrev cA : Ct := ⟨cmA, 2, 40, 1, 64, wo2, wh2, R6.mX⟩
abbrev cB : Ct := ⟨cmB, 2, 122, 100, 64, wo2, wh2, R6.mX⟩
abbrev cQ : Ct := ⟨cmQ, 1, 740, 100, 64, wo2, wh2, R6.mX⟩
abbrev dS : Ct := ⟨cmS, 0, 1, 1, 1000, woS, whS, R6.fXB⟩
abbrev dA : Ct := ⟨cmA, 2, 40, 1, 64, wo2, wh2, R6.mXB⟩
abbrev dB : Ct := ⟨cmB, 2, 122, 100, 64, wo2, wh2, R6.mXB⟩
abbrev dQ : Ct := ⟨cmQ, 1, 740, 100, 64, wo2, wh2, R6.mXB⟩

/-- The vectors of a list. -/
noncomputable def chkL (tl : TL) (c : Ct) (X : List (List Nat)) (m : Nat) (vs : List Nat) : Bool :=
  vs.all fun v => chkR c X (sz v) v (m + sz v + c.μ) (nth tl [] (m + sz v + c.μ))

theorem chkL_app {tl : TL} {c : Ct} {X : List (List Nat)} {m : Nat} {q r : List Nat} (h : chkL tl c X m q = true) (h' : chkL tl c X m r = true) :
    chkL tl c X m (q ++ r) = true := by unfold chkL at *; rw [List.all_append, h, h']; rfl

theorem chkL_ok {tl : TL} {c : Ct} {X : List (List Nat)} {m : Nat} {vs : List Nat} (h : chkL tl c X m vs = true) (hc : covV m c.μ vs = true) :
    ∀ v < 225, m + sz v + c.μ ≤ 26 → chkR c X (sz v) v (m + sz v + c.μ) (nth tl [] (m + sz v + c.μ)) = true := by
  intro v hv hm
  have h1 := List.all_eq_true.1 hc v (List.mem_range.2 hv)
  rw [Nat.ble_eq_true_of_le hm] at h1
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff] at h1
  obtain ⟨w, hw, rfl⟩ := h1
  exact List.all_eq_true.1 h v hw

end Chess.R5.T.Typ.Cf
