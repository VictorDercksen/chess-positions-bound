import ChessBound.R6TabRowS
import ChessBound.R6TabRowA
import ChessBound.R6TabRowB
import ChessBound.R6TabRowQ
import ChessBound.R6TabChkS
import ChessBound.R6TabChkA
import ChessBound.R6TabChkB
import ChessBound.R6TabChkQ
import ChessBound.R5TableChkS
/-!
# Table for typed squares: the result

`tableS1 : R6.TableS1`, `tableS2 : R6.TableS2`.
-/

namespace Chess.R5.T.Typ
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

theorem tpS : Tp (liftK (cfP cmS)) (liftK wf) := tp_ok p0S monoS fAS tb.p2
theorem tpA : Tp (liftK (cfP cmA)) (liftK wf) := tp_ok p0A monoA fAA tb.p2
theorem tpB : Tp (liftK (cfP cmB)) (liftK wf) := tp_ok p0B monoB fAB tb.p2
theorem tpQ : Tp (liftK (cfP cmQ)) (liftK wf) := tp_ok p0Q monoQ fAQ tb.p2

theorem qS_eq {td : Nat} (h : td < 6) (c : Fl) : qC cS td c = R6.wD td c := by
  rcases (show td = 0 ∨ td = 1 ∨ td = 2 ∨ td = 3 ∨ td = 4 ∨ td = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> rfl

theorem q2_eq {P : List Nat} {μ num den : Nat} {fac : List (List (List Nat))} {td : Nat} (h : td < 6) (c : Fl) :
    qC ⟨P, μ, num, den, 64, wo2, wh2, fac⟩ td c = R6.wD2 c := by
  rcases (show td = 0 ∨ td = 1 ∨ td = 2 ∨ td = 3 ∨ td = 4 ∨ td = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> rfl

theorem wG_fl2 (p q : Fl → Nat) (l : List Of) : wG p q (l.map fl2) = (l.map fun x => p x.m * q x.d).prod := by
  unfold wG; rw [List.map_map]; rfl

theorem fac6_eq (tm td n : Nat) : nth (nth (nth R6.fT6 [] (R6.grp6 tm)) [] td) 0 n = R6.fac6 tm td n := by
  simp only [nth_getD]; rfl
theorem mfac6_eq (tm td n : Nat) : nth (nth (nth R6.mT6 [] (R6.grp6 tm)) [] td) 0 n = R6.mfac6 tm td n := by
  simp only [nth_getD]; rfl

theorem cd_mem {c : Bool} {l X : List Of} (h : R6.Col6 c l) (hX : ∀ x ∈ X, x ∈ l) : Cd c X := fun x hx => h.d x (hX x hx)

/-- S1 for good shapes. -/
theorem s1_good {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} {c : Bool} {a b f : Nat} (hF : R6.Few6 tm td l)
    (hC : R6.Col6 c l) (h30 : l.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) (hg : R6.dbl6 l ≤ R6.fre6 l) :
    NN a b f l * (2 ^ 20 * 8000 ^ l.length) ≤ R6.fac6 tm td l.length * R6.c6 td l.length a b f * R6.wt6 td l := by
  obtain ⟨c', hc'⟩ := hC.m
  have h1 := NN_le a b f l ha hb
  by_cases hG : 2 * a + 2 * b + l.length ≤ 38 + f
  · rw [ite_eq_left hG] at h1
    have h2 := cert_main (c := cS) p0S monoS tpS rowsS htm htd hF hg (α := 1) (β := 1) (W := wm)
      (fun X E hX hE hL => by rw [Nat.one_mul, Nat.one_mul]; exact wm1_ok sAS X E c (cd_mem hC hX) hE hL)
      (fun X E h => wm_zero h) (fun Y E hY hE hL => tb.D Y E c' hE (fun x hx => hc' x (hY x hx)) hL)
      (a := a) (b := b) (f := f) (show l.length + 0 + a + b ≤ 30 by omega) ha hb hfa hfb (show 2 * a + 2 * b + (l.length + 0) ≤ 38 + f by omega)
    rw [show l.length + cS.μ = l.length from rfl, show cS.fac = R6.fT6 from rfl, fac6_eq, show cS.num = 1 from rfl, show cS.den = 1 from rfl,
      show 8 * cS.D = 8000 from rfl, wG_fl2, Nat.one_mul, Nat.one_mul, Nat.one_mul, Nat.one_mul] at h2
    simp only [qS_eq htd] at h2
    refine Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_trans h2 (Nat.le_of_eq ?_))
    unfold R6.wt6; ac_rfl
  · rw [ite_eq_right hG] at h1
    rw [Nat.le_zero.1 h1, Nat.zero_mul]; exact Nat.zero_le _

/-- S2 for good shapes, one certificate. -/
theorem s2_cert {P : List Nat} {μ num den sc N r : Nat} {tys : List (List (List Kind) × Nat)}
    (hP : chkP0 P = true) (hm : chkMonoP P = true) (hT : Tp (liftK (cfP P)) (liftK wf)) (hN : μ + N = 16)
    (hR : Rows ⟨P, μ, num, den, 64, wo2, wh2, R6.mT6⟩) (hs : ∀ u < 17, chkU2 P sc N tys u = true)
    {mk : List R6.Mark} (ht : (mk.map (·.1), r) ∈ tys) (hK : okT N (mk.map (·.1)) = true)
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} {c : Bool} {a b f : Nat} (hF : R6.Few6 tm td l)
    (hC : R6.Col6 c l) (hcol : ∀ m ∈ mk, R6.mkCol c m) (h30 : l.length + mk.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a)
    (hfb : f ≤ b) (hg : R6.dbl6 l ≤ R6.fre6 l) :
    sc * R6.NN2 a b f l mk * (den * 2 ^ 20 * 512 ^ l.length) ≤
      r * (R6.c6 td (l.length + mk.length) a b f * (num * R6.mfac6 tm td (l.length + mk.length) * R6.wt62 l)) := by
  obtain ⟨c', hc'⟩ := hC.m
  have hK' := hK
  unfold okT at hK'
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff, List.length_map] at hK'
  have hμ : μ = mk.length := by omega
  subst hμ
  have h1 := NN2_le a b f l mk ha hb
  by_cases hG : 2 * a + 2 * b + (l.length + mk.length) ≤ 38 + f
  · rw [ite_eq_left hG] at h1
    have h2 := cert_main (c := ⟨P, mk.length, num, den, 64, wo2, wh2, R6.mT6⟩) hP hm hT hR htm htd hF hg (α := sc) (β := r) (W := wm2 mk)
      (fun X E hX hE hL => wm2_ok ht hK hs X E c hcol (cd_mem hC hX) hE hL)
      (fun X E h => wm2_zero hK'.1.1 h) (fun Y E hY hE hL => tb.D Y E c' hE (fun x hx => hc' x (hY x hx)) hL)
      (a := a) (b := b) (f := f) h30 ha hb hfa hfb hG
    simp only [mfac6_eq, wG_fl2, q2_eq htd] at h2
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) h2
  · rw [ite_eq_right hG] at h1
    rw [Nat.le_zero.1 h1, Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _

theorem okT_A : ∀ t ∈ tyA, okT 14 t.1 = true := by decide +kernel
theorem okT_B : ∀ t ∈ tyB, okT 14 t.1 = true := by decide +kernel
theorem okT_Q : ∀ t ∈ tyQ, okT 15 t.1 = true := by decide +kernel

/-- Every type of pattern belongs to one of the certificates. -/
theorem ty_cases (ty : DC.PTy) : ∀ K ∈ R6.tyKs ty, (∃ r, (K, r) ∈ tyA ∧ r ≤ R6.rT ty) ∨ ((K, 1) ∈ tyB ∧ R6.rT ty = 122) ∨
    ((K, 1) ∈ tyQ ∧ R6.rT ty = 740) := by
  intro K hK
  cases ty <;> simp only [R6.tyKs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hK
  case kO => subst hK; exact .inl ⟨100, by simp, by decide⟩
  case kD => subst hK; exact .inl ⟨103, by simp, by decide⟩
  case bO => subst hK; exact .inr (.inl ⟨by simp, rfl⟩)
  case rD => subst hK; exact .inl ⟨101, by simp, by decide⟩
  case pO => subst hK; exact .inr (.inr ⟨by simp, rfl⟩)
  case ep => subst hK; exact .inl ⟨182, by simp, by decide⟩
  case prO =>
    rcases hK with rfl | rfl | rfl
    · exact .inl ⟨182, by simp, by decide⟩
    · exact .inl ⟨182, by simp, by decide⟩
    · exact .inl ⟨100, by simp, by decide⟩
  case prD =>
    rcases hK with rfl | rfl | rfl
    · exact .inl ⟨186, by simp, by decide⟩
    · exact .inl ⟨186, by simp, by decide⟩
    · exact .inl ⟨103, by simp, by decide⟩

/-- S2 for good shapes. -/
theorem s2_good {tm td : Nat} (htm : tm < 6) (htd : td < 6) {ty : DC.PTy} {l : List Of} {mk : List R6.Mark} {c : Bool} {a b f : Nat}
    (hF : R6.Few6 tm td l) (hC : R6.Col6 c l) (hM : R6.MkOK ty c mk) (h30 : l.length + mk.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8)
    (hfa : f ≤ a) (hfb : f ≤ b) (hg : R6.dbl6 l ≤ R6.fre6 l) :
    R6.NN2 a b f l mk * (100 * 2 ^ 20 * 512 ^ l.length) ≤
      R6.mfac6 tm td (l.length + mk.length) * R6.c6 td (l.length + mk.length) a b f * R6.rT ty * R6.wt62 l := by
  rcases ty_cases ty _ hM.k with ⟨r, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h := s2_cert (num := 40) (den := 1) (sc := 4000) (mk := mk) (r := r) (tys := tyA) (μ := 2) (N := 14) p0A monoA tpA rfl rowsA sAA h1 (by have h := okT_A _ h1; dsimp only at h; exact h) htm htd hF hC hM.c h30
      ha hb hfa hfb hg
    generalize R6.mfac6 tm td (l.length + mk.length) = F at *
    generalize R6.c6 td (l.length + mk.length) a b f = k at *
    generalize R6.NN2 a b f l mk = x at *
    generalize 512 ^ l.length = z at *
    apply Nat.le_of_mul_le_mul_left (c := 40) _ (by decide)
    calc 40 * (x * (100 * 2 ^ 20 * z)) = 40 * 100 * x * (2 ^ 20 * z) := by ac_rfl
      _ = 4000 * x * (1 * 2 ^ 20 * z) := by rw [Nat.one_mul, show 40 * 100 = 4000 from rfl]
      _ ≤ r * (k * (40 * F * R6.wt62 l)) := h
      _ ≤ R6.rT ty * (k * (40 * F * R6.wt62 l)) := Nat.mul_le_mul_right _ h2
      _ = _ := by ac_rfl
  · have h := s2_cert (num := 122) (den := 100) (sc := 1) (mk := mk) (r := 1) (tys := tyB) (μ := 2) (N := 14) p0B monoB tpB rfl rowsB sAB h1 (by have h := okT_B _ h1; dsimp only at h; exact h) htm htd hF hC hM.c h30
      ha hb hfa hfb hg
    rw [Nat.one_mul, Nat.one_mul] at h
    rw [h2]
    exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
  · have h := s2_cert (num := 740) (den := 100) (sc := 1) (mk := mk) (r := 1) (tys := tyQ) (μ := 1) (N := 15) p0Q monoQ tpQ rfl rowsQ sAQ h1 (by have h := okT_Q _ h1; dsimp only at h; exact h) htm htd hF hC hM.c h30
      ha hb hfa hfb hg
    rw [Nat.one_mul, Nat.one_mul] at h
    rw [h2]
    exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

/-! ## Bad shapes -/

theorem comb {N N' K F W W' lo hi s t : Nat} (h0 : N ≤ N') (h1 : N' * K ≤ F * W') (h2 : W' * lo ≤ W * hi) (h3 : s * hi ≤ t * lo) (h4 : 0 < lo) :
    N * s * K ≤ F * W * t := by
  apply Nat.le_of_mul_le_mul_right (c := lo) _ h4
  calc N * s * K * lo = N * (s * K * lo) := by ac_rfl
    _ ≤ N' * (s * K * lo) := Nat.mul_le_mul_right _ h0
    _ = N' * K * (s * lo) := by ac_rfl
    _ ≤ F * W' * (s * lo) := Nat.mul_le_mul_right _ h1
    _ = F * s * (W' * lo) := by ac_rfl
    _ ≤ F * s * (W * hi) := Nat.mul_le_mul_left _ h2
    _ = F * W * (s * hi) := by ac_rfl
    _ ≤ F * W * (t * lo) := Nat.mul_le_mul_left _ h3
    _ = _ := by ac_rfl

theorem wD_lo {td : Nat} (h : td < 6) (c : Fl) : 860 ≤ R6.wD td c := by
  rcases (show td = 0 ∨ td = 1 ∨ td = 2 ∨ td = 3 ∨ td = 4 ∨ td = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> decide

/-- TABLE SIDE, S1. -/
theorem tableS1 : R6.TableS1 := by
  intro tm htm td htd l c a b f hF hC h30 ha hb hfa hfb
  by_cases hg : R6.dbl6 l ≤ R6.fre6 l
  · have h := s1_good htm htd hF hC h30 ha hb hfa hfb hg
    rw [show R6.bad6 l = 0 from ite_eq_left hg]
    have h' := Nat.mul_le_mul_right 32 h
    refine Nat.le_trans (Nat.le_of_eq ?_) h'
    ac_rfl
  · rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right hg]
    obtain ⟨h1, h2, h3, h4⟩ := drp_ok (R6.dbl6 l - R6.fre6 l) l (Nat.sub_le _ _) R6.wM (R6.wD td) 860 (wD_lo htd)
    have h := s1_good htm htd (h1.few hF) (h1.col hC) (by rw [h1.len]; exact h30) ha hb hfa hfb (by omega)
    rw [h1.len] at h
    have := comb (s := 32) (h1.NN a b f) h h4 (bad_num1 _ (by omega)) (Nat.pow_pos (by decide))
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    ac_rfl

/-- TABLE SIDE, S2. -/
theorem tableS2 : R6.TableS2 := by
  intro tm htm td htd ty l mk c a b f hF hC hM h30 ha hb hfa hfb
  by_cases hg : R6.dbl6 l ≤ R6.fre6 l
  · have h := s2_good htm htd hF hC hM h30 ha hb hfa hfb hg
    rw [show R6.bad6 l = 0 from ite_eq_left hg]
    have h' := Nat.mul_le_mul_right 16 h
    refine Nat.le_trans (Nat.le_of_eq ?_) h'
    ac_rfl
  · rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right hg]
    obtain ⟨h1, h2, h3, h4⟩ := drp_ok (R6.dbl6 l - R6.fre6 l) l (Nat.sub_le _ _) R6.wM R6.wD2 49 (fun c => by cases c <;> decide)
    have h := s2_good htm htd (h1.few hF) (h1.col hC) hM (by rw [h1.len]; exact h30) ha hb hfa hfb (by omega)
    rw [h1.len] at h
    have := comb (s := 16) (h1.NN2 a b f mk) h h4 (bad_num2 _ (by omega)) (Nat.pow_pos (by decide))
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    ac_rfl

end Chess.R5.T.Typ

#print axioms Chess.R5.T.Typ.tableS1
#print axioms Chess.R5.T.Typ.tableS2
