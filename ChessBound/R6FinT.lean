import ChessBound.R6ExRg
import ChessBound.R6CfEnd
import ChessBound.R6TabChkS
import ChessBound.R6TabChkA
import ChessBound.R6TabChkB
import ChessBound.R6TabChkQ
import ChessBound.R5TableChkS
/-!
# Exact constants: `TableS1N`, `TableS2N` from the rows

Shapes with an exact constant that are good in both colors: rows of `R6ExRg`. All others: colour-free certificates of `R6CfEnd`.
-/

namespace Chess.R5.T.Typ.Cf
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

theorem tpS : Tp (liftK (cfP cmS)) (liftK wf) := tp_ok p0S monoS fAS tb.p2
theorem tpA : Tp (liftK (cfP cmA)) (liftK wf) := tp_ok p0A monoA fAA tb.p2
theorem tpB : Tp (liftK (cfP cmB)) (liftK wf) := tp_ok p0B monoB fAB tb.p2
theorem tpQ : Tp (liftK (cfP cmQ)) (liftK wf) := tp_ok p0Q monoQ fAQ tb.p2

theorem td_cases {td : Nat} (h : td < 6) : td = 0 ∨ td = 1 ∨ td = 2 ∨ td = 3 ∨ td = 4 ∨ td = 5 := by omega

theorem qS_eq {P : List Nat} {μ num den : Nat} {fac : List (List (List Nat))} {td : Nat} (h : td < 6) (c : Fl) :
    qC ⟨P, μ, num, den, 1000, woS, whS, fac⟩ td c = R6.wDN td c := by
  rcases td_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> rfl

theorem q2_eq {P : List Nat} {μ num den : Nat} {fac : List (List (List Nat))} {td : Nat} (h : td < 6) (c : Fl) :
    qC ⟨P, μ, num, den, 64, wo2, wh2, fac⟩ td c = R6.wD2 c := by
  rcases td_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> rfl

theorem wG_fl2 (p q : Fl → Nat) (l : List Of) : wG p q (l.map fl2) = (l.map fun x => p x.m * q x.d).prod := by
  unfold wG; rw [List.map_map]; rfl

theorem cd_mem {c : Bool} {l X : List Of} (h : R6.Col6 c l) (hX : ∀ x ∈ X, x ∈ l) : Cd c X := fun x hx => h.d x (hX x hx)

/-! ## Factors -/

theorem f_eq (F : List (List (List Nat))) (g td n : Nat) : nth (nth (nth F [] g) [] td) 0 n = ((F.getD g []).getD td []).getD n 0 := by simp only [nth_getD]

theorem fac_mono {F B : List (List (List Nat))} (h : ((List.range 3).all fun g => (List.range 6).all fun d => (List.range 27).all fun n =>
      Nat.ble (((F.getD g []).getD d []).getD n 0) (((B.getD g []).getD d []).getD n 0)) = true) (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) :
    ((F.getD (R6.grp6 tm) []).getD td []).getD n 0 ≤ ((B.getD (R6.grp6 tm) []).getD td []).getD n 0 :=
  Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h (R6.grp6 tm)
    (List.mem_range.2 (by unfold R6.grp6; split; omega; split <;> omega))) td (List.mem_range.2 hd)) n (List.mem_range.2 hn))

theorem fX_le (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) : R6.fac6N tm td n ≤ R6.facB6N tm td n := fac_mono (F := R6.fX) (B := R6.fXB) (by decide +kernel) tm hd hn
theorem mX_le (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) : R6.mfac6N tm td n ≤ R6.mfacB6N tm td n := fac_mono (F := R6.mX) (B := R6.mXB) (by decide +kernel) tm hd hn

theorem fN_large {F : List (List (List Nat))} (h : ∀ g < 3, ∀ d < 6, ((F.getD g []).getD d []).length = 27) (tm : Nat) {td n : Nat} (hd : td < 6) (hn : 27 ≤ n) :
    ((F.getD (R6.grp6 tm) []).getD td []).getD n 0 = 0 := by
  have h1 := h (R6.grp6 tm) (by unfold R6.grp6; split; omega; split <;> omega) td hd
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem cl_le (c : Bool) {X l : List Of} (h : ∀ r : Of → Bool, X.countP r ≤ l.countP r) (z : Fl) :
    (cl c X).countP (fun x => decide (x.1 = z)) ≤ l.countP fun x => decide (x.d = z) := by
  rw [cl_countP]; unfold kd; rw [List.countP_map]; exact h _

theorem good_of {l : List Of} (h : R6.badC l = false) : R6.dbl6 l ≤ R6.fre6 l := by
  apply Nat.le_of_not_lt; intro h1
  have h2 := R6.bad6_zero h
  rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right (by omega)] at h2
  have := Nat.pow_pos (n := R6.dbl6 l - R6.fre6 l) (show 0 < 2 by decide)
  omega

/-! ## At most one checker -/

/-- What the rows for a set have to prove. -/
def Exs (w : Nat → List (Fl × Bool) → Nat) (T μ : Nat) (LL : List Ex.Lm) (P : Ex.Pr) : Prop := ∀ {n a b f : Nat}, 19 ≤ n → n ≤ 26 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  n + a + b ≤ 30 → 2 * a + 2 * b + n ≤ 38 + f → n ≤ 14 + (38 + f - (2 * a + 2 * b + n)) → exB n a b f = true →
  Ex.TPL w T μ LL P n (a, b, min (38 + f - (2 * a + 2 * b + n)) (16 - a - b), cE n a b f, cI n a b f)

theorem exB_19 {n a b f : Nat} (h : exB n a b f = true) : 19 ≤ n := by
  unfold exB at h; rw [Bool.and_eq_true] at h; exact Nat.le_of_ble_eq_true h.1

/-- Rows of a set, for the sum over the splits. -/
theorem ex_sp {WL : Ex.L4} {K μ T : Nat} {LL : List Ex.Lm} {P : Ex.Pr} {q : Nat → Nat × Nat × Nat} (hP : P.μ = μ) (hLl : Ex.LMok q LL) (hw : Ex.Wt (Ex.wt (Ex.tbW WL K μ)) T)
    (hW : Ex.Wok (Ex.wt (Ex.tbW WL K μ))) (hT : T + μ = 26) (hE : Exs (Ex.wt (Ex.tbW WL K μ)) T μ LL P)
    {W : Nat → List Of → Nat} {α β : Nat} {c : Bool} {l : List Of} (hWl : ∀ X E, (∀ x ∈ X, x ∈ l) → (∀ r : Of → Bool, X.countP r ≤ l.countP r) → E ≤ 8 → α * W E X ≤ β * Ex.wt (Ex.tbW WL K μ) E (cl c X))
    (hW0 : ∀ X E, E + 7 < X.length + μ → W E X = 0)
    {a b f : Nat} (h30 : l.length + μ + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) (hG : 2 * a + 2 * b + (l.length + μ) ≤ 38 + f)
    (hex : exB (l.length + μ) a b f = true) (hg : R6.badC l = false) (hC : R6.Col6E c l) {tm td : Nat} (htm : tm < 6) (htd : td < 6) (hF : R6.Few6 tm td l)
    {Q : Fl → Nat} (hQ : Q .o = (q td).1 ∧ Q .g = (q td).1 ∧ Q .h = (q td).2.1 ∧ Q .n = (q td).2.2) :
    α * SP W (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + μ)))) (38 + f - (2 * a + 2 * b + (l.length + μ))) l *
        (P.den * 2 ^ 20 * (8 * (q td).2.2) ^ l.length) ≤
      β * (((P.F.getD (R6.grp6 tm) []).getD td []).getD (l.length + μ) 0 * R6.c6N td (l.length + μ) a b f * P.num * (l.map fun x => R6.wM x.m * Q x.d).prod) := by
  by_cases h0 : 38 + f - (2 * a + 2 * b + (l.length + μ)) + 14 < l.length + μ
  · rw [SP_zero hW0 (Nat.min_le_right _ _) h0, Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
  have h19 := exB_19 hex
  obtain ⟨k, hk, hr⟩ := hE h19 (by omega) ha hb hfa hfb h30 hG (by omega) hex
  simp only at hk hr
  rw [Nat.add_sub_cancel] at hk hr
  have hk2 : Ex.Kid (Ex.wt (Ex.tbW WL K μ)) T μ k (some ⟨l.length, 0, 0, 0, 0, 0, 8 - a, min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + μ))), 38 + f - (2 * a + 2 * b + (l.length + μ))⟩) := by
    unfold Ex.Kid Ex.nrmO at hk ⊢
    simp only at hk ⊢
    rw [Ex.nrmK_cap ha hb]; exact hk
  have h := Ex.sp_ok Ex.JT_ok Ex.ML_ok hLl hw hW (by omega) hWl (by omega) (Nat.min_le_right _ _) (by omega) hk2 hr (R6.badC_false.1 hg) hC htm htd hF (p := R6.wM)
    ⟨rfl, rfl, rfl, rfl⟩ hQ
  rw [hP] at h
  unfold Ex.ff at h
  rw [f_eq] at h
  rw [c6_eq]; exact h

/-- S1 for shapes that are good without regard to colors. -/
theorem s1_good {WL : Ex.L4} (hX : Rows tlX cS) (hE : Rows tlE dS) (hw : Ex.Wt (Ex.wt (Ex.tbW WL 1 0)) 26) (hW : Ex.Wok (Ex.wt (Ex.tbW WL 1 0)))
    (hck : ∀ u < 17, ∀ F < 16 - u, ∀ fd < F + 1, Ex.chkS1 WL u F fd = true) (hR : Exs (Ex.wt (Ex.tbW WL 1 0)) 26 0 Ex.LS Ex.prS)
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} {c : Bool} {a b f : Nat} (hF : R6.Few6 tm td l)
    (hC : R6.Col6E c l) (h30 : l.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) (hg : R6.dbl6 l ≤ R6.fre6 l) :
    NN a b f l * (2 ^ 20 * 8000 ^ l.length) ≤ (if R6.badC l = true then R6.facB6N tm td l.length else R6.fac6N tm td l.length) * R6.c6N td l.length a b f * R6.wt6N td l := by
  have hC6 := hC.col6
  obtain ⟨c', hc'⟩ := hC6.m
  have h1 := NN_le a b f l ha hb
  by_cases hG : 2 * a + 2 * b + l.length ≤ 38 + f
  · rw [ite_eq_left hG] at h1
    have hn : l.length < 27 ∨ 27 ≤ l.length := by omega
    -- the colour-free certificates
    have cf : ∀ {tl : TL} {ex : Bool} {fac : List (List (List Nat))} (_ : ∀ n < 27, chkTl tl ex n = true) (_ : Rows tl ⟨cmS, 0, 1, 1, 1000, woS, whS, fac⟩)
        (_ : exB l.length a b f = ex), NN a b f l * (2 ^ 20 * 8000 ^ l.length) ≤ ((fac.getD (R6.grp6 tm) []).getD td []).getD l.length 0 * R6.c6N td l.length a b f * R6.wt6N td l := by
      intro tl ex fac htl hr hex
      have h2 := cert_main htl (c := ⟨cmS, 0, 1, 1, 1000, woS, whS, fac⟩) p0S monoS tpS hr htm htd hF hg (α := 1) (β := 1) (W := wm)
        (fun X E hX hE hL => by rw [Nat.one_mul, Nat.one_mul]; exact wm1_ok sAS X E c (cd_mem hC6 hX) hE hL)
        (fun X E h => wm_zero h) (fun Y E hY hE hL => tb.D Y E c' hE (fun x hx => hc' x (hY x hx)) hL)
        (a := a) (b := b) (f := f) (show l.length + 0 + a + b ≤ 30 by omega) ha hb hfa hfb (show 2 * a + 2 * b + (l.length + 0) ≤ 38 + f by omega) hex
      simp only [f_eq, wG_fl2, qS_eq htd, Nat.one_mul, Nat.add_zero] at h2
      refine Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_trans h2 (Nat.le_of_eq ?_))
      unfold R6.wt6N; ac_rfl
    by_cases hx : exB l.length a b f = true
    · by_cases hbC : R6.badC l = true
      · rw [ite_eq_left hbC]; exact cf tlE_all hE hx
      · rw [ite_eq_right hbC]
        have hbC : R6.badC l = false := by simpa using hbC
        have h2 := ex_sp (μ := 0) (T := 26) (P := Ex.prS) (W := wm) (α := 1) (β := 1) (c := c) rfl Ex.LS_ok hw hW rfl hR (fun X E hX hc hE => by
            rw [Nat.one_mul, Nat.one_mul, wm_cl E c X]
            have hd := cd_mem hC6 hX
            have k4 := hF.d .o (by decide); have k5 := hF.d .g (by decide); have k6 := hF.d .h (by decide)
            obtain ⟨d1, d2, d3⟩ := lim6_le htd
            exact Ex.side1 hck _ (cl_g hd) (cl_h hd) (Nat.le_trans (cl_le c hc .o) (by omega)) (Nat.le_trans (cl_le c hc .g) (by omega)) (Nat.le_trans (cl_le c hc .h) (by omega)) hE)
          (fun X E h => wm_zero (by simpa using h)) (show l.length + 0 + a + b ≤ 30 by omega) ha hb hfa hfb hG hx hbC hC htm htd hF (Q := R6.wDN td) (by
            rcases td_cases htd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
        rw [Nat.one_mul, Nat.one_mul, Nat.add_zero, show Ex.prS.den = 1 from rfl, show Ex.prS.num = 1 from rfl, Nat.one_mul, Nat.mul_one, show 8 * (Ex.qS td).2.2 = 8000 from rfl] at h2
        exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h2
    · have h2 := cf tlX_all hX (by simpa using hx)
      by_cases hbC : R6.badC l = true
      · rw [ite_eq_left hbC]
        rcases hn with hn | hn
        · exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (fX_le tm htd hn)))
        · rw [fN_large (F := R6.fX) (by decide) tm htd hn] at h2
          rw [Nat.zero_mul, Nat.zero_mul] at h2; exact Nat.le_trans h2 (Nat.zero_le _)
      · rw [ite_eq_right hbC]; exact h2
  · rw [ite_eq_right hG] at h1
    rw [Nat.le_zero.1 h1, Nat.zero_mul]; exact Nat.zero_le _

/-! ## Marked men -/

theorem okT_A : ∀ t ∈ tyA, okT 14 t.1 = true := by decide +kernel
theorem okT_B : ∀ t ∈ tyB, okT 14 t.1 = true := by decide +kernel
theorem okT_Q : ∀ t ∈ tyQ, okT 15 t.1 = true := by decide +kernel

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

/-- The envelope for two marked men. -/
theorem tyA1_ok : ∀ t ∈ Ex.tyA1, okT 14 t.1 = true ∧ 4000 * S (pi t.1) (fun _ => 1) ≤ t.2 * 88 ∧ t.1.length = 2 := by decide +kernel
theorem tyQ1_ok : ∀ t ∈ tyQ, okT 15 t.1 = true ∧ 1 * S (pi t.1) (fun _ => 1) ≤ t.2 * 2 ∧ t.1.length = 1 := by decide +kernel

section
variable {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} {mk : List R6.Mark} {c : Bool} {a b f : Nat} (hF : R6.Few6 tm td l)
  (hC : R6.Col6E c l) (hcol : ∀ m ∈ mk, R6.mkCol c m) (h30 : l.length + mk.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b)
include htm htd hF hC hcol h30 ha hb hfa hfb

/-- S2 for good shapes, one colour-free certificate. -/
theorem s2_cert {P : List Nat} {μ num den sc N r : Nat} {tys : List (List (List Kind) × Nat)} {fac : List (List (List Nat))} {tl : TL} {ex : Bool}
    (htl : ∀ n < 27, chkTl tl ex n = true)
    (hP : chkP0 P = true) (hm : chkMonoP P = true) (hT : Tp (liftK (cfP P)) (liftK wf)) (hN : μ + N = 16)
    (hR : Rows tl ⟨P, μ, num, den, 64, wo2, wh2, fac⟩) (hs : ∀ u < 17, chkU2 P sc N tys u = true)
    (ht : (mk.map (·.1), r) ∈ tys) (hK : okT N (mk.map (·.1)) = true)
    (hg : R6.dbl6 l ≤ R6.fre6 l) (hex : exB (l.length + mk.length) a b f = ex) :
    sc * R6.NN2 a b f l mk * (den * 2 ^ 20 * 512 ^ l.length) ≤
      r * (R6.c6N td (l.length + mk.length) a b f * (num * ((fac.getD (R6.grp6 tm) []).getD td []).getD (l.length + mk.length) 0 * R6.wt62 l)) := by
  have hC6 := hC.col6
  obtain ⟨c', hc'⟩ := hC6.m
  have hK' := hK
  unfold okT at hK'
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff, List.length_map] at hK'
  have hμ : μ = mk.length := by omega
  subst hμ
  have h1 := NN2_le a b f l mk ha hb
  by_cases hG : 2 * a + 2 * b + (l.length + mk.length) ≤ 38 + f
  · rw [ite_eq_left hG] at h1
    have h2 := cert_main htl (c := ⟨P, mk.length, num, den, 64, wo2, wh2, fac⟩) hP hm hT hR htm htd hF hg (α := sc) (β := r) (W := wm2 mk)
      (fun X E hX hE hL => wm2_ok ht hK hs X E c hcol (cd_mem hC6 hX) hE hL)
      (fun X E h => wm2_zero hK'.1.1 h) (fun Y E hY hE hL => tb.D Y E c' hE (fun x hx => hc' x (hY x hx)) hL)
      (a := a) (b := b) (f := f) h30 ha hb hfa hfb hG hex
    simp only [f_eq, wG_fl2, q2_eq htd] at h2
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) h2
  · rw [ite_eq_right hG] at h1
    rw [Nat.le_zero.1 h1, Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _

/-- S2 for shapes that are good in both colors, exact constants. -/
theorem s2_ex {WL : Ex.L4} {K₀ μ T sc N r : Nat} {P : Ex.Pr} {tys : List (List (List Kind) × Nat)} (hN : μ + N = 16) (hPm : P.μ = μ)
    (hw : Ex.Wt (Ex.wt (Ex.tbW WL K₀ μ)) T) (hW : Ex.Wok (Ex.wt (Ex.tbW WL K₀ μ))) (hT : T + μ = 26)
    (hck : ∀ u < 17, ∀ F < N - u, ∀ fd < F + 1, Ex.chkS2 WL sc tys u F fd = true) (hR : Exs (Ex.wt (Ex.tbW WL K₀ μ)) T μ Ex.L2 P)
    (ht : (mk.map (·.1), r) ∈ tys) (hty : ∀ t ∈ tys, okT N t.1 = true ∧ sc * S (pi t.1) (fun _ => 1) ≤ t.2 * K₀ ∧ t.1.length = μ)
    (hg : R6.badC l = false) (hex : exB (l.length + mk.length) a b f = true) :
    sc * R6.NN2 a b f l mk * (P.den * 2 ^ 20 * 512 ^ l.length) ≤
      r * (((P.F.getD (R6.grp6 tm) []).getD td []).getD (l.length + mk.length) 0 * R6.c6N td (l.length + mk.length) a b f * P.num * R6.wt62 l) := by
  have hC6 := hC.col6
  obtain ⟨hK, h0, hμ⟩ := hty _ ht
  simp only at hK h0 hμ
  have hK' := hK
  unfold okT at hK'
  rw [Bool.and_eq_true, Bool.and_eq_true] at hK'
  have hμ' : μ = mk.length := by rw [← hμ, List.length_map]
  subst hμ'
  have h1 := NN2_le a b f l mk ha hb
  by_cases hG : 2 * a + 2 * b + (l.length + mk.length) ≤ 38 + f
  · rw [ite_eq_left hG] at h1
    have h2 := ex_sp (P := P) (q := Ex.q2) (W := wm2 mk) (α := sc) (β := r) (c := c) hPm Ex.L2_ok hw hW hT hR (fun X E hX hc hE => by
        rw [wm2_cl mk c hcol E X]
        have hd := cd_mem hC6 hX
        have k4 := hF.d .o (by decide); have k5 := hF.d .g (by decide); have k6 := hF.d .h (by decide)
        obtain ⟨d1, d2, d3⟩ := lim6_le htd
        exact Ex.side2 ht hK hck h0 hμ _ (cl_g hd) (cl_h hd) (Nat.le_trans (cl_le c hc .o) (by omega)) (Nat.le_trans (cl_le c hc .g) (by omega))
          (Nat.le_trans (cl_le c hc .h) (by omega)) hE)
      (fun X E h => wm2_zero hK'.1.1 h) h30 ha hb hfa hfb hG hex hg hC htm htd hF (Q := R6.wD2) ⟨rfl, rfl, rfl, rfl⟩
    rw [show 8 * (Ex.q2 td).2.2 = 512 from rfl] at h2
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) h2
  · rw [ite_eq_right hG] at h1
    rw [Nat.le_zero.1 h1, Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _

end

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

theorem colE {l l' : List Of} (h : Dr l l') {c : Bool} (hF : R6.Col6E c l) : R6.Col6E c l' where
  m := by
    obtain ⟨c', hc⟩ := hF.m
    refine ⟨c', fun y hy => ?_⟩
    obtain ⟨x, hx, h1, h2, _⟩ := h.mem y hy
    rw [h2, h1]; exact hc x hx
  d := (h.col hF.col6).d

theorem bad_num1 (e : Nat) (he : 1 ≤ e) : 32 * 1000 ^ e ≤ (32 + 3 * 2 ^ e) * 855 ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  clear he
  cases d with
  | zero => decide
  | succ d =>
    induction d with
    | zero => decide
    | succ d ih =>
      have h2 : 4 ≤ 2 ^ (d + 1 + 1) := Nat.le_trans (by decide) (Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega))
      rw [Nat.pow_succ 1000, Nat.pow_succ 855, Nat.pow_succ 2]
      generalize 2 ^ (d + 1 + 1) = x at *
      calc _ = 32 * 1000 ^ (d + 1 + 1) * 1000 := by rw [Nat.mul_assoc]
        _ ≤ (32 + 3 * x) * 855 ^ (d + 1 + 1) * 1000 := Nat.mul_le_mul_right _ ih
        _ = ((32 + 3 * x) * 1000) * 855 ^ (d + 1 + 1) := by ac_rfl
        _ ≤ ((32 + 3 * (x * 2)) * 855) * 855 ^ (d + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ac_rfl

theorem wD_lo {td : Nat} (h : td < 6) (c : Fl) : 855 ≤ R6.wDN td c := by
  rcases td_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> decide

theorem badC_of {l : List Of} (h : ¬ R6.dbl6 l ≤ R6.fre6 l) : R6.badC l = true := by
  cases h1 : R6.badC l
  · exact absurd (good_of h1) h
  · rfl

/-- From good shapes to all, S1. -/
theorem s1_all {lo hi : Nat} (hhi : hi ≤ 6) (h : ∀ tm < 6, ∀ td < 6, ∀ (l : List Of) (c : Bool) (a b f : Nat), R6.Few6 tm td l → R6.Col6E c l → l.length + a + b ≤ 30 →
      a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b → R6.dbl6 l ≤ R6.fre6 l → NN a b f l * (2 ^ 20 * 8000 ^ l.length) ≤
        (if R6.badC l = true then R6.facB6N tm td l.length else R6.fac6N tm td l.length) * R6.c6N td l.length a b f * R6.wt6N td l) : R6.TableS1N lo hi := by
  intro tm htm td htd _ l c a b f hF hC h30 ha hb hfa hfb
  have htd : td < 6 := by omega
  by_cases hg : R6.dbl6 l ≤ R6.fre6 l
  · have h := h tm htm td htd l c a b f hF hC h30 ha hb hfa hfb hg
    rw [show R6.bad6 l = 0 from ite_eq_left hg]
    have h' := Nat.mul_le_mul_right 32 h
    refine Nat.le_trans (Nat.le_of_eq ?_) h'
    ac_rfl
  · rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right hg, ite_eq_left (badC_of hg)]
    obtain ⟨h1, h2, h3, h4⟩ := drp_ok (R6.dbl6 l - R6.fre6 l) l (Nat.sub_le _ _) R6.wM (R6.wDN td) 855 (wD_lo htd)
    have h := h tm htm td htd _ c a b f (h1.few hF) (colE h1 hC) (by rw [h1.len]; exact h30) ha hb hfa hfb (by omega)
    rw [h1.len] at h
    have hf : (if R6.badC (drp (R6.dbl6 l - R6.fre6 l) l) = true then R6.facB6N tm td l.length else R6.fac6N tm td l.length) ≤ R6.facB6N tm td l.length := by
      split
      · exact Nat.le_refl _
      · by_cases hn : l.length < 27
        · exact fX_le tm htd hn
        · unfold R6.fac6N; rw [fN_large (F := R6.fX) (by decide) tm htd (by omega)]; exact Nat.zero_le _
    have h := Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf))
    have := comb (s := 32) (h1.NN a b f) h h4 (bad_num1 _ (by omega)) (Nat.pow_pos (by decide))
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    ac_rfl

theorem s2_all {lo hi : Nat} (hhi : hi ≤ 6) (h : ∀ tm < 6, ∀ td < 6, ∀ (ty : DC.PTy) (l : List Of) (mk : List R6.Mark) (c : Bool) (a b f : Nat), R6.Few6 tm td l → R6.Col6E c l →
      R6.MkOK ty c mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b → R6.dbl6 l ≤ R6.fre6 l →
      R6.NN2 a b f l mk * (100 * 2 ^ 20 * 512 ^ l.length) ≤ (if R6.badC l = true then R6.mfacB6N tm td (l.length + mk.length) else
        R6.mfac6N tm td (l.length + mk.length)) * R6.c6N td (l.length + mk.length) a b f * R6.rT ty * R6.wt62 l) : R6.TableS2N lo hi := by
  intro tm htm td htd _ ty l mk c a b f hF hC hM h30 ha hb hfa hfb
  have htd : td < 6 := by omega
  by_cases hg : R6.dbl6 l ≤ R6.fre6 l
  · have h := h tm htm td htd ty l mk c a b f hF hC hM h30 ha hb hfa hfb hg
    rw [show R6.bad6 l = 0 from ite_eq_left hg]
    have h' := Nat.mul_le_mul_right 16 h
    refine Nat.le_trans (Nat.le_of_eq ?_) h'
    ac_rfl
  · rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right hg, ite_eq_left (badC_of hg)]
    obtain ⟨h1, h2, h3, h4⟩ := drp_ok (R6.dbl6 l - R6.fre6 l) l (Nat.sub_le _ _) R6.wM R6.wD2 49 (fun c => by cases c <;> decide)
    have h := h tm htm td htd ty _ mk c a b f (h1.few hF) (colE h1 hC) hM (by rw [h1.len]; exact h30) ha hb hfa hfb (by omega)
    rw [h1.len] at h
    have hf : (if R6.badC (drp (R6.dbl6 l - R6.fre6 l) l) = true then R6.mfacB6N tm td (l.length + mk.length) else R6.mfac6N tm td (l.length + mk.length)) ≤
        R6.mfacB6N tm td (l.length + mk.length) := by
      split
      · exact Nat.le_refl _
      · by_cases hn : l.length + mk.length < 27
        · exact mX_le tm htd hn
        · unfold R6.mfac6N; rw [fN_large (F := R6.mX) (by decide) tm htd (by omega)]; exact Nat.zero_le _
    have h := Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)))
    have := comb (s := 16) (h1.NN2 a b f mk) h h4 (bad_num2 _ (by omega)) (Nat.pow_pos (by decide))
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    ac_rfl

/-! ## Good shapes, S2 -/

/-- Everything that the data modules prove for S2. -/
structure D2 (WA WQ : Ex.L4) : Prop where
  cA : Rows tlX cA
  cB : Rows tlX cB
  cQ : Rows tlX cQ
  dA : Rows tlE dA
  dB : Rows tlE dB
  dQ : Rows tlE dQ
  wA : Ex.Wt (Ex.wt (Ex.tbW WA 88 2)) 24
  wQ : Ex.Wt (Ex.wt (Ex.tbW WQ 2 1)) 25
  oA : Ex.Wok (Ex.wt (Ex.tbW WA 88 2))
  oQ : Ex.Wok (Ex.wt (Ex.tbW WQ 2 1))
  sA : ∀ u < 17, ∀ F < 14 - u, ∀ fd < F + 1, Ex.chkS2 WA 4000 Ex.tyA1 u F fd = true
  sQ : ∀ u < 17, ∀ F < 15 - u, ∀ fd < F + 1, Ex.chkS2 WQ 1 tyQ u F fd = true
  rA : Exs (Ex.wt (Ex.tbW WA 88 2)) 24 2 Ex.L2 Ex.prA
  rQ : Exs (Ex.wt (Ex.tbW WQ 2 1)) 25 1 Ex.L2 Ex.prQ

theorem s2_good {WA WQ : Ex.L4} (D : D2 WA WQ) {tm td : Nat} (htm : tm < 6) (htd : td < 6) {ty : DC.PTy} {l : List Of} {mk : List R6.Mark} {c : Bool} {a b f : Nat}
    (hF : R6.Few6 tm td l) (hC : R6.Col6E c l) (hM : R6.MkOK ty c mk) (h30 : l.length + mk.length + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8)
    (hfa : f ≤ a) (hfb : f ≤ b) (hg : R6.dbl6 l ≤ R6.fre6 l) :
    R6.NN2 a b f l mk * (100 * 2 ^ 20 * 512 ^ l.length) ≤ (if R6.badC l = true then R6.mfacB6N tm td (l.length + mk.length) else
        R6.mfac6N tm td (l.length + mk.length)) * R6.c6N td (l.length + mk.length) a b f * R6.rT ty * R6.wt62 l := by
  -- colour-free, for one list of conditions
  have cf : ∀ {tl : TL} {ex : Bool} {fac : List (List (List Nat))} (_ : ∀ n < 27, chkTl tl ex n = true)
      (_ : Rows tl ⟨cmA, 2, 40, 1, 64, wo2, wh2, fac⟩) (_ : Rows tl ⟨cmB, 2, 122, 100, 64, wo2, wh2, fac⟩) (_ : Rows tl ⟨cmQ, 1, 740, 100, 64, wo2, wh2, fac⟩)
      (_ : exB (l.length + mk.length) a b f = ex), R6.NN2 a b f l mk * (100 * 2 ^ 20 * 512 ^ l.length) ≤
        ((fac.getD (R6.grp6 tm) []).getD td []).getD (l.length + mk.length) 0 * R6.c6N td (l.length + mk.length) a b f * R6.rT ty * R6.wt62 l := by
    intro tl ex fac htl rA rB rQ hex
    rcases ty_cases ty _ hM.k with ⟨r, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h := s2_cert htm htd hF hC hM.c h30 ha hb hfa hfb (num := 40) (den := 1) (sc := 4000) (r := r) (tys := tyA) (μ := 2) (N := 14) htl p0A monoA tpA rfl rA sAA h1
        (by have h := okT_A _ h1; dsimp only at h; exact h) hg hex
      generalize ((fac.getD (R6.grp6 tm) []).getD td []).getD (l.length + mk.length) 0 = F at *
      generalize R6.c6N td (l.length + mk.length) a b f = k at *
      generalize R6.NN2 a b f l mk = x at *
      generalize 512 ^ l.length = z at *
      apply Nat.le_of_mul_le_mul_left (c := 40) _ (by decide)
      calc 40 * (x * (100 * 2 ^ 20 * z)) = 40 * 100 * x * (2 ^ 20 * z) := by ac_rfl
        _ = 4000 * x * (1 * 2 ^ 20 * z) := by rw [Nat.one_mul, show 40 * 100 = 4000 from rfl]
        _ ≤ r * (k * (40 * F * R6.wt62 l)) := h
        _ ≤ R6.rT ty * (k * (40 * F * R6.wt62 l)) := Nat.mul_le_mul_right _ h2
        _ = _ := by ac_rfl
    · have h := s2_cert htm htd hF hC hM.c h30 ha hb hfa hfb (num := 122) (den := 100) (sc := 1) (r := 1) (tys := tyB) (μ := 2) (N := 14) htl p0B monoB tpB rfl rB sAB h1
        (by have h := okT_B _ h1; dsimp only at h; exact h) hg hex
      rw [Nat.one_mul, Nat.one_mul] at h
      rw [h2]
      exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
    · have h := s2_cert htm htd hF hC hM.c h30 ha hb hfa hfb (num := 740) (den := 100) (sc := 1) (r := 1) (tys := tyQ) (μ := 1) (N := 15) htl p0Q monoQ tpQ rfl rQ sAQ h1
        (by have h := okT_Q _ h1; dsimp only at h; exact h) hg hex
      rw [Nat.one_mul, Nat.one_mul] at h
      rw [h2]
      exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
  by_cases hx : exB (l.length + mk.length) a b f = true
  · by_cases hbC : R6.badC l = true
    · rw [ite_eq_left hbC]; exact cf tlE_all D.dA D.dB D.dQ hx
    · rw [ite_eq_right hbC]
      have hbC : R6.badC l = false := by simpa using hbC
      -- two marked men
      have two : ∀ r, (mk.map (·.1), r) ∈ Ex.tyA1 → r ≤ R6.rT ty → R6.NN2 a b f l mk * (100 * 2 ^ 20 * 512 ^ l.length) ≤
          R6.mfac6N tm td (l.length + mk.length) * R6.c6N td (l.length + mk.length) a b f * R6.rT ty * R6.wt62 l := by
        intro r h1 h2
        have h := s2_ex htm htd hF hC hM.c h30 ha hb hfa hfb (P := Ex.prA) (N := 14) rfl rfl D.wA D.oA rfl D.sA D.rA h1 tyA1_ok hbC hx
        rw [show Ex.prA.den = 1 from rfl, show Ex.prA.num = 40 from rfl] at h
        have h : 4000 * R6.NN2 a b f l mk * (1 * 2 ^ 20 * 512 ^ l.length) ≤ r * (R6.mfac6N tm td (l.length + mk.length) * R6.c6N td (l.length + mk.length) a b f * 40 * R6.wt62 l) := h
        generalize R6.mfac6N tm td (l.length + mk.length) = F at *
        generalize R6.c6N td (l.length + mk.length) a b f = k at *
        generalize R6.NN2 a b f l mk = x at *
        generalize 512 ^ l.length = z at *
        apply Nat.le_of_mul_le_mul_left (c := 40) _ (by decide)
        calc 40 * (x * (100 * 2 ^ 20 * z)) = 40 * 100 * x * (2 ^ 20 * z) := by ac_rfl
          _ = 4000 * x * (1 * 2 ^ 20 * z) := by rw [Nat.one_mul, show 40 * 100 = 4000 from rfl]
          _ ≤ r * (F * k * 40 * R6.wt62 l) := h
          _ ≤ R6.rT ty * (F * k * 40 * R6.wt62 l) := Nat.mul_le_mul_right _ h2
          _ = _ := by ac_rfl
      rcases ty_cases ty _ hM.k with ⟨r, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact two r (List.mem_cons_of_mem _ h1) h2
      · refine two 122 ?_ (by rw [h2]; exact Nat.le_refl _)
        have e : mk.map (·.1) = [kRQ, [.bishop]] := by
          rcases List.mem_cons.1 h1 with h | h
          · exact congrArg Prod.fst h
          · cases h
        rw [e]; exact List.mem_cons_self
      · have h := s2_ex htm htd hF hC hM.c h30 ha hb hfa hfb (P := Ex.prQ) (N := 15) rfl rfl D.wQ D.oQ rfl D.sQ D.rQ h1 tyQ1_ok hbC hx
        rw [show Ex.prQ.den = 10 from rfl, show Ex.prQ.num = 74 from rfl, Nat.one_mul, Nat.one_mul] at h
        have h : R6.NN2 a b f l mk * (10 * 2 ^ 20 * 512 ^ l.length) ≤ R6.mfac6N tm td (l.length + mk.length) * R6.c6N td (l.length + mk.length) a b f * 74 * R6.wt62 l := h
        rw [h2]
        have h := Nat.mul_le_mul_right 10 h
        generalize R6.mfac6N tm td (l.length + mk.length) = F at *
        generalize R6.c6N td (l.length + mk.length) a b f = k at *
        generalize R6.NN2 a b f l mk = x at *
        generalize 512 ^ l.length = z at *
        calc x * (100 * 2 ^ 20 * z) = x * (10 * 2 ^ 20 * z) * 10 := by rw [show 100 = 10 * 10 from rfl]; ac_rfl
          _ ≤ F * k * 74 * R6.wt62 l * 10 := h
          _ = F * k * 740 * R6.wt62 l := by rw [show 740 = 74 * 10 from rfl]; ac_rfl
  · have h2 := cf tlX_all D.cA D.cB D.cQ (by simpa using hx)
    by_cases hbC : R6.badC l = true
    · rw [ite_eq_left hbC]
      by_cases hn : l.length + mk.length < 27
      · exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (mX_le tm htd hn))))
      · rw [fN_large (F := R6.mX) (by decide) tm htd (by omega)] at h2
        rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul] at h2; exact Nat.le_trans h2 (Nat.zero_le _)
    · rw [ite_eq_right hbC]; exact h2

end Chess.R5.T.Typ.Cf
