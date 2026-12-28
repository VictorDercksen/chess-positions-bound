import ChessBound.R6ExRow
import ChessBound.R6ExSide
/-!
# Exact constants: from the rows of one tuple to the inequality for lists of officers
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Weights of a normal form -/

theorem prod_app (l l' : List Nat) : (l ++ l').prod = l.prod * l'.prod := List.prod_append

theorem wO_norm (p q : Fl → Nat) (c : Bool) (a b g h : Nat) (i : Iv) (F0 F1 : Nat) (e : p .g = p .o) (e' : q .g = q .o) :
    wO p q ((jl c a b g h).map oj ++ (il i ++ fl F0 F1)) =
      p .o ^ (a + b + g) * p .h ^ h * (q .o ^ (i.o0 + i.o1 + i.g) * q .h ^ i.h) * (q .n ^ (a + b + g + h) * p .n ^ i.s * (p .n * q .n) ^ (F0 + F1)) := by
  unfold wO jl il fl oj Iv.s
  simp only [List.map_append, List.map_replicate, List.map_nil, prod_app, prod_replicate', List.prod_nil, Nat.mul_one, e, e', Nat.mul_pow, Nat.pow_add]
  ac_rfl

theorem iv_ex {i : Iv} (h0 : i.o0 + i.o1 ≤ 4) (h2 : i.g ≤ 4) (h3 : i.h ≤ 8) : ∃ m < 675, iv m = i := by
  have h1 : i ∈ Is := by
    unfold Is
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
    refine ⟨i.s, by unfold Iv.s; omega, ⟨i.o0, by omega, i.o1, by omega, i.g, by omega, i.h, by omega, rfl⟩, ?_⟩
    exact Nat.beq_refl _
  rw [Is_map] at h1
  obtain ⟨m, hm, h4⟩ := List.mem_map.1 h1
  exact ⟨m, List.mem_range.1 hm, h4⟩

/-- As `SP_NG`; the lists `X` are parts of `l`. -/
theorem SP_NG2 {W : Nat → List Of → Nat} {w : Nat → List Cc → Nat} {α β A M C : Nat} (c : Bool) (l : List Of) (hA : A ≤ 8)
    (h : ∀ X E, (∀ x ∈ X, x ∈ l) → (∀ r : Of → Bool, X.countP r ≤ l.countP r) → E ≤ 8 → α * W E X ≤ β * w E (Typ.cl c X)) :
    α * Typ.SP W A M C l ≤ β * NG w ⟨l.length, 0, 0, 0, 0, 0, A, M, C⟩ (l.map (fp c)) := by
  unfold Typ.SP NG
  simp only
  rw [S_spl_map (fp c) l fun X Y => bs 0 0 0 0 0 M (fun e => w (min A (C - e)) (X.map cd)) (Y.map cm), ← S_mul_left, ← S_mul_left]
  apply S_mono; intro p hp
  have hm := spl_mem hp
  rw [← S_mul_left]
  have e1 : bs 0 0 0 0 0 M (fun e => w (min A (C - e)) ((p.1.map (fp c)).map cd)) ((p.2.map (fp c)).map cm) =
      S (pi (p.2.map fun _ => K4)) fun v => if noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ M then w (min A (C - ex1 (p.2.zip v))) (Typ.cl c p.1) else 0 := by
    rw [fp_cl, show (p.2.map (fp c)).map cm = p.2.map (cm ∘ fp c) from List.map_map]
    unfold bs
    symm
    refine S_word_map (cm ∘ fp c) p.2 (fun z => if noh z = true ∧ ex1 z ≤ M then w (min A (C - ex1 z)) (Typ.cl c p.1) else 0)
      (fun z => if hc z ≤ 0 ∧ exS 0 0 0 0 0 z ≤ M then w (min A (C - exS 0 0 0 0 0 z)) (Typ.cl c p.1) else 0) fun u _ => ?_
    have a1 := noh_hc c (p.2.zip u)
    have a2 := ex1_exS c (p.2.zip u)
    simp only [Function.comp_def, ← a2]
    by_cases q : noh (p.2.zip u) = true
    · simp only [q, a1.1 q, true_and]
    · have : ¬ hc ((p.2.zip u).map fun y => (cm (fp c y.1), y.2)) ≤ 0 := fun h => q (a1.2 h)
      rw [ite_eq_right (fun h => q h.1), ite_eq_right (fun h => this h.1)]
  rw [e1, ← S_mul_left]
  apply S_mono; intro v _
  split
  · exact h p.1 _ hm.1 (fun r => by have := spl_countP r hp; omega) (by omega)
  · exact Nat.le_refl _

/-! ## All rows of a tuple -/

/-- What is proved for one tuple: all colors and all orthogonal officers at `M`'s king. -/
def Rws (JT : List (List (List (List (List (List Cc)))))) (ML : List Mc) (LL : List Lm) (P : Pr) (k : Kt) (t cE cI : Nat) : Prop :=
  ∀ c < 2, ∀ a < 5, ∀ b < 5, a + b < 5 → ckB JT ML LL P k t cE cI c a b = true

theorem cMt (z : Fl) (L : List Of) : L.countP (fun x => decide (x.m = z)) = cM z true L + cM z false L := by
  unfold cM
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.countP_cons, ih]; cases x.dark <;> by_cases h : x.m = z <;> simp [h] <;> omega

theorem cDt (z : Fl) (L : List Of) : L.countP (fun x => decide (x.d = z)) = cD z true L + cD z false L := by
  unfold cD
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.countP_cons, ih]; cases x.dark <;> by_cases h : x.d = z <;> simp [h] <;> omega

section
variable {JT : List (List (List (List (List (List Cc)))))} {ML : List Mc} {LL : List Lm} {P : Pr} {q : Nat → Nat × Nat × Nat} {w : Nat → List Cc → Nat} {T : Nat}

/-- The rows of a tuple bound `NG` for every list that is good in both colors. Color 0 is the color of `D`'s king. -/
theorem fin_ok (hJ : JTok JT) (hMl : MLok ML) (hLl : LMok q LL) (hw : Wt w T) (hW : Wok w) (hT : T ≤ 26) {k : Kt} {κ : Ky} (hk : KtOk w T k (some κ)) (hκ : κ.t ≤ T)
    {cE cI : Nat} (h : Rws JT ML LL P k κ.t cE cI) {L : List Of} (hL : L.length = κ.t) (hg : ∀ X, R6.dblX X L ≤ R6.freX X L)
    {c' : Bool} (hm : ∀ x ∈ L, (x.m = .g → x.dark = c') ∧ (x.m = .h → x.dark = !c')) (hd : ∀ x ∈ L, (x.d = .g → x.dark = true) ∧ (x.d = .h → x.dark = false))
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) (hF : R6.Few6 tm td L) {p Q : Fl → Nat} (hp : p .o = 6 ∧ p .g = 6 ∧ p .h = 7 ∧ p .n = 8)
    (hQ : Q .o = (q td).1 ∧ Q .g = (q td).1 ∧ Q .h = (q td).2.1 ∧ Q .n = (q td).2.2) :
    NG w κ L * (P.den * 2 ^ 20 * (8 * (q td).2.2) ^ L.length) ≤ ff P.F (R6.grp6 tm) td (κ.t + P.μ) * (if td < 3 then cE else cI) * P.num * wO p Q L := by
  obtain ⟨L', e1, e2, e3, e4, e5⟩ := undoubleX hW κ _ L rfl hg
  have z1 : cM .g (!c') L = 0 := by
    unfold cM; rw [List.countP_eq_zero]; intro x hx h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have := (hm x hx).1 h1.1; rw [this] at h1; cases c' <;> simp at h1
  have z2 : cM .h c' L = 0 := by
    unfold cM; rw [List.countP_eq_zero]; intro x hx h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have := (hm x hx).2 h1.1; rw [this] at h1; cases c' <;> simp at h1
  have z3 : cD .g false L = 0 := by
    unfold cD; rw [List.countP_eq_zero]; intro x hx h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have := (hd x hx).1 h1.1; rw [this] at h1; simp at h1
  have z4 : cD .h true L = 0 := by
    unfold cD; rw [List.countP_eq_zero]; intro x hx h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have := (hd x hx).2 h1.1; rw [this] at h1; simp at h1
  have f1 := fun z (hz : z ≠ Fl.n) b => (e3 z b hz).1
  have f2 := fun z (hz : z ≠ Fl.n) b => (e3 z b hz).2
  have hN := norm_perm e1 (c := c') (by rw [f1 _ (by decide), z1]) (by rw [f1 _ (by decide), z2]) (by rw [f2 _ (by decide), z3]) (by rw [f2 _ (by decide), z4])
  simp only [f1 .o (by decide), f1 .g (by decide), f1 .h (by decide), f2 .o (by decide), f2 .g (by decide), f2 .h (by decide)] at hN
  have hlen := hN.length_eq
  rw [e2, List.length_append, List.length_append, List.length_map, il_len, fl_len] at hlen
  have hjl : (jl c' (cM .o true L) (cM .o false L) (cM .g c' L) (cM .h (!c') L)).length = cM .o true L + cM .o false L + cM .g c' L + cM .h (!c') L := by
    unfold jl; simp; omega
  rw [hjl] at hlen
  have m1 := hF.m .o (by decide); have m2 := hF.m .g (by decide); have m3 := hF.m .h (by decide)
  have d1 := hF.d .o (by decide); have d2 := hF.d .g (by decide); have d3 := hF.d .h (by decide)
  rw [cMt] at m1 m2 m3
  rw [cDt] at d1 d2 d3
  have m2' : cM .g true L + cM .g false L = cM .g c' L := by cases c' <;> simp_all
  have m3' : cM .h true L + cM .h false L = cM .h (!c') L := by cases c' <;> simp_all
  rw [m2'] at m2; rw [m3'] at m3
  rw [z3, Nat.add_zero] at d2
  rw [z4, Nat.zero_add] at d3
  obtain ⟨lm1, lm2, lm3⟩ := Typ.lim6_le htm
  obtain ⟨ld1, ld2, ld3⟩ := Typ.lim6_le htd
  generalize L'.count ⟨.n, .n, true⟩ = F0 at hN hlen
  generalize L'.count ⟨.n, .n, false⟩ = F1 at hN hlen
  generalize hi : (⟨cD .o true L, cD .o false L, cD .g true L, cD .h false L⟩ : Iv) = i at hN hlen
  have i1 : cD .o true L = i.o0 := by rw [← hi]
  have i2 : cD .o false L = i.o1 := by rw [← hi]
  have i3 : cD .g true L = i.g := by rw [← hi]
  have i4 : cD .h false L = i.h := by rw [← hi]
  rw [i1, i2] at d1; rw [i3] at d2; rw [i4] at d3
  have hal : alw td i = true := by
    show (Nat.ble (i.o0 + i.o1) _ && (Nat.ble i.g _ && Nat.ble i.h _)) = true
    rw [Nat.ble_eq_true_of_le d1, Nat.ble_eq_true_of_le d2, Nat.ble_eq_true_of_le d3]; rfl
  let c : Nat := if c' = true then 0 else 1
  have hcb : cb c = c' := by cases c' <;> rfl
  have hc : c < 2 := by show (if c' = true then 0 else 1) < 2; split <;> omega
  have main := ckB_ok hJ hMl hLl hw hT hk hκ hc (show cM .o true L < 5 by omega) (show cM .o false L < 5 by omega) (by omega)
    (h c hc _ (by omega) _ (by omega) (by omega)) (g := cM .g c' L) (h' := cM .h (!c') L) (by omega) (by omega) (i := i) (F0 := F0) (F1 := F1)
    (iv_ex (by omega) (by omega) (by omega)) (by omega) htd hal (gj_le htm m1 m2 m3) (by unfold R6.grp6; split; omega; split <;> omega)
  rw [hcb] at main
  have hN2 : NG w κ L ≤ NG w κ ((jl c' (cM .o true L) (cM .o false L) (cM .g c' L) (cM .h (!c') L)).map oj ++ (il i ++ fl F0 F1)) := by
    rw [← NG_perm hW κ hN]; exact e5
  rw [← e4 p Q, wO_perm p Q hN, wO_norm p Q _ _ _ _ _ _ _ _ (by rw [hp.1, hp.2.1]) (by rw [hQ.1, hQ.2.1]), hp.1, hp.2.2.1, hp.2.2.2, hQ.1, hQ.2.2.1, hQ.2.2.2, hlen]
  generalize NG w κ ((jl c' (cM .o true L) (cM .o false L) (cM .g c' L) (cM .h (!c') L)).map oj ++ (il i ++ fl F0 F1)) = N at main hN2
  generalize cM .o true L + cM .o false L + cM .g c' L = j at main ⊢
  generalize cM .h (!c') L = jh at main ⊢
  generalize 6 ^ j * 7 ^ jh = w1 at main ⊢
  generalize (q td).1 ^ (i.o0 + i.o1 + i.g) * (q td).2.1 ^ i.h = w2 at main ⊢
  generalize ff P.F (R6.grp6 tm) td (κ.t + P.μ) * (if td < 3 then cE else cI) * P.num = X at main ⊢
  generalize (q td).2.2 = D at main ⊢
  generalize P.den * 2 ^ 20 = Y at main ⊢
  refine Nat.le_trans (Nat.mul_le_mul_right _ hN2) ?_
  calc N * (Y * (8 * D) ^ (j + jh + (i.s + (F0 + F1))))
      = N * (Y * 8 ^ (j + jh) * D ^ i.s) * (D ^ (j + jh) * 8 ^ i.s * (8 * D) ^ (F0 + F1)) := by
        rw [Nat.pow_add, Nat.pow_add (8 * D) i.s, Nat.mul_pow 8 D (j + jh), Nat.mul_pow 8 D i.s]; ac_rfl
    _ ≤ X * w1 * w2 * (D ^ (j + jh) * 8 ^ i.s * (8 * D) ^ (F0 + F1)) := Nat.mul_le_mul_right _ main
    _ = X * (w1 * w2 * (D ^ (j + jh) * 8 ^ i.s * (8 * D) ^ (F0 + F1))) := by ac_rfl

/-- The same for the sum over the splits: `c` is the color of `D`'s king. -/
theorem sp_ok {WL : L4} {K μ : Nat} (hJ : JTok JT) (hMl : MLok ML) (hLl : LMok q LL) (hw : Wt (wt (tbW WL K μ)) T) (hW : Wok (wt (tbW WL K μ))) (hT : T ≤ 26)
    {W : Nat → List Of → Nat} {α β : Nat} {c : Bool} {l : List Of} (hWl : ∀ X E, (∀ x ∈ X, x ∈ l) → (∀ r : Of → Bool, X.countP r ≤ l.countP r) → E ≤ 8 → α * W E X ≤ β * wt (tbW WL K μ) E (Typ.cl c X))
    {A M C : Nat} (hA : A ≤ 8) (hM : M ≤ C) (hl : l.length ≤ T)
    {k : Kt} (hk : Kid (wt (tbW WL K μ)) T μ k (some ⟨l.length, 0, 0, 0, 0, 0, A, M, C⟩)) {cE cI : Nat} (h : Rws JT ML LL P k l.length cE cI)
    (hg : ∀ X, R6.dblX X l ≤ R6.freX X l) (hC : R6.Col6E c l)
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) (hF : R6.Few6 tm td l) {p Q : Fl → Nat} (hp : p .o = 6 ∧ p .g = 6 ∧ p .h = 7 ∧ p .n = 8)
    (hQ : Q .o = (q td).1 ∧ Q .g = (q td).1 ∧ Q .h = (q td).2.1 ∧ Q .n = (q td).2.2) :
    α * Typ.SP W A M C l * (P.den * 2 ^ 20 * (8 * (q td).2.2) ^ l.length) ≤
      β * (ff P.F (R6.grp6 tm) td (l.length + P.μ) * (if td < 3 then cE else cI) * P.num * (l.map fun x => p x.m * Q x.d).prod) := by
  let κ : Ky := ⟨l.length, 0, 0, 0, 0, 0, A, M, C⟩
  have hk' : KtOk (wt (tbW WL K μ)) T k (some κ) := nrmK_ok wtW_zero ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ hM hk
  have c1 : ∀ (r : Of → Bool), (l.map (fp c)).countP r = l.countP fun x => r (fp c x) := fun r => by rw [List.countP_map]; rfl
  have hX : ∀ X, R6.dblX X (l.map (fp c)) = R6.dblX (if c then X else !X) l ∧ R6.freX X (l.map (fp c)) = R6.freX (if c then X else !X) l := by
    intro X
    unfold R6.dblX R6.freX
    rw [c1, c1]
    constructor <;> (congr 1; funext x; unfold fp; cases c <;> cases X <;> cases x.dark <;> rfl)
  obtain ⟨c0, hc0⟩ := hC.m
  have h1 := fin_ok (κ := κ) hJ hMl hLl hw hW hT hk' hl h (L := l.map (fp c)) (by rw [List.length_map]) (fun X => by rw [(hX X).1, (hX X).2]; exact hg _)
    (c' := if c then c0 else !c0) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a1, a2⟩ := hc0 y hy
      unfold fp
      constructor
      · intro h; have := a1 h; cases c <;> simp [this]
      · intro h; have := a2 h; cases c <;> simp [this])
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a1, a2⟩ := hC.d y hy
      unfold fp
      constructor
      · intro h; have := a1 h; cases c <;> simp [this]
      · intro h; have := a2 h; cases c <;> simp [this])
    htm htd ⟨fun z hz => by rw [c1]; exact hF.m z hz, fun z hz => by rw [c1]; exact hF.d z hz⟩ hp hQ
  rw [List.length_map] at h1
  have e : wO p Q (l.map (fp c)) = (l.map fun x => p x.m * Q x.d).prod := by unfold wO; rw [List.map_map]; rfl
  rw [e] at h1
  refine Nat.le_trans (Nat.mul_le_mul_right _ (SP_NG2 c l hA hWl)) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h1

end

end Chess.R5.T.Ex
