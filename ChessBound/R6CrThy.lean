import ChessBound.R6CrKer
/-!
# Castling: letters of one side with `r` rooks on given squares

The rooks on given squares do not attack a king's square of the count, but they count for the promoted men: the state starts with `r` rooks. Copies of theorems
of `R5TableSide`, `R5TableSideK`, `R6TabCls`, `R6TabEnd` with this start (written by `research/r6t/gcr.py`).
-/

namespace Chess.R5.T.Typ.Cr
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-- Letters for the squares `L` with at most `c` attackers and at most `E` promoted men, `r` rooks besides. -/
def WWr (r c E : Nat) (L : List (Fl × Bool)) : Nat :=
  S (pi (L.map fun _ => K4)) fun u => if hc (L.zip u) ≤ c ∧ exS 0 r 0 0 0 (L.zip u) ≤ E then 1 else 0

theorem exS_rook {r : Nat} (hr : r ≤ 2) (z : List Cz) (hz : ∀ y ∈ z, y.2 ∈ K4) : z.length + r ≤ exS 0 r 0 0 0 z + 7 ∧ exS 0 r 0 0 0 z ≤ z.length := by
  have h1 := len_exS z hz
  have h2 : z.length = z.countP (fun y => decide (y.2 = .queen)) + z.countP (fun y => decide (y.2 = .rook)) +
      z.countP (fun y => decide (y.2 = .knight)) + z.countP (fun y => decide (y.2 = .bishop) && y.1.2) +
      z.countP (fun y => decide (y.2 = .bishop) && !y.1.2) := by
    clear h1
    induction z with
    | nil => rfl
    | cons y z ih =>
      have h1 := hz y List.mem_cons_self
      have h2 := ih fun w hw => hz w (List.mem_cons_of_mem _ hw)
      simp only [List.countP_cons, List.length_cons]
      obtain ⟨⟨f, b⟩, k⟩ := y
      rcases K4_cases h1 with h1 | h1 | h1 | h1 <;> simp only at h1 <;> subst h1 <;> cases b <;> simp <;> omega
  unfold exS at h1 ⊢; omega

theorem WWr_small {r c E : Nat} (hr : r ≤ 2) (L : List (Fl × Bool)) (h : E + 7 < L.length + r) : WWr r c E L = 0 := by
  unfold WWr
  apply S_eq_zero; intro u hu
  apply ite_eq_right
  rintro ⟨_, h2⟩
  have h3 := (exS_rook hr (L.zip u) fun y hy => pi_K4' L u hu _ (List.of_mem_zip hy).2).1
  have h4 : u.length = L.length := by simpa using length_of_mem_pi hu
  rw [List.length_zip, h4, Nat.min_self] at h3
  omega

theorem exSr_flip (r : Nat) (z : List Cz) : exS 0 r 0 0 0 z = exS 0 r 0 0 0 (z.map fun y => ((y.1.1, !y.1.2), y.2)) := by
  have e1 : ∀ k, (z.map fun y => ((y.1.1, !y.1.2), y.2)).countP (fun y => decide (y.2 = k)) =
      z.countP fun y => decide (y.2 = k) := fun k => by rw [List.countP_map]; rfl
  have e2 : (z.map fun y => ((y.1.1, !y.1.2), y.2)).countP (fun y => decide (y.2 = .bishop) && y.1.2) =
      z.countP fun y => decide (y.2 = .bishop) && !y.1.2 := by rw [List.countP_map]; rfl
  have e3 : (z.map fun y => ((y.1.1, !y.1.2), y.2)).countP (fun y => decide (y.2 = .bishop) && !y.1.2) =
      z.countP fun y => decide (y.2 = .bishop) && y.1.2 := by
    rw [List.countP_map]; congr 1; funext y; simp
  unfold exS; rw [e1, e1, e1, e2, e3]; omega

theorem WWr_perm (r c E : Nat) {L L' : List (Fl × Bool)} (h : L.Perm L') : WWr r c E L = WWr r c E L' :=
  S_word_perm K4 h (fun z => if hc z ≤ c ∧ exS 0 r 0 0 0 z ≤ E then 1 else 0) fun z z' h => by
    rw [hc_perm h, exS_perm _ _ _ _ _ h]

theorem WWr_flip (r c E : Nat) (L : List (Fl × Bool)) : WWr r c E L = WWr r c E (L.map fun x => (x.1, !x.2)) := by
  unfold WWr
  apply S_word_map (fun x : Fl × Bool => (x.1, !x.2)) L (fun z => if hc z ≤ c ∧ exS 0 r 0 0 0 z ≤ E then 1 else 0)
    (fun z => if hc z ≤ c ∧ exS 0 r 0 0 0 z ≤ E then 1 else 0)
  intro u _
  have := exSr_flip r (L.zip u)
  apply ite_iff
  rw [← this]
  simp only [hc, List.countP_map, Function.comp_def]

theorem WWr_diag (r E : Nat) (L : List (Fl × Bool)) :
    WWr r 0 E L = WWr r 0 E (L.map fun x => (x.1, if x.1 = .g then false else x.2)) := by
  unfold WWr
  apply S_word_map (fun x : Fl × Bool => (x.1, if x.1 = .g then false else x.2)) L
    (fun z => if hc z ≤ 0 ∧ exS 0 r 0 0 0 z ≤ E then 1 else 0) (fun z => if hc z ≤ 0 ∧ exS 0 r 0 0 0 z ≤ E then 1 else 0)
  intro u _
  have h1 : hc ((L.zip u).map fun y => ((y.1.1, if y.1.1 = .g then false else y.1.2), y.2)) = hc (L.zip u) := by
    simp only [hc, List.countP_map, Function.comp_def]
  rw [h1]
  by_cases h : hc (L.zip u) ≤ 0
  · have h2 : exS 0 r 0 0 0 (L.zip u) =
        exS 0 r 0 0 0 ((L.zip u).map fun y => ((y.1.1, if y.1.1 = .g then false else y.1.2), y.2)) := by
      simp only [exS, List.countP_map, Function.comp_def]
      have h3 : ∀ y ∈ L.zip u, ¬ hits y.1.1 y.2 = true := by
        rw [Nat.le_zero] at h; exact List.countP_eq_zero.1 h
      have h4 : ∀ y ∈ L.zip u, y.2 = .bishop → y.1.1 ≠ .g := by
        intro y hy h5 h6; apply h3 y hy; rw [h5, h6]; rfl
      congr 1
      · congr 3
        apply List.countP_congr; intro y hy
        by_cases h5 : y.2 = .bishop
        · simp [h4 y hy h5]
        · simp [h5]
      · congr 2
        apply List.countP_congr; intro y hy
        by_cases h5 : y.2 = .bishop
        · simp [h4 y hy h5]
        · simp [h5]
    rw [h2]
  · simp only [h, false_and]

theorem GFr_digits {r : Nat} (hr : r ≤ 2) (c : Nat) (L : List (Fl × Bool)) (h : L.length ≤ 15) :
    GF L c 0 r 0 0 0 < xb ^ 16 ∧ ∀ E, WWr r c E L = S (List.range (E + 1)) fun e => GF L c 0 r 0 0 0 / xb ^ e % xb := by
  have hB : S (pi (L.map fun _ => K4)) (fun u => if hc (L.zip u) ≤ c then 1 else 0) < xb := by
    refine Nat.lt_of_le_of_lt (S_mono (g := fun _ => 1) fun u _ => by split <;> omega) ?_
    rw [S_pi_K4]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)
  have e1 : GF L c 0 r 0 0 0 = S (pi (L.map fun _ => K4)) fun u => (if hc (L.zip u) ≤ c then 1 else 0) * xb ^ exS 0 r 0 0 0 (L.zip u) := by
    rw [GF_eq L c 0 r 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
    apply S_congr; intro u _; split
    · rw [Nat.one_mul]
    · rw [Nat.zero_mul]
  rw [e1]
  constructor
  · have := S_lt_pow (pi (L.map fun _ => K4)) (fun u => if hc (L.zip u) ≤ c then 1 else 0) (fun u => exS 0 r 0 0 0 (L.zip u)) xb 16 hB
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (S_congr fun u hu => ?_)) this
    have h1 := (exS_rook hr (L.zip u) fun y hy => pi_K4' L u hu _ (List.of_mem_zip hy).2).2
    have h2 : u.length = L.length := by simpa using length_of_mem_pi hu
    have h3 : exS 0 r 0 0 0 (L.zip u) < 16 := by rw [List.length_zip, h2] at h1; omega
    exact (ite_eq_left h3).symm
  · intro E
    simp only [S_digit _ _ _ _ _ hB]
    unfold WWr
    rw [S_comm]
    apply S_congr; intro u _
    rw [S_ite_eq (List.range (E + 1)) List.nodup_range (exS 0 r 0 0 0 (L.zip u)) fun _ => if hc (L.zip u) ≤ c then 1 else 0]
    simp only [List.mem_range]
    by_cases h1 : hc (L.zip u) ≤ c <;> by_cases h2 : exS 0 r 0 0 0 (L.zip u) ≤ E
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (by omega)]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp

/-! ## The check of a table -/

noncomputable def chkUr (r : Nat) (γ : Bool) (c a5 : Nat) (lim : Nat → (Nat × Nat × Nat × Nat) → Nat → Nat) (u : Nat) : Bool :=
  (List.range (16 - u)).all fun F => (List.range (F + 1)).all fun fd =>
    chkP (lim F) (pats a5 u) (getV (iterV fd (.n, true) (iterV (F - fd) (.n, false) (mkV (hor γ (pats a5 u))))) c 0 r 0 0 0)

theorem chkPr_ok {r : Nat} (hr : r ≤ 2) (lim : (Nat × Nat × Nat × Nat) → Nat → Nat) (c : Nat) (e : (Nat × Nat × Nat × Nat) → List (Fl × Bool))
    (ps : List (Nat × Nat × Nat × Nat)) (hl : ∀ p ∈ ps, (e p).length ≤ 15) (h : chkP lim ps (PG (ps.map e) c 0 r 0 0 0) = true) :
    ∀ p ∈ ps, ∀ E < 9, WWr r c E (e p) ≤ lim p E := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    have h : (cumle (lim p) 9 0 0 (PG ((p :: ps).map e) c 0 r 0 0 0 % Yb) && chkP lim ps (PG ((p :: ps).map e) c 0 r 0 0 0 / Yb)) = true := h
    have e1 : PG ((p :: ps).map e) c 0 r 0 0 0 = GF (e p) c 0 r 0 0 0 + Yb * PG (ps.map e) c 0 r 0 0 0 := rfl
    have h1 := GFr_digits hr c (e p) (hl p List.mem_cons_self)
    have hY : 0 < Yb := by decide
    have h0 : GF (e p) c 0 r 0 0 0 < Yb := h1.1
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt h0, Nat.zero_add,
      Bool.and_eq_true] at h
    intro p' hp' E hE
    rcases List.mem_cons.1 hp' with rfl | hp'
    · have := cumle_ok _ _ _ _ _ h.1 E hE
      rw [h1.2 E]
      simpa using this
    · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h.2 p' hp' E hE

theorem chkUr_ok {r : Nat} (hr : r ≤ 2) {γ : Bool} {c a5 : Nat} (hc : c < 2) {lim : Nat → (Nat × Nat × Nat × Nat) → Nat → Nat} {u : Nat}
    (h : chkUr r γ c a5 lim u = true) {a b g k fd fl : Nat} (h1 : a < a5) (h2 : a + b ≤ 4) (h3 : g ≤ 4) (h4 : k ≤ 8)
    (h5 : a + b + g + k = u) (h6 : fd + fl + u ≤ 15) {E : Nat} (hE : E ≤ 8) :
    WWr r c E (List.replicate fd (.n, true) ++ (List.replicate fl (.n, false) ++ flg γ (a, b, g, k))) ≤ lim (fd + fl) (a, b, g, k) E := by
  have h7 := List.all_eq_true.1 (List.all_eq_true.1 h (fd + fl) (List.mem_range.2 (by omega))) fd (List.mem_range.2 (by omega))
  rw [show fd + fl - fd = fl by omega,
    iter_PG fd (.n, true) (iter_PG fl (.n, false) ((getV_mkV _).trans (hor_ok γ (pats a5 u)))) c 0 r 0 0 0 hc (by omega) (by omega) (by omega)
      (by omega) (by omega), List.map_map, List.map_map] at h7
  refine chkPr_ok hr _ c _ (pats a5 u) (fun p hp => ?_) h7 (a, b, g, k) (mem_pats h1 h2 h3 h4 h5) E (by omega)
  have := (beq_iff _ _).1 (List.mem_filter.1 hp).2
  simp only [Function.comp, List.length_append, List.length_replicate, flg, List.length_nil]
  omega

theorem sider_ok {r : Nat} (hr : r ≤ 2) {γ : Bool} {c a5 : Nat} (hc : c < 2) {lim : Nat → (Nat × Nat × Nat × Nat) → Nat → Nat} {G : Nat → Nat → Nat → Nat}
    (hG : ∀ F p E, lim F p E = G F (45 * (p.1 + p.2.1) + 9 * p.2.2.1 + p.2.2.2) E)
    (h : ∀ u < 17, chkUr r γ c a5 lim u = true) (L : List (Fl × Bool)) (h1 : L.count (.g, !γ) = 0) (h2 : L.count (.h, true) = 0)
    (h3 : L.count (.o, true) < a5) (ho : L.countP (fun x => decide (x.1 = .o)) ≤ 4) (hg : L.countP (fun x => decide (x.1 = .g)) ≤ 4)
    (hh : L.countP (fun x => decide (x.1 = .h)) ≤ 8) {E : Nat} (hE : E ≤ 8) :
    WWr r c E L ≤ G (L.countP fun x => decide (x.1 = .n))
      (45 * L.countP (fun x => decide (x.1 = .o)) + 9 * L.countP (fun x => decide (x.1 = .g)) + L.countP (fun x => decide (x.1 = .h))) E := by
  by_cases hl : 16 ≤ L.length
  · rw [WWr_small hr L (by omega)]; exact Nat.zero_le _
  · have hlen := length_four L
    have c1 := count_two L .n
    have c2 := count_two L .o
    have c3 := count_two L .g
    have c4 := count_two L .h
    have c5 : L.count (.g, true) + L.count (.g, false) = L.count (.g, γ) := by cases γ <;> simp_all
    rw [WWr_perm r c E (canonL γ L h1 h2)]
    refine Nat.le_trans (chkUr_ok hr hc (h (L.count (.o, true) + L.count (.o, false) + L.count (.g, γ) + L.count (.h, false)) (by omega)) h3
      (by omega) (by omega) (by omega) rfl (by omega) hE) (Nat.le_of_eq ?_)
    rw [hG, c1, c2, c3, c4, c5, h2, Nat.zero_add]

/-! ## Letters of a list of officers -/

/-- Promoted men of one side with `r` rooks besides. -/
def exN (r : Nat) (z : List (Of × Kind)) : Nat := exS 0 r 0 0 0 (z.map fun y => ((y.1.m, y.1.dark), y.2))

/-- Letters of `D`: none attacks. -/
def wdN (r E : Nat) (Y : List Of) : Nat :=
  S (pi (Y.map fun _ => K4)) fun v => if noh (Y.zip v) = true ∧ exN r (Y.zip v) ≤ E then 1 else 0

/-- Letters of `M`: at most one attacks. -/
def wmN (r E : Nat) (X : List Of) : Nat :=
  S (pi (X.map fun _ => K4)) fun u => if (X.zip u).countP (fun y => hits y.1.d y.2) ≤ 1 ∧ exN r (X.zip u) ≤ E then 1 else 0

theorem split_le_TTr {cm wd : (Fl → Nat) → Nat → Nat} (hT : Tp cm wd) (r : Nat) {α β A M C : Nat} (hA : A ≤ 8) (hM : M ≤ 8) {W : Nat → List Of → Nat} (l : List Of)
    (hW : ∀ X E, (∀ x ∈ X, x ∈ l) → E ≤ 8 → Lim (kd (X.map fl2)) → α * W E X ≤ β * cm (kd (X.map fl2)) E)
    (hD : ∀ Y E, (∀ x ∈ Y, x ∈ l) → E ≤ 8 → Lim (km (Y.map fl2)) → wdN r E Y ≤ S (List.range (E + 1)) (wd (km (Y.map fl2))))
    (h3 : Lim (km (l.map fl2))) (h4 : Lim (kd (l.map fl2))) :
    α * S (spl l) (fun p => S (pi (p.2.map fun _ => K4)) fun v =>
        if noh (p.2.zip v) = true ∧ exN r (p.2.zip v) ≤ M then W (min A (C - exN r (p.2.zip v))) p.1 else 0) ≤
      β * TT cm wd A M C (l.map fl2) := by
  unfold TT
  rw [S_spl_map fl2 l fun X Y => S (List.range (M + 1)) fun e => wd (km Y) e * cm (kd X) (min A (C - e))]
  rw [← S_mul_left, ← S_mul_left]
  apply S_mono; intro p hp
  have hc : ∀ x, kd (p.1.map fl2) x ≤ kd (l.map fl2) x ∧ km (p.2.map fl2) x ≤ km (l.map fl2) x := by
    intro x
    unfold kd km
    simp only [List.countP_map]
    have e1 := spl_countP ((fun y : Fl × Fl => decide (y.2 = x)) ∘ fl2) hp
    have e2 := spl_countP ((fun y : Fl × Fl => decide (y.1 = x)) ∘ fl2) hp
    omega
  have hm := spl_mem hp
  have l1 : Lim (kd (p.1.map fl2)) := h4.mono fun x => (hc x).1
  have l2 : Lim (km (p.2.map fl2)) := h3.mono fun x => (hc x).2
  rw [← S_mul_left]
  refine Nat.le_trans (S_mono (g := fun v => if noh (p.2.zip v) = true ∧ exN r (p.2.zip v) ≤ M then
      β * cm (kd (p.1.map fl2)) (min A (C - exN r (p.2.zip v))) else 0) fun v _ => ?_)
    (Nat.le_trans (abel (pi (p.2.map fun _ => K4)) (fun v => noh (p.2.zip v))
      (fun v => exN r (p.2.zip v)) (wd (km (p.2.map fl2))) M (fun E hE => hD p.2 E hm.2 (by omega) l2)
      (fun e => β * cm (kd (p.1.map fl2)) (min A (C - e)))
      fun e => Nat.mul_le_mul_left _ (cm_mono' hT l1 (by omega) (by omega))) (Nat.le_of_eq ?_))
  · split
    · exact hW p.1 _ hm.1 (by omega) l1
    · exact Nat.le_refl _
  · rw [← S_mul_left]
    apply S_congr; intro e _
    exact Nat.mul_left_comm _ _ _

/-- The sum over the splits, `W` for the letters of `M`, `r` rooks of `D` besides. -/
def SPr (r : Nat) (W : Nat → List Of → Nat) (A M C : Nat) (l : List Of) : Nat :=
  S (spl l) fun p => S (pi (p.2.map fun _ => K4)) fun v =>
    if noh (p.2.zip v) = true ∧ exN r (p.2.zip v) ≤ M then W (min A (C - exN r (p.2.zip v))) p.1 else 0

theorem len_exN {r : Nat} (hr : r ≤ 2) (z : List (Of × Kind)) (hz : ∀ y ∈ z, y.2 ∈ K4) : z.length + r ≤ exN r z + 7 := by
  have h := (exS_rook hr (z.map fun y => ((y.1.m, y.1.dark), y.2)) fun y hy => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy; exact hz w hw).1
  rwa [List.length_map] at h

theorem SPr_zero {r : Nat} (hr : r ≤ 2) {W : Nat → List Of → Nat} {μ A M C : Nat} {l : List Of} (hW : ∀ X E, E + 7 < X.length + μ → W E X = 0)
    (hM : M ≤ C) (h : C + 14 < l.length + (μ + r)) : SPr r W A M C l = 0 := by
  unfold SPr
  apply S_eq_zero; intro p hp
  apply S_eq_zero; intro v hv
  split
  · rename_i h1
    obtain ⟨h2, h3⟩ := pi_K4o p.2 v hv
    have h4 := len_exN hr (p.2.zip v) fun y hy => h2 _ (List.of_mem_zip hy).2
    rw [List.length_zip, h3] at h4
    have h5 := spl_length hp
    apply hW; omega
  · rfl

/-! ## The certificate -/

/-- All rows of a certificate for the table `W` of `D`. -/
def Rows (W : List Nat) (tl : List (List (List Nat × Nat × Nat))) (c : Ct) : Prop := ∀ m, m + c.μ ≤ 26 → ∃ X, XOk W X m ∧ ∀ v < 225, m + sz v + c.μ ≤ 26 →
  chkR c X (sz v) v (m + sz v + c.μ) (nth tl [] (m + sz v + c.μ)) = true

theorem cert_mainr {W₀ : List Nat} {tl : List (List (List Nat × Nat × Nat))} {r μM : Nat} (hr : r ≤ 2) {c : Ct} (hμ : c.μ = μM + r) (hP : chkP0 c.P = true) (hm : chkMonoP c.P = true) (hT : Tp (liftK (cfP c.P)) (liftK (gw W₀))) (hR : Rows W₀ tl c)
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} (hF : R6.Few6 tm td l)
    (hg : R6.dbl6 l ≤ R6.fre6 l) {α β : Nat} {W : Nat → List Of → Nat}
    (hW : ∀ X E, (∀ x ∈ X, x ∈ l) → E ≤ 8 → Lim (kd (X.map fl2)) → α * W E X ≤ β * liftK (cfP c.P) (kd (X.map fl2)) E)
    (hW0 : ∀ X E, E + 7 < X.length + μM → W E X = 0)
    (hDs : ∀ Y E, (∀ x ∈ Y, x ∈ l) → E ≤ 8 → Lim (km (Y.map fl2)) → wdN r E Y ≤ S (List.range (E + 1)) (liftK (gw W₀) (km (Y.map fl2))))
    {a b f : Nat} (h30 : l.length + c.μ + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b)
    (hG : 2 * a + 2 * b + (l.length + c.μ) ≤ 38 + f) {K : Nat} (hok : (nth tl [] (l.length + c.μ)).all (fun t => okE t.1) = true)
    (hcv : l.length + c.μ ≤ 14 + (38 + f - (2 * a + 2 * b + (l.length + c.μ))) → ∃ t ∈ nth tl [] (l.length + c.μ), (if td < 3 then t.2.1 else t.2.2) ≤ K ∧
      covL (8 - a) (38 + f - (2 * a + 2 * b + (l.length + c.μ))) t.1 0 (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))) + 1) = true) :
    α * SPr r W (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ)))) (38 + f - (2 * a + 2 * b + (l.length + c.μ))) l *
        (c.den * 2 ^ 20 * (8 * c.D) ^ l.length) ≤
      β * (K * (c.num * nth (nth (nth c.fac [] (R6.grp6 tm)) [] td) 0 (l.length + c.μ) *
        wG R6.wM (qC c td) (l.map fl2))) := by
  by_cases h0 : 38 + f - (2 * a + 2 * b + (l.length + c.μ)) + 14 < l.length + c.μ
  · rw [SPr_zero hr hW0 (Nat.min_le_right _ _) (by omega), Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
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
  have hs := split_le_TTr hT r (α := α) (β := β) (A := 8 - a) (M := min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))))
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
  obtain ⟨t, ht, c1, c3⟩ := hcv (by omega)
  have hk := chkR_ok hX hP v1 (by omega) hok hrow ht htm htd v2 q2 q1
  have hlen : c.P.length ≤ 225 := by unfold chkP0 at hP; rw [Bool.and_eq_true] at hP; exact Nat.le_of_ble_eq_true hP.1
  have hcov := covL_ok (φ := fun E e => uval (cfP c.P) (gw W₀) (sz (ix j) + F) (ix i) E e (ix j)) (fun E E' e hE hE' => by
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
      have := List.all_eq_true.1 hok t ht
      unfold okE at this
      rw [Bool.and_eq_true, List.all_eq_true] at this
      exact Nat.le_of_ble_eq_true (this.2 E hE)) 0 _ c3
  have hu : (S (List.range (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))) + 1)) fun e =>
      uval (cfP c.P) (gw W₀) (sz (ix j) + F) (ix i) (min (8 - a) (38 + f - (2 * a + 2 * b + (l.length + c.μ)) - (0 + e))) (0 + e) (ix j)) =
      lamD (ix j) * TT (liftK (cfP c.P)) (liftK (gw W₀)) (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + c.μ))))
        (38 + f - (2 * a + 2 * b + (l.length + c.μ))) (canon i j F) := by
    rw [TT_T1, ← S_mul_left]
    apply S_congr; intro e _
    unfold uval
    rw [ite_eq_left (by omega), t1, t2, Nat.add_sub_cancel_left, Nat.zero_add]
  rw [hu] at hcov
  have hfin := weightsC c (F := F) v2
    (Nat.le_trans hcov (Nat.le_trans hk (Nat.mul_le_mul_right _ c1)))
  rw [show sz (ix i) + sz (ix j) + F = l.length by omega, t1, t2] at hfin
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hs (Nat.mul_le_mul_left _ h5))) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hfin

/-! ## Castling: definitions as in `Chess.R7` (`R7CardC`), with the weights `56, 60` of `64` at `D`'s king -/

/-- The rooks as officers without a class; the flag is the color of the square. -/
def rkL (rw rb : List Bool) : List (Of × Piece) :=
  rw.map (fun x => (⟨.n, .n, x⟩, ⟨.white, .rook⟩)) ++ rb.map fun x => (⟨.n, .n, x⟩, ⟨.black, .rook⟩)

/-- Number of ways to choose the pieces of the officers `l` if there are the rooks `rk` too. -/
def NNR (a b f : Nat) (l : List Of) (rk : List (Of × Piece)) : Nat :=
  S (pi (l.map fun _ => Lt)) fun τ => if okL a b f (l ++ rk.map (·.1)) (τ ++ rk.map (·.2)) then 1 else 0

/-- Weight of a class at `D`'s king for castling, times 64. -/
def wDR : Fl → Nat | .n => 64 | .h => 60 | _ => 56

def wtR (l : List Of) : Nat := (l.map fun x => R6.wM x.m * wDR x.d).prod

/-- `nw` rooks of `M` and `nb` rooks of `D` on given squares; `C` contains the factor for `nw`, `nb` and counts all officers. -/
def TabR (tm td nw nb : Nat) (C : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (l : List Of) (rw rb : List Bool) (c : Bool) (a b f : Nat),
  R6.Few6 tm td l → R6.Col6 c l → rw.length = nw → rb.length = nb → l.length + (nw + nb) + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NNR a b f l (rkL rw rb) * 16 * 2 ^ 20 * 512 ^ l.length ≤ C (l.length + (nw + nb)) a b f * wtR l * (16 + 3 * R6.bad6 l)

/-! ## The sum over the splits -/

theorem sd_rk (rw rb : List Bool) : sd .white (rkL rw rb) = rw.map (fun x => ((⟨.n, .n, x⟩ : Of), Kind.rook)) ∧
    sd .black (rkL rw rb) = rb.map fun x => ((⟨.n, .n, x⟩ : Of), Kind.rook) := by
  unfold rkL
  rw [sd_append, sd_append]
  have h1 : ∀ (c d : Color) (l : List Bool), sd c (l.map fun x => ((⟨.n, .n, x⟩ : Of), (⟨d, .rook⟩ : Piece))) =
      if d = c then l.map (fun x => ((⟨.n, .n, x⟩ : Of), Kind.rook)) else [] := by
    intro c d l
    induction l with
    | nil => split <;> rfl
    | cons x l ih =>
      unfold sd at ih ⊢
      simp only [List.map_cons, List.filterMap_cons, ih]
      by_cases h : d = c <;> simp [h]
  rw [h1, h1, h1, h1]
  exact ⟨by simp, by simp⟩

theorem ex1_rk (z : List (Of × Kind)) (rs : List Bool) : ex1 (z ++ rs.map fun x => ((⟨.n, .n, x⟩ : Of), Kind.rook)) = exN rs.length z := by
  have h : ∀ q : Of × Kind → Bool, (rs.map fun x => ((⟨.n, .n, x⟩ : Of), Kind.rook)).countP q = rs.countP fun x => q (⟨.n, .n, x⟩, .rook) :=
    fun q => by rw [List.countP_map]; rfl
  unfold ex1 exN exS
  simp only [List.countP_append, h, List.countP_map, Function.comp_def]
  simp
  omega

theorem NNR_le (a b f : Nat) (l : List Of) (rw rb : List Bool) (ha : a ≤ 8) (hb : b ≤ 8) :
    NNR a b f l (rkL rw rb) ≤ if 2 * a + 2 * b + (l.length + (rw.length + rb.length)) ≤ 38 + f then
      SPr rb.length (wmN rw.length) (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + (rw.length + rb.length)))))
        (38 + f - (2 * a + 2 * b + (l.length + (rw.length + rb.length)))) l else 0 := by
  have hz : ∀ τ ∈ pi (l.map fun _ => Lt), (l ++ (rkL rw rb).map (·.1)).zip (τ ++ (rkL rw rb).map (·.2)) = l.zip τ ++ rkL rw rb := by
    intro τ hτ
    have l1 : τ.length = l.length := by simpa using length_of_mem_pi hτ
    rw [List.zip_append l1.symm, List.zip_map', List.map_id'']
    intro y; rfl
  have hlr : (rkL rw rb).length = rw.length + rb.length := by unfold rkL; simp
  have key : ∀ τ ∈ pi (l.map fun _ => Lt), okL a b f (l ++ (rkL rw rb).map (·.1)) (τ ++ (rkL rw rb).map (·.2)) = true →
      2 * a + 2 * b + (l.length + (rw.length + rb.length)) ≤ 38 + f ∧
      (sd .white (l.zip τ)).countP (fun y => hits y.1.d y.2) ≤ 1 ∧ noh (sd .black (l.zip τ)) = true ∧
      a + exN rw.length (sd .white (l.zip τ)) ≤ 8 ∧ b + exN rb.length (sd .black (l.zip τ)) ≤ 8 ∧
      2 * a + 2 * b + (l.length + (rw.length + rb.length)) + (exN rw.length (sd .white (l.zip τ)) + exN rb.length (sd .black (l.zip τ))) ≤ 38 + f := by
    intro τ hτ h
    unfold okL at h
    dsimp only at h
    rw [hz τ hτ] at h
    simp only [Bool.and_eq_true, exL_sd, sd_append, (sd_rk rw rb).1, (sd_rk rw rb).2, ex1_rk, List.length_append, List.length_map, hlr] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h2 := Nat.le_of_ble_eq_true h2
    have h3 := Nat.le_of_ble_eq_true h3
    have h4 := Nat.le_of_ble_eq_true h4
    have h5 := Nat.le_of_ble_eq_true h5
    refine ⟨by omega, ?_, ?_, h3, h4, by omega⟩
    · rw [sd_countP .white fun o k => hits o.d k]
      rw [List.countP_append] at h2; omega
    · unfold noh
      rw [List.all_append, Bool.and_eq_true] at h1
      have h1 := h1.1
      rw [List.all_eq_true] at h1 ⊢
      intro y hy
      unfold sd at hy
      obtain ⟨w, hw, hw2⟩ := List.mem_filterMap.1 hy
      have := h1 w hw
      split at hw2
      · rename_i hc; cases hw2; simpa [hc] using this
      · cases hw2
  by_cases hn : 2 * a + 2 * b + (l.length + (rw.length + rb.length)) ≤ 38 + f
  · rw [ite_eq_left hn]
    generalize hC : 38 + f - (2 * a + 2 * b + (l.length + (rw.length + rb.length))) = C at *
    let G : List (Of × Kind) → List (Of × Kind) → Nat := fun x y =>
      if x.countP (fun y => hits y.1.d y.2) ≤ 1 ∧ noh y = true ∧ exN rw.length x ≤ 8 - a ∧ exN rb.length y ≤ 8 - b ∧ exN rw.length x + exN rb.length y ≤ C then 1 else 0
    have h1 : NNR a b f l (rkL rw rb) ≤ S (pi (l.map fun _ => Lt)) fun τ => G (sd .white (l.zip τ)) (sd .black (l.zip τ)) := by
      unfold NNR; apply S_mono; intro τ hτ
      apply ite_le_ite
      intro h
      obtain ⟨_, h2, h3, h4, h5, h6⟩ := key τ hτ h
      exact ⟨h2, h3, by omega, by omega, by omega⟩
    refine Nat.le_trans h1 ?_
    rw [S_split]
    unfold SPr
    apply S_mono; intro p _
    rw [S_comm]
    apply S_mono; intro v _
    by_cases h : noh (p.2.zip v) = true ∧ exN rb.length (p.2.zip v) ≤ min (8 - b) C
    · rw [ite_eq_left h]
      unfold wmN
      apply S_mono; intro u _
      apply ite_le_ite
      rintro ⟨h2, _, h4, h5, h6⟩
      exact ⟨h2, by omega⟩
    · rw [ite_eq_right h, S_eq_zero]; · exact Nat.le_refl _
      intro u _
      apply ite_eq_right
      rintro ⟨_, h3, h4, h5, h6⟩
      exact h ⟨h3, by omega⟩
  · rw [ite_eq_right hn]
    unfold NNR
    rw [S_eq_zero]; · exact Nat.le_refl _
    intro τ hτ
    apply ite_eq_right
    intro h; exact hn (key τ hτ h).1

/-! ## The letters against their tables -/

theorem wmN_WW (r E : Nat) (X : List Of) (c : Bool) : wmN r E X = WWr r 1 E (cl c X) := by
  have h1 : wmN r E X = WWr r 1 E (X.map fun x => (x.d, x.dark)) := by
    unfold wmN WWr
    apply S_word_map (fun x : Of => (x.d, x.dark)) X
      (fun z => if z.countP (fun y => hits y.1.d y.2) ≤ 1 ∧ exN r z ≤ E then 1 else 0) (fun z => if hc z ≤ 1 ∧ exS 0 r 0 0 0 z ≤ E then 1 else 0)
    intro u _
    apply ite_iff
    simp only [hc, exN, exS, List.countP_map, Function.comp_def]
  rw [h1]
  cases c with
  | true => rfl
  | false => rw [WWr_flip, List.map_map]; rfl

theorem wdN_WW (r E : Nat) (X : List Of) : wdN r E X = WWr r 0 E (X.map fun x => (x.m, x.dark)) := by
  unfold wdN WWr
  apply S_word_map (fun x : Of => (x.m, x.dark)) X
    (fun z => if noh z = true ∧ exN r z ≤ E then 1 else 0) (fun z => if hc z ≤ 0 ∧ exS 0 r 0 0 0 z ≤ E then 1 else 0)
  intro u _
  apply ite_iff
  have : noh (X.zip u) = true ↔ hc ((X.zip u).map fun y => ((y.1.m, y.1.dark), y.2)) ≤ 0 := by
    unfold noh hc
    rw [List.countP_map, Nat.le_zero]
    exact all_countP (fun y : Of × Kind => hits y.1.m y.2) (X.zip u)
  rw [this]; rfl

theorem wmN_ok {r : Nat} (hr : r ≤ 2) {P : List Nat} (hM : ∀ u < 17, chkUr r true 1 5 (limS P) u = true) (X : List Of) (E : Nat) (c : Bool) (hc : Cd c X)
    (hE : E ≤ 8) (hL : Lim (kd (X.map fl2))) : wmN r E X ≤ liftK (cfP P) (kd (X.map fl2)) E := by
  rw [wmN_WW r E X c]
  obtain ⟨l1, l2, l3⟩ := hL
  have := sider_ok hr (γ := true) (c := 1) (a5 := 5) (lim := limS P) (G := cfP P) (by omega) (fun _ _ _ => rfl) hM (cl c X) (cl_g hc) (cl_h hc)
    (by have := count_two (cl c X) .o; rw [cl_countP] at this; omega) (by rw [cl_countP]; exact l1) (by rw [cl_countP]; exact l2) (by rw [cl_countP]; exact l3) hE
  simp only [cl_countP] at this
  exact this

theorem wmN_small {r : Nat} (hr : r ≤ 2) {E : Nat} {X : List Of} (h : E + 7 < X.length + r) : wmN r E X = 0 := by
  rw [wmN_WW r E X true]
  exact WWr_small hr _ (by unfold cl; rw [List.length_map]; exact h)

noncomputable def wcN (W : List Nat) (F k E : Nat) : Nat := Nat.rec (gw W F k 0) (fun e ih => Nat.add ih (gw W F k (Nat.succ e))) E

theorem wcN_eq (W : List Nat) (F k E : Nat) : wcN W F k E = S (List.range (E + 1)) (gw W F k) := by
  induction E with
  | zero => show gw W F k 0 = _; simp [List.range_succ]
  | succ E ih => rw [S_range_succ, ← ih]; rfl

noncomputable def limN (W : List Nat) (F : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat := wcN W F (45 * (p.1 + p.2.1) + 9 * p.2.2.1 + p.2.2.2) E

theorem wdN_ok {r : Nat} (hr : r ≤ 2) {W : List Nat} (hD : ∀ u < 17, chkUr r false 0 5 (limN W) u = true) : ∀ (X : List Of) (E : Nat) (c : Bool), E ≤ 8 →
    (∀ x ∈ X, x.m = .h → x.dark = c) → Lim (km (X.map fl2)) → wdN r E X ≤ S (List.range (E + 1)) (liftK (gw W) (km (X.map fl2))) := by
  have key : ∀ (X : List (Fl × Bool)) (E : Nat), E ≤ 8 → X.count (.h, true) = 0 →
      X.countP (fun x => decide (x.1 = .o)) ≤ 4 → X.countP (fun x => decide (x.1 = .g)) ≤ 4 → X.countP (fun x => decide (x.1 = .h)) ≤ 8 →
      WWr r 0 E X ≤ S (List.range (E + 1)) (liftK (gw W) fun f => X.countP fun x => decide (x.1 = f)) := by
    intro X E hE a2 b1 b2 b3
    rw [WWr_diag]
    have e2 : ∀ f, (X.map fun x => (x.1, if x.1 = .g then false else x.2)).countP (fun x => decide (x.1 = f)) =
        X.countP fun x => decide (x.1 = f) := by intro f; rw [List.countP_map]; rfl
    have a1 : (X.map fun x => (x.1, if x.1 = .g then false else x.2)).count (.g, true) = 0 := by
      rw [List.count_eq_zero]; intro hm
      obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
      have e3 := congrArg Prod.fst hx2
      have e4 := congrArg Prod.snd hx2
      simp only at e3 e4; rw [ite_eq_left e3] at e4; cases e4
    have a3 : (X.map fun x => (x.1, if x.1 = .g then false else x.2)).count (.h, true) = 0 := by
      rw [List.count_eq_zero]; intro hm
      obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
      have e3 := congrArg Prod.fst hx2
      have e4 := congrArg Prod.snd hx2
      simp only at e3 e4
      rw [ite_eq_right (by rw [e3]; decide)] at e4
      exact List.count_eq_zero.1 a2 (by rw [← e3, ← e4]; exact hx)
    have := sider_ok hr (γ := false) (c := 0) (a5 := 5) (lim := limN W) (G := wcN W) (by omega) (fun _ _ _ => rfl) hD _ a1 a3
      (by have := count_two (X.map fun x => (x.1, if x.1 = .g then false else x.2)) .o; rw [e2] at this; omega)
      (by rw [e2]; exact b1) (by rw [e2]; exact b2) (by rw [e2]; exact b3) hE
    rw [e2, e2, e2, e2, wcN_eq] at this
    exact this
  intro X E c hE hc hL
  rw [wdN_WW]
  have e1 : ∀ f, km (X.map fl2) f = (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f) := by
    intro f; unfold km; rw [List.countP_map, List.countP_map]; rfl
  have hL' : Lim fun f => (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f) := hL.mono fun f => Nat.le_of_eq (e1 f).symm
  have c0 : ∀ b : Bool, c = !b → (X.map fun x => (x.m, x.dark)).count (.h, b) = 0 := by
    intro b hb
    rw [List.count_eq_zero]; intro hm
    obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
    have := hc x hx (congrArg Prod.fst hx2)
    have e2 := congrArg Prod.snd hx2
    simp only at e2; rw [e2, hb] at this; cases b <;> cases this
  rw [show km (X.map fl2) = _ from funext e1]
  cases c with
  | false =>
    exact key _ E hE (c0 true rfl) hL'.1 hL'.2.1 hL'.2.2
  | true =>
    rw [WWr_flip]
    have e2 : ∀ f, ((X.map fun x => (x.m, x.dark)).map fun x => (x.1, !x.2)).countP (fun x => decide (x.1 = f)) =
        (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f) := by intro f; rw [List.countP_map]; rfl
    have c1 : ((X.map fun x => (x.m, x.dark)).map fun x => (x.1, !x.2)).count (.h, true) =
        (X.map fun x => (x.m, x.dark)).count (.h, false) := by
      unfold List.count; rw [List.countP_map]; apply List.countP_congr; intro x _
      simp only [Function.comp, beq_iff_eq, Prod.ext_iff]; cases x.2 <;> simp
    rw [show (fun f => (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f)) = _ from funext fun f => (e2 f).symm]
    refine key _ E hE (by rw [c1]; exact c0 false rfl) ?_ ?_ ?_
    · rw [e2]; exact hL'.1
    · rw [e2]; exact hL'.2.1
    · rw [e2]; exact hL'.2.2

end Chess.R5.T.Typ.Cr
