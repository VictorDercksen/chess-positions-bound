import ChessBound.CountBoard
/-!
# Counting boards that agree with a pattern
-/

namespace Chess.Count

/-! ## Bounds for the letters on the holes of a pawn pattern -/

/-- Ways to place the free kings on `n` squares. -/
def kingW (kw kb n : Nat) : Nat :=
  (if kw = 1 then n else 1) * (if kb = 1 then n - kw else 1)

theorem asg_allG (a b m x kw kb : Nat) (hw : kw ≤ 1) (hb : kb ≤ 1) (ps : List Sq) :
    asg (allG kw kb) ps (matF a b m x kw kb) ≤
      kingW kw kb ps.length * matSum a b m x (ps.length - kw - kb) := by
  have noK : ∀ c l, ∀ g ∈ sideG isDark c, l = Lt.K → ∀ d (p : Sq), g p ≠ some (.m d l) := by
    intro c l g hg hl d p
    subst hl
    simp only [sideG, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · cases c <;> cases d <;> cases hh : isDark p <;> simp [gB, hh]
    · simp [gL]
    · simp [gL]
    · simp [gL]
  have noKr : ∀ g ∈ sideG isDark .white ++ (sideG isDark .black ++ [gE]), ∀ d (p : Sq),
      g p ≠ some (.m d .K) := by
    intro g hg d p
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg | rfl
    · exact noK _ _ g hg rfl d p
    · exact noK _ _ g hg rfl d p
    · simp [gE]
  have base : ∀ (qs : List Sq) (μ : Tag → Nat), (∀ c l, l ≠ .K → μ (.m c l) = 0) →
      asg (sideG isDark .white ++ (sideG isDark .black ++ [gE])) qs
        (fun κ => matF a b m x kw kb (plus μ κ)) ≤ matSum a b m x qs.length :=
    fun qs μ hμ => two_sides isDark a b m x qs kw kb μ hμ
  have hcK : ∀ d c l, l ≠ Lt.K → Chess.Count.cnt [Tag.m d .K] (.m c l) = 0 := by
    intro d c l h; simp [Chess.Count.cnt, h]
  have blackK : ∀ (qs : List Sq) (μ : Tag → Nat), kb = 1 → (∀ c l, l ≠ .K → μ (.m c l) = 0) →
      μ (.m .black .K) = 0 →
      asg (gL .black .K :: (sideG isDark .white ++ (sideG isDark .black ++ [gE]))) qs
        (fun κ => matF a b m x kw kb (plus μ κ)) ≤ qs.length * matSum a b m x (qs.length - 1) := by
    intro qs μ hkb hμ hμk
    apply asg_once
    · intro κ hκ
      unfold matF; apply ite_eq_right; intro h
      apply hκ; have := h.2.1; simp only [plus, hμk] at this; omega
    · intro g hg p; exact noKr g hg _ p
    · intro rest hr
      have := base rest (plus μ (Chess.Count.cnt [Tag.m .black .K])) (by
        intro c l h; simp [plus, hμ c l h, hcK .black c l h])
      rw [show qs.length - 1 = rest.length by omega]
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      congr 1; funext κ; congr 1; funext t; simp only [plus]; omega
  have zero : ∀ F : (Tag → Nat) → Nat, (fun κ => F (plus (fun _ => 0) κ)) = F := by
    intro F; funext κ; congr 1; funext t; simp [plus]
  unfold allG kingW
  by_cases h1 : kw = 1
  · simp only [h1, ite_true, List.singleton_append]
    rw [Nat.mul_assoc]
    apply asg_once
    · intro κ hκ
      unfold matF; apply ite_eq_right; intro h; exact hκ h.1
    · intro g hg p
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · split at hg
        · rw [List.mem_singleton] at hg; subst hg; simp [gL]
        · cases hg
      · exact noKr g hg _ p
    · intro rest hr
      have hr' : rest.length = ps.length - 1 := by omega
      by_cases h2 : kb = 1
      · simp only [h2, ite_true, List.singleton_append]
        rw [← hr']
        have := blackK rest (Chess.Count.cnt [Tag.m .white .K]) h2 (hcK .white) (by
          simp [Chess.Count.cnt])
        simpa [h1, h2] using this
      · have h3 : kb = 0 := by omega
        have := base rest (Chess.Count.cnt [Tag.m .white .K]) (hcK .white)
        simpa [h1, h3, ← hr'] using this
  · have h0 : kw = 0 := by omega
    by_cases h2 : kb = 1
    · have := blackK ps (fun _ => 0) h2 (fun _ _ _ => rfl) rfl
      rw [zero] at this
      simpa [h0, h2] using this
    · have h3 : kb = 0 := by omega
      have := base ps (fun _ => 0) (fun _ _ _ => rfl)
      rw [zero] at this
      simpa [h0, h3, kingW] using this

/-! ## Shape statistics -/

def nW (σ : List Sy) : Nat := σ.countP (· = .w)
def nB (σ : List Sy) : Nat := σ.countP (· = .b)

/-- Matched pairs, file by file. -/
def mm : Nat → List Sy → Nat
  | 0, _ => 0
  | n + 1, σ => ((σ.take 8).foldl stepS (0, 0)).2 + mm n (σ.drop 8)

theorem countP_take_drop {α : Type u} (q : α → Bool) (l : List α) (n : Nat) :
    (l.take n).countP q + (l.drop n).countP q = l.countP q := by
  rw [← List.countP_append, List.take_append_drop]

theorem idxs_split (n : Nat) (σ : List Sy) (h : σ.length = 8 * n) :
    idxs n σ = 2048 * nW σ + 32 * nB σ + mm n σ := by
  induction n generalizing σ with
  | zero => have : σ = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    have := ih (σ.drop 8) (by rw [List.length_drop]; omega)
    simp only [idxs, this, colIdx, mm, nW, nB]
    rw [← countP_take_drop (· = Sy.w) σ 8, ← countP_take_drop (· = Sy.b) σ 8]
    omega

theorem foldl_step_le (u : List Sy) (st : Nat × Nat) :
    (u.foldl stepS st).1 + (u.foldl stepS st).2 ≤ st.1 + st.2 + u.countP (· = .w) := by
  induction u generalizing st with
  | nil => simp
  | cons y u ih =>
    simp only [List.foldl_cons, List.countP_cons]
    refine Nat.le_trans (ih _) ?_
    obtain ⟨w, m⟩ := st
    cases w <;> cases y <;> simp [stepS] <;> omega

theorem mm_le (n : Nat) (σ : List Sy) : mm n σ ≤ nW σ := by
  induction n generalizing σ with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := ih (σ.drop 8)
    have h2 := foldl_step_le (σ.take 8) (0, 0)
    unfold nW at h1 ⊢
    rw [← countP_take_drop (· = Sy.w) σ 8]
    simp only [mm]; omega

theorem mem_pi_cons {α : Type u} {A : List α} {As : List (List α)} {w : List α}
    (h : w ∈ pi (A :: As)) : ∃ a u, w = a :: u ∧ a ∈ A ∧ u ∈ pi As := by
  simp only [pi, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, u, hu, rfl⟩ := h
  exact ⟨a, u, rfl, ha, hu⟩

/-- Number of prescribed squares. -/
def Pat.nfix (P : Pat) (l : List Sq) : Nat := l.countP fun s => (P.fix s).isSome

theorem holes_length (P : Pat) (hx : ∀ s, .x ∉ P.al s) (l : List Sq) (σ : List Sy)
    (h : σ ∈ pi (l.map P.alph)) :
    (holes l σ).length + nW σ + nB σ + P.nfix l = l.length := by
  induction l generalizing σ with
  | nil => simp [pi] at h; subst h; rfl
  | cons s l ih =>
    obtain ⟨y, u, rfl, hy, hu⟩ := mem_pi_cons h
    have := ih u hu
    simp only [holes, nW, nB, Pat.nfix, List.countP_cons, List.length_cons] at this ⊢
    cases hf : P.fix s with
    | some v =>
      have : y = .x := by simpa [Pat.alph, hf] using hy
      subst this; simp; omega
    | none =>
      have : y ∈ P.al s := by simpa [Pat.alph, hf] using hy
      cases y with
      | x => exact (hx s this).elim
      | h => simp; omega
      | w => simp; omega
      | b => simp; omega

theorem facing_le_pawns {P : Pat} {b : Board} {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) :
    mm 8 (P.code b).1 = facing b := by
  have h1 := idx_eq hD h
  have h2 := idxs_split 8 (P.code b).1 (by simp [Pat.code, length_sqs])
  have h3 := pawnsW hD h
  have h4 := pawnsB hD h
  unfold nW nB at h2
  rw [h3, h4] at h2
  omega

/-! ## The count -/

/-- Base of the packed pawn polynomials. -/
def Bp : Nat := 2 ^ 80

/-- Packed pawn polynomial of one file. -/
def fileT (P : Pat) (f : Fin 8) : Nat :=
  S (pi ((fileSqs f).map P.alph)) fun u => Bp ^ colIdx u

def prodL (l : List Nat) : Nat := l.foldr (· * ·) 1

theorem S_pi_files (P : Pat) (fs : List (Fin 8)) :
    S (pi ((fs.flatMap fileSqs).map P.alph)) (fun σ => Bp ^ idxs fs.length σ) =
      prodL (fs.map (fileT P)) := by
  induction fs with
  | nil => simp [prodL, idxs]
  | cons f fs ih =>
    have hl : ((fileSqs f).map P.alph).length = 8 := by simp [fileSqs]
    simp only [List.flatMap_cons, List.map_append, S_pi_append, List.length_cons, idxs,
      List.map_cons]
    have : S (pi ((fileSqs f).map P.alph)) (fun u =>
        S (pi ((fs.flatMap fileSqs).map P.alph)) (fun v =>
          Bp ^ (colIdx ((u ++ v).take 8) + idxs fs.length ((u ++ v).drop 8)))) =
        S (pi ((fileSqs f).map P.alph)) (fun u => Bp ^ colIdx u * prodL (fs.map (fileT P))) := by
      apply S_congr; intro u hu
      have hu8 : u.length = 8 := by rw [length_of_mem_pi hu, hl]
      rw [← ih, ← S_mul_left]
      apply S_congr; intro v _
      rw [List.take_append_of_le_length (Nat.le_of_eq hu8.symm), List.drop_append_of_le_length
        (Nat.le_of_eq hu8.symm), List.take_of_length_le (Nat.le_of_eq hu8),
        List.drop_of_length_le (Nat.le_of_eq hu8), List.nil_append, Nat.pow_add]
    rw [this, S_mul_right]; rfl

theorem S_pi_one {α : Type u} (As : List (List α)) :
    S (pi As) (fun _ => 1) = prodL (As.map List.length) := by
  induction As with
  | nil => simp [prodL]
  | cons A As ih =>
    rw [S_pi_cons]; simp only [ih]
    have : ∀ (l : List α) (c : Nat), S l (fun _ => c) = l.length * c := by
      intro l c
      induction l with
      | nil => simp
      | cons a l ih => rw [S_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [this]; rfl

/-- Pawn patterns with `a` white pawns, `b` black pawns and `m` matched pairs, from the packed
product `T`. -/
def coefT (T a b m : Nat) : Nat := T / Bp ^ (2048 * a + 32 * b + m) % Bp

/-- The bound for a pattern with packed pawn product `T`, `nf` prescribed squares, `occ` of them
occupied. -/
def patN (T nf occ kw kb : Nat) : Nat :=
  S (List.range 9) fun a => S (List.range 9) fun b => S (List.range 9) fun m =>
    coefT T a b m * (kingW kw kb (64 - nf - a - b) *
      matSum a b m (occ + kw + kb) (64 - nf - a - b - kw - kb))

/-- All relevant triples (white pawns, black pawns, matched pairs). -/
def ks : List (Nat × Nat × Nat) := (List.range 9).flatMap fun a =>
  (List.range 9).flatMap fun b => (List.range 9).map fun m => (a, b, m)

theorem ks_nodup : ks.Nodup := by
  unfold ks List.Nodup
  have hr : (List.range 9).Pairwise (· ≠ ·) := List.nodup_range
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, hr.imp ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun b _ => ?_, hr.imp ?_⟩
    · rw [List.pairwise_map]
      exact hr.imp fun h he => h (Prod.mk.inj (Prod.mk.inj he).2).2
    · intro b b' h x hx y hy he
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact h (Prod.mk.inj (Prod.mk.inj he).2).1
  · intro a a' h x hx y hy he
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨_, _, _, _, rfl⟩ := hx
    obtain ⟨_, _, _, _, rfl⟩ := hy
    exact h (Prod.mk.inj he).1

/-- Side conditions on a pattern that are checked by evaluation. -/
structure Pat.Good (P : Pat) (T nf occ kw kb : Nat) : Prop extends P.Data kw kb occ where
  nox : ∀ s, .x ∉ P.al s
  size : prodL ((sqs.map P.alph).map List.length) < Bp
  nf_eq : P.nfix sqs = nf
  T_eq : prodL ((List.finRange 8).map (fileT P)) = T

theorem matSum_zero (a b m x N : Nat) (h : 8 < a ∨ 8 < b) : matSum a b m x N = 0 := by
  unfold matSum
  apply S_eq_zero; intro j _
  rw [S_eq_zero, Nat.mul_zero]
  intro i _
  have : matOk a b m x (j % 16) (j / 16) (i % 16) (i / 16) = false := by
    simp only [matOk, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [this]

theorem pat_card (P : Pat) (T nf occ kw kb : Nat) (hP : P.Good T nf occ kw kb) :
    CardLE (fun b : Board => P.OK b ∧ BoardInv b) (patN T nf occ kw kb) := by
  let F : List Sy → (Tag → Nat) → Nat := fun σ =>
    matF (nW σ) (nB σ) (mm 8 σ) (occ + kw + kb) kw kb
  have hkw : kw ≤ 1 := by have := hP.kingW; omega
  have hkb : kb ≤ 1 := by have := hP.kingB; omega
  have h1 := CardLE.of_list (P := fun b : Board => P.OK b ∧ BoardInv b) (codes P kw kb) P.code
    (fun στ => decide (F στ.1 (Chess.Count.cnt στ.2) = 1))
    (fun b b' h h' => code_inj P b b' h.1 h'.1) (by
      intro b hb
      have hfixK : ∀ (c : Color) (s : Sq), P.fix s = none → b s = some ⟨c, .king⟩ →
          0 < Chess.Count.cnt (P.code b).2 (.m c .K) := by
        intro c s hf hs
        rw [code_cnt]
        refine Nat.lt_of_lt_of_le ?_ (S_le_of_mem (mem_sqs s) _)
        rw [shp_free hf, hs]
        cases c <;> simp [sy, tagOf]
      refine ⟨code_mem P kw kb b hb.1 ?_ ?_, ?_⟩
      · intro s hf hs
        have := hfixK .white s hf hs
        have h2 := king_eq hP.toData hb.1 .white hb.2.whiteKing
        simp only at h2; omega
      · intro s hf hs
        have := hfixK .black s hf hs
        have h2 := king_eq hP.toData hb.1 .black hb.2.blackKing
        simp only at h2; omega
      · have h2 := code_ok hP.toData hb.1 hb.2
        have h3 : nW (P.code b).1 = _ := pawnsW hP.toData hb.1
        have h4 : nB (P.code b).1 = _ := pawnsB hP.toData hb.1
        simp only [F, h3, h4, facing_le_pawns hP.toData hb.1, h2, decide_true])
  refine h1.mono (fun _ h => h) ?_
  unfold codes
  simp only [S_flatMap, S_map]
  -- value attached to a pawn pattern
  let V : Nat × Nat × Nat → Nat := fun k => kingW kw kb (64 - nf - k.1 - k.2.1) *
    matSum k.1 k.2.1 k.2.2 (occ + kw + kb) (64 - nf - k.1 - k.2.1 - kw - kb)
  let key : List Sy → Nat × Nat × Nat := fun σ => (nW σ, nB σ, mm 8 σ)
  have h2 : S (pi (sqs.map P.alph)) (fun σ =>
      S (pi ((holes sqs σ).map (opts (allG kw kb)))) (fun τ =>
        if decide (F σ (Chess.Count.cnt τ) = 1) = true then 1 else 0)) ≤
      S (pi (sqs.map P.alph)) (fun σ => 1 * V (key σ)) := by
    apply S_mono; intro σ hσ
    have hl := holes_length P hP.nox sqs σ hσ
    rw [hP.nf_eq, length_sqs] at hl
    have hl2 : (holes sqs σ).length = 64 - nf - nW σ - nB σ := by omega
    have := asg_allG (nW σ) (nB σ) (mm 8 σ) (occ + kw + kb) kw kb hkw hkb (holes sqs σ)
    rw [hl2] at this
    rw [Nat.one_mul]
    refine Nat.le_trans (S_mono ?_) this
    intro τ _
    by_cases h : F σ (Chess.Count.cnt τ) = 1
    · simp only [h, decide_true, ite_true]; exact Nat.le_of_eq h.symm
    · simp [h]
  refine Nat.le_trans h2 ?_
  rw [S_group (pi (sqs.map P.alph)) ks ks_nodup key (fun _ => 1) V]
  · have e : patN T nf occ kw kb = S ks (fun k => coefT T k.1 k.2.1 k.2.2 * V k) := by
      simp only [ks, patN, S_flatMap, S_map, V]
    rw [e]
    apply S_mono; intro k _
    apply Nat.mul_le_mul_right
    have hT : S (pi (sqs.map P.alph)) (fun σ => 1 * Bp ^ idxs 8 σ) = T := by
      rw [← hP.T_eq]
      simp only [Nat.one_mul]
      exact S_pi_files P (List.finRange 8)
    unfold coefT
    rw [← hT, S_digit _ (fun _ => 1) (idxs 8) Bp _ (by rw [S_pi_one]; exact hP.size)]
    apply S_mono; intro σ hσ
    by_cases h : key σ = k
    · subst h
      have hlen : σ.length = 8 * 8 := by
        rw [length_of_mem_pi hσ, List.length_map, length_sqs]
      rw [idxs_split 8 σ hlen]; simp [key]
    · simp [h]
  · intro σ _
    by_cases h : nW σ ≤ 8 ∧ nB σ ≤ 8
    · left
      have := mm_le 8 σ
      simp only [ks, key, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
      exact ⟨_, by omega, _, by omega, _, by omega, rfl, rfl, rfl⟩
    · right
      simp only [V, key]
      rw [matSum_zero _ _ _ _ _ (by omega)]; simp

end Chess.Count
