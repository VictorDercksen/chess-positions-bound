import ChessBound.R5SpecialMat
/-!
# Counting boards that agree with a pattern, with prescribed rooks in the excess
-/

namespace Chess.Count

theorem asg_allGR (u : Color → Nat) (a b m x kw kb : Nat) (hw : kw ≤ 1) (hb : kb ≤ 1) (ps : List Sq) :
    asg (allG kw kb) ps (matFR u a b m x kw kb) ≤
      kingW kw kb ps.length * matSumR u a b m x (ps.length - kw - kb) := by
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
        (fun κ => matFR u a b m x kw kb (plus μ κ)) ≤ matSumR u a b m x qs.length :=
    fun qs μ hμ => two_sidesR isDark u a b m x qs kw kb μ hμ
  have hcK : ∀ d c l, l ≠ Lt.K → Chess.Count.cnt [Tag.m d .K] (.m c l) = 0 := by
    intro d c l h; simp [Chess.Count.cnt, h]
  have blackK : ∀ (qs : List Sq) (μ : Tag → Nat), kb = 1 → (∀ c l, l ≠ .K → μ (.m c l) = 0) →
      μ (.m .black .K) = 0 →
      asg (gL .black .K :: (sideG isDark .white ++ (sideG isDark .black ++ [gE]))) qs
        (fun κ => matFR u a b m x kw kb (plus μ κ)) ≤ qs.length * matSumR u a b m x (qs.length - 1) := by
    intro qs μ hkb hμ hμk
    apply asg_once
    · intro κ hκ
      unfold matFR; apply ite_eq_right; intro h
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
      unfold matFR; apply ite_eq_right; intro h; exact hκ h.1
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

/-- `u` counts prescribed rooks of the pattern. -/
def Pat.Rooks (P : Pat) (u : Color → Nat) : Prop :=
  ∀ c, u c ≤ S sqs fun s => if P.fix s = some (some ⟨c, .rook⟩) then 1 else 0

section
variable {P : Pat} {b : Board}

theorem rook_le (u : Color → Nat) (hu : P.Rooks u) (h : P.OK b) (c : Color) :
    u c + Chess.Count.cnt (P.code b).2 (.m c .R) ≤ num b c .rook := by
  have key : Chess.Count.cnt (P.code b).2 (.m c .R) +
      S sqs (fun s => if P.fix s = some (some ⟨c, .rook⟩) then 1 else 0) = num b c .rook := by
    rw [code_cnt, num_eq, ← S_add]; apply S_congr; intro s _
    cases hf : P.fix s with
    | none =>
      rw [shp_free hf]
      rcases b s with _ | ⟨d, k⟩
      · simp [tagOf]
      · by_cases hd : isDark s = true <;> cases c <;> cases d <;> cases k <;>
          simp [sy, tagOf, hd]
    | some v =>
      rw [shp_fix hf, (h s).1 v hf]; simp
  have := hu c
  omega

theorem excR_le (u : Color → Nat) (hu : P.Rooks u) (h : P.OK b) (c : Color) :
    excR u (Chess.Count.cnt (P.code b).2) c ≤ excess b c := by
  have hq := letter_le (P := P) (b := b) c .queen .Q fun s v h => (tag_kind s v c _ h).1
  have hr := rook_le u hu h c
  have hn := letter_le (P := P) (b := b) c .knight .N fun s v h => (tag_kind s v c _ h).1
  have h1 := bishop_le (P := P) (b := b) c true
  have h2 := bishop_le (P := P) (b := b) c false
  simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2
  unfold excR exc excess
  simp only [plus, rk]
  omega

theorem code_okR (u : Color → Nat) (hu : P.Rooks u) {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) (hI : BoardInv b) :
    matFR u (num b .white .pawn) (num b .black .pawn) (facing b) (occ + kw + kb) kw kb
      (Chess.Count.cnt (P.code b).2) = 1 := by
  have h1 := king_eq hD h .white hI.whiteKing
  have h2 := king_eq hD h .black hI.blackKing
  have h3 := men_ge hD h
  have h4 := excR_le u hu h .white
  have h5 := excR_le u hu h .black
  have := hI.whitePawns
  have := hI.blackPawns
  have := hI.budget
  simp only at h1 h2
  unfold matFR
  rw [ite_eq_left]
  refine ⟨h1, h2, ?_⟩
  simp only [matOk, Bool.and_eq_true, decide_eq_true_eq]
  rw [h1, h2] at h3
  omega

end

/-- The bound for a pattern with packed pawn product `T`, `nf` prescribed squares, `occ` of them
occupied. -/
def patNR (u : Color → Nat) (T nf occ kw kb : Nat) : Nat :=
  S (List.range 9) fun a => S (List.range 9) fun b => S (List.range 9) fun m =>
    coefT T a b m * (kingW kw kb (64 - nf - a - b) *
      matSumR u a b m (occ + kw + kb) (64 - nf - a - b - kw - kb))

theorem matSumR_zero (u : Color → Nat) (a b m x N : Nat) (h : 8 < a ∨ 8 < b) : matSumR u a b m x N = 0 := by
  unfold matSumR
  apply S_eq_zero; intro j _
  rw [S_eq_zero, Nat.mul_zero]
  intro i _
  have : matOk a b m x (j % 16) (j / 16) (i % 16) (i / 16) = false := by
    simp only [matOk, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [this]

theorem pat_cardR (u : Color → Nat) (P : Pat) (T nf occ kw kb : Nat) (hP : P.Good T nf occ kw kb) (hu : P.Rooks u) :
    CardLE (fun b : Board => P.OK b ∧ BoardInv b) (patNR u T nf occ kw kb) := by
  let F : List Sy → (Tag → Nat) → Nat := fun σ =>
    matFR u (nW σ) (nB σ) (mm 8 σ) (occ + kw + kb) kw kb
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
      · have h2 := code_okR u hu hP.toData hb.1 hb.2
        have h3 : nW (P.code b).1 = _ := pawnsW hP.toData hb.1
        have h4 : nB (P.code b).1 = _ := pawnsB hP.toData hb.1
        simp only [F, h3, h4, facing_le_pawns hP.toData hb.1, h2, decide_true])
  refine h1.mono (fun _ h => h) ?_
  unfold codes
  simp only [S_flatMap, S_map]
  -- value attached to a pawn pattern
  let V : Nat × Nat × Nat → Nat := fun k => kingW kw kb (64 - nf - k.1 - k.2.1) *
    matSumR u k.1 k.2.1 k.2.2 (occ + kw + kb) (64 - nf - k.1 - k.2.1 - kw - kb)
  let key : List Sy → Nat × Nat × Nat := fun σ => (nW σ, nB σ, mm 8 σ)
  have h2 : S (pi (sqs.map P.alph)) (fun σ =>
      S (pi ((holes sqs σ).map (opts (allG kw kb)))) (fun τ =>
        if decide (F σ (Chess.Count.cnt τ) = 1) = true then 1 else 0)) ≤
      S (pi (sqs.map P.alph)) (fun σ => 1 * V (key σ)) := by
    apply S_mono; intro σ hσ
    have hl := holes_length P hP.nox sqs σ hσ
    rw [hP.nf_eq, length_sqs] at hl
    have hl2 : (holes sqs σ).length = 64 - nf - nW σ - nB σ := by omega
    have := asg_allGR u (nW σ) (nB σ) (mm 8 σ) (occ + kw + kb) kw kb hkw hkb (holes sqs σ)
    rw [hl2] at this
    rw [Nat.one_mul]
    refine Nat.le_trans (S_mono ?_) this
    intro τ _
    by_cases h : F σ (Chess.Count.cnt τ) = 1
    · simp only [h, decide_true, ite_true]; exact Nat.le_of_eq h.symm
    · simp [h]
  refine Nat.le_trans h2 ?_
  rw [S_group (pi (sqs.map P.alph)) ks ks_nodup key (fun _ => 1) V]
  · have e : patNR u T nf occ kw kb = S ks (fun k => coefT T k.1 k.2.1 k.2.2 * V k) := by
      simp only [ks, patNR, S_flatMap, S_map, V]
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
      rw [matSumR_zero _ _ _ _ _ _ (by omega)]; simp

theorem case_cardR (u : Color → Nat) (k : Case) (T nf occ kw kb : Nat) (hP : k.pat.Good T nf occ kw kb)
    (hu : k.pat.Rooks u) :
    CardLE k.Has (patNR u T nf occ kw kb) := by
  obtain ⟨f, h1, h2⟩ := pat_cardR u k.pat T nf occ kw kb hP hu
  refine ⟨fun p => f p.board, fun p hp => h1 _ hp.2.2.2, fun p q hp hq hpq => ?_⟩
  have := h2 _ _ hp.2.2.2 hq.2.2.2 hpq
  obtain ⟨b, t, r, e⟩ := p
  obtain ⟨b', t', r', e'⟩ := q
  obtain ⟨p1, p2, p3, _⟩ := hp
  obtain ⟨q1, q2, q3, _⟩ := hq
  simp only at p1 p2 p3 q1 q2 q3 this
  subst p1 p2 p3 q1 q2 q3 this
  rfl

end Chess.Count
