import ChessBound.CountRung1
/-!
# Material sums that count the castling rook

In the first bound the men on prescribed squares enter the budget, but a prescribed rook is not
seen by the promotion excess. Here `u` prescribed rooks per side are added to the rooks placed as
letters. The development follows `CountSide`, `CountMat`, `CountEval` and `CountFast`.
-/

namespace Chess.Count

/-- `u` rooks of color `c`. -/
def rk (u : Color → Nat) : Tag → Nat
  | .m c .R => u c
  | _ => 0

/-- Excess of the content `κ` together with the prescribed rooks. -/
def excR (u : Color → Nat) (κ : Tag → Nat) (c : Color) : Nat := exc (plus (rk u) κ) c

/-! ## One side -/

section
variable {P : Type u} (dk : P → Bool) (c : Color)

/-- Nested binomial sums over the numbers of queens, rooks and knights. -/
def qrnR (u : Nat) (Θ : Nat → Nat → Nat → Nat) (N b s : Nat) : Nat :=
  bin N fun q => bin (N - q) fun r => bin (N - q - r) fun n =>
    Θ (N - q - r - n) (b + q + r + n) (exk b s q (r + u) n)

theorem side_freeR (u : Color → Nat) (Rest : List (P → Option Tag)) (ps : List P) (F : (Tag → Nat) → Nat)
    (Θ : Nat → Nat → Nat → Nat) (hΘ : ∀ a k e, Θ a k (e + 1) ≤ Θ a k e)
    (H : ∀ rest κ, Only c κ → asg Rest rest (fun μ => F (plus κ μ)) ≤
      Θ rest.length (tot κ c) (excR u κ c)) :
    asg (gB dk c :: gL c .Q :: gL c .R :: gL c .N :: Rest) ps F ≤
      S (List.range (ps.length + 1)) (fun b =>
        (ch ps.length b - mono ps.length b) * qrnR (u c) Θ (ps.length - b) b 0 +
        mono ps.length b * qrnR (u c) Θ (ps.length - b) b 1) := by
  rw [asg_peel]
  have hN : ps.countP (fun p => (gB dk c p).isSome) = ps.length :=
    countP_total _ (fun p => rfl) ps
  refine Nat.le_trans ?_ (Nat.le_trans (S_subs_bishops (gB dk c) dk ps
    (fun b => qrnR (u c) Θ (ps.length - b) b 0) (fun b => qrnR (u c) Θ (ps.length - b) b 1) ?_) ?_)
  · apply S_mono
    intro cr hcr
    have hl1 := subs_length hcr
    have hr : cr.2.length = ps.length - cr.1.length := by omega
    have key : asg (gL c .Q :: gL c .R :: gL c .N :: Rest) cr.2
        (fun κ => F (plus (cnt (cr.1.filterMap (gB dk c))) κ)) ≤
        qrnR (u c) Θ (ps.length - cr.1.length) cr.1.length (if mixed dk cr.1 then 0 else 1) := by
      rw [asg_peel, ← hr, qrnR, ← countP_total (gL c .Q) (fun p => rfl) cr.2, ← S_subs_length]
      apply S_mono
      intro cq hcq
      have hl2 := subs_length hcq
      rw [asg_peel, countP_total (gL c .Q) (fun p => rfl) cr.2]
      rw [show cr.2.length - cq.1.length = cq.2.length by omega,
        ← countP_total (gL c .R) (fun p => rfl) cq.2, ← S_subs_length]
      apply S_mono
      intro cs hcs
      have hl3 := subs_length hcs
      rw [asg_peel, countP_total (gL c .R) (fun p => rfl) cq.2]
      rw [show cq.2.length - cs.1.length = cs.2.length by omega,
        ← countP_total (gL c .N) (fun p => rfl) cs.2, ← S_subs_length]
      apply S_mono
      intro cn hcn
      have hl4 := subs_length hcn
      rw [countP_total (gL c .N) (fun p => rfl) cs.2]
      have hm := mixed_excess dk cr.1
      have hc := countP_not dk cr.1
      have := H cn.2 (plus (cnt (cr.1.filterMap (gB dk c))) (plus (cnt (cq.1.filterMap (gL c .Q)))
        (plus (cnt (cs.1.filterMap (gL c .R))) (cnt (cn.1.filterMap (gL c .N)))))) (by
          refine ⟨?_, ?_, ?_⟩
          · simp [plus, cnt_gB, cnt_gL]
          · simp [plus, cnt_gB, cnt_gL]
          · intro l; cases c <;> simp [plus, cnt_gB, cnt_gL, Color.opp])
      have e1 : ∀ a b c d e : Tag → Nat, plus a (plus b (plus c (plus d e))) =
          plus (plus a (plus b (plus c d))) e := by
        intros; funext x; simp only [plus]; omega
      simp only [e1]
      refine Nat.le_trans this (Nat.le_of_eq ?_)
      congr 1
      · omega
      · simp [plus, cnt_gB, cnt_gL, tot]; omega
      · simp [plus, cnt_gB, cnt_gL, exc, excR, rk, exk]; omega
    split
    · rename_i h; simpa [h] using key
    · rename_i h; simpa [h] using key
  · intro b
    unfold qrnR
    apply bin_mono; intro q _; apply bin_mono; intro r _; apply bin_mono; intro n _
    exact hΘ _ _ _
  · rw [hN]; exact Nat.le_refl _

end

/-! ## Evaluation of one side -/

def Kap.eR (u : Nat) (x : Kap) : Nat := exk x.b x.s x.q (x.r + u) x.n
def Kap.okR (u : Nat) (x : Kap) : Bool := x.eR u ≤ 8 && (x.s == 0 || 2 ≤ x.b)
/-- Key combining the number of men and the excess. -/
def Kap.keyR (u : Nat) (x : Kap) : Nat := 16 * x.eR u + x.k

theorem Kap.okR_iff (u : Nat) (x : Kap) : x.okR u = true ↔ x.eR u ≤ 8 ∧ (x.s = 0 ∨ 2 ≤ x.b) := by
  unfold Kap.okR
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]

theorem Kap.k_ltR (u : Nat) (x : Kap) (h : x.okR u = true) : x.k < 16 := by
  have := ((x.okR_iff u).1 h).1
  unfold Kap.eR exk at this
  unfold Kap.k; omega

/-- All material distributions of one side with at most eight promotions. -/
def kapLR (u : Nat) : List Kap := kapAll.filter (Kap.okR u)

/-- Ways for one side to have the numbers of men and promotions given by a key. -/
def AR (u N j : Nat) : Nat := S (kapLR u) (fun x => if x.keyR u = j then x.w N else 0)

theorem qrn_leR (u : Nat) (Θ : Nat → Nat → Nat → Nat) (h0 : ∀ a k e, 8 < e → Θ a k e = 0) (N b s : Nat) :
    qrnR u Θ N b s ≤ S (List.range 10) fun q => S (List.range 11) fun r => S (List.range 11) fun n =>
      ch N q * (ch (N - q) r * (ch (N - q - r) n *
        Θ (N - q - r - n) (b + q + r + n) (exk b s q (r + u) n))) := by
  unfold qrnR
  refine Nat.le_trans (bin_le_range _ 10 _ ?_) ?_
  · intro q hq
    have : ∀ a r n, Θ a (b + q + r + n) (exk b s q (r + u) n) = 0 :=
      fun a r n => h0 _ _ _ (exk_large _ _ _ _ _ (by omega))
    simp only [this, bin_eq, Nat.mul_zero, S_zero]
  · apply S_mono; intro q _
    simp only [S_mul_left]
    apply Nat.mul_le_mul_left
    refine Nat.le_trans (bin_le_range _ 11 _ ?_) ?_
    · intro r hr
      have : ∀ a n, Θ a (b + q + r + n) (exk b s q (r + u) n) = 0 :=
        fun a n => h0 _ _ _ (exk_large _ _ _ _ _ (by omega))
      simp only [this, bin_eq, Nat.mul_zero, S_zero]
    · apply S_mono; intro r _
      apply Nat.mul_le_mul_left
      apply bin_le_range
      intro n hn
      exact h0 _ _ _ (exk_large _ _ _ _ _ (by omega))

theorem side_evalR (u : Nat) (Θ : Nat → Nat → Nat → Nat) (h0 : ∀ a k e, 8 < e → Θ a k e = 0) (N : Nat) :
    S (List.range (N + 1)) (fun b =>
        (ch N b - mono N b) * qrnR u Θ (N - b) b 0 + mono N b * qrnR u Θ (N - b) b 1) ≤
      S (List.range 144) (fun j => AR u N j * Θ (N - j % 16) (j % 16) (j / 16)) := by
  have h1 : S (List.range (N + 1)) (fun b =>
        (ch N b - mono N b) * qrnR u Θ (N - b) b 0 + mono N b * qrnR u Θ (N - b) b 1) ≤
      S (List.range 11) (fun b => S [0, 1] fun s => bw N b s * qrnR u Θ (N - b) b s) := by
    refine Nat.le_trans (S_range_le 11 ?_) (Nat.le_of_eq ?_)
    · intro b hb
      have : ∀ s a q r n, Θ a (b + q + r + n) (exk b s q (r + u) n) = 0 :=
        fun s a q r n => h0 _ _ _ (exk_large _ _ _ _ _ (by omega))
      simp only [qrnR, this, bin_eq, Nat.mul_zero, S_zero, Nat.add_zero]
    · apply S_congr; intro b _; simp [bw]
  refine Nat.le_trans h1 ?_
  have h2 : S (List.range 11) (fun b => S [0, 1] fun s => bw N b s * qrnR u Θ (N - b) b s) ≤
      S kapAll (fun x => x.w N * (if x.s = 0 ∨ 2 ≤ x.b then Θ (N - x.k) x.k (x.eR u) else 0)) := by
    unfold kapAll
    simp only [S_flatMap, S_map]
    apply S_mono; intro b _
    apply S_mono; intro s hs
    by_cases hsb : s = 0 ∨ 2 ≤ b
    · refine Nat.le_trans (Nat.mul_le_mul_left _ (qrn_leR u Θ h0 _ _ _)) (Nat.le_of_eq ?_)
      simp only [← S_mul_left]
      apply S_congr; intro q _
      apply S_congr; intro r _
      apply S_congr; intro n _
      simp only [Kap.w, Kap.k, Kap.eR, hsb, ite_true]
      rw [show N - b - q - r - n = N - (b + q + r + n) by omega]
      ac_rfl
    · have : bw N b s = 0 := by unfold bw mono; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [this, Nat.zero_mul]; exact Nat.zero_le _
  refine Nat.le_trans h2 ?_
  rw [S_filter_le kapAll (Kap.okR u)]
  · change S (kapLR u) _ ≤ _
    have hk : ∀ x ∈ kapLR u, x.okR u = true := by
      intro x hx; exact (List.mem_filter.1 hx).2
    have hkey : ∀ x ∈ kapLR u, x.k < 16 := by
      intro x hx; exact x.k_ltR u (hk x hx)
    have h3 : S (kapLR u) (fun x => x.w N * (if x.s = 0 ∨ 2 ≤ x.b then Θ (N - x.k) x.k (x.eR u) else 0)) ≤
        S (kapLR u) (fun x => x.w N *
          (fun j => Θ (N - j % 16) (j % 16) (j / 16)) (x.keyR u)) := by
      apply S_mono; intro x hx
      have := hkey x hx
      have e1 : x.keyR u % 16 = x.k := by unfold Kap.keyR; omega
      have e2 : x.keyR u / 16 = x.eR u := by unfold Kap.keyR; omega
      simp only [e1, e2]
      apply Nat.mul_le_mul_left; split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    refine Nat.le_trans h3 ?_
    rw [S_group (kapLR u) (List.range 144) List.nodup_range (Kap.keyR u) (Kap.w N)
      (fun j => Θ (N - j % 16) (j % 16) (j / 16))]
    · exact Nat.le_refl _
    · intro x hx
      left
      have h4 := hk x hx
      have h5 := hkey x hx
      simp only [Kap.okR, Bool.and_eq_true, decide_eq_true_eq] at h4
      rw [List.mem_range]; unfold Kap.keyR; omega
  · intro x hx
    simp only [Kap.okR, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx
    rcases hx with hx | hx
    · rw [h0 _ _ _ (by omega)]; simp
    · have : ¬ (x.s = 0 ∨ 2 ≤ x.b) := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hx
        omega
      rw [ite_eq_right this, Nat.mul_zero]

/-! ## Both sides -/

/-- Number of ways to place both sides' men on `N` positions, given the pawn numbers. -/
def matSumR (u : Color → Nat) (a b m x N : Nat) : Nat :=
  S (List.range 144) fun j => AR (u .white) N j *
    S (List.range 144) fun i => AR (u .black) (N - j % 16) i *
      if matOk a b m x (j % 16) (j / 16) (i % 16) (i / 16) then 1 else 0

section
variable {P : Type u} (dk : P → Bool)

/-- Content condition; `kw`, `kb` are the numbers of kings placed as letters. -/
def matFR (u : Color → Nat) (a b m x kw kb : Nat) (κ : Tag → Nat) : Nat :=
  if κ (.m .white .K) = kw ∧ κ (.m .black .K) = kb ∧
    matOk a b m x (tot κ .white) (excR u κ .white) (tot κ .black) (excR u κ .black) then 1 else 0

theorem two_sidesR (u : Color → Nat) (a b m x : Nat) (ps : List P) (kw kb : Nat) (μ : Tag → Nat)
    (hμ : ∀ c l, l ≠ .K → μ (.m c l) = 0) :
    asg (sideG dk .white ++ (sideG dk .black ++ [gE])) ps
      (fun κ => matFR u a b m x kw kb (plus μ κ)) ≤ matSumR u a b m x ps.length := by
  have hw : ∀ κ : Tag → Nat, Only .white κ → ∀ ν : Tag → Nat, Only .black ν → ∀ ε : Tag → Nat,
      (∀ c l, ε (.m c l) = 0) →
      tot (plus μ (plus κ (plus ν ε))) .white = tot κ .white ∧
      excR u (plus μ (plus κ (plus ν ε))) .white = excR u κ .white ∧
      tot (plus μ (plus κ (plus ν ε))) .black = tot ν .black ∧
      excR u (plus μ (plus κ (plus ν ε))) .black = excR u ν .black := by
    intro κ hκ ν hν ε hε
    obtain ⟨_, _, h3⟩ := hκ
    obtain ⟨_, _, h4⟩ := hν
    simp only [Color.opp] at h3 h4
    simp [tot, exc, excR, rk, plus, h3, h4, hε, hμ]
  let Θ₂ : Nat → Nat → Nat → Nat → Nat → Nat := fun k e _ l f =>
    if matOk a b m x k e l f then 1 else 0
  let Θ₁ : Nat → Nat → Nat → Nat := fun N k e =>
    S (List.range 144) fun i => AR (u .black) N i * Θ₂ k e (N - i % 16) (i % 16) (i / 16)
  refine Nat.le_trans (side_freeR dk .white u (sideG dk .black ++ [gE]) ps _ Θ₁ ?_ ?_)
    (side_evalR (u .white) Θ₁ ?_ ps.length)
  · intro N k e
    apply S_mono; intro i _
    apply Nat.mul_le_mul_left
    exact ite_le_ite (matOk_mono (Nat.le_succ _) (Nat.le_refl _))
  · intro rest κ hκ
    refine Nat.le_trans (side_freeR dk .black u [gE] rest _ (Θ₂ (tot κ .white) (excR u κ .white)) ?_ ?_)
      (side_evalR (u .black) (Θ₂ (tot κ .white) (excR u κ .white)) ?_ rest.length)
    · intro N k e
      exact ite_le_ite (matOk_mono (Nat.le_refl _) (Nat.le_succ _))
    · intro rest' ν hν
      have hE : ∀ qs : List P, asg [gE] qs (fun μ' => matFR u a b m x kw kb
          (plus μ (plus κ (plus ν μ')))) =
          matFR u a b m x kw kb (plus μ (plus κ (plus ν (cnt (qs.map fun _ => Tag.e))))) := by
        intro qs
        have : ∀ F : (Tag → Nat) → Nat, asg [gE] qs F = F (cnt (qs.map fun _ => Tag.e)) := by
          induction qs with
          | nil => intro F; simp
          | cons q qs ih => intro F; simp [asg_cons, gE, orZero, ih, cnt_cons]
        exact this _
      rw [hE]
      obtain ⟨h1, h2, h3, h4⟩ := hw κ hκ ν hν (cnt (rest'.map fun _ => Tag.e)) (by
        intro c l
        induction rest' with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, cnt, ih]; simp)
      unfold matFR
      rw [h1, h2, h3, h4]
      exact ite_le_ite fun h => h.2.2
    · intro N k e he
      simp only [Θ₂]
      apply ite_eq_right; simp only [matOk, Bool.and_eq_true, decide_eq_true_eq]; omega
  · intro N k e he
    apply S_eq_zero; intro i _
    have : matOk a b m x k e (i % 16) (i / 16) = false := by
      simp only [matOk, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [Θ₂, this]

end

end Chess.Count
