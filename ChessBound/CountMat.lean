import ChessBound.CountSide
/-!
# Material sums for both sides without position restrictions
-/

namespace Chess.Count

theorem S_filter_le {α : Type u} (l : List α) (q : α → Bool) (f : α → Nat)
    (h : ∀ a, q a = false → f a = 0) : S l f = S (l.filter q) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q a = true
    · simp [hq, ih]
    · simp only [Bool.not_eq_true] at hq
      simp [hq, ih, h a hq]

theorem bin_le_range (n M : Nat) (φ : Nat → Nat) (h : ∀ i, M ≤ i → φ i = 0) :
    bin n φ ≤ S (List.range M) (fun i => ch n i * φ i) := by
  rw [bin_eq]; apply S_range_le; intro i hi; rw [h i hi, Nat.mul_zero]

/-- Numbers of one side's bishops, single-colour flag, queens, rooks, knights. -/
structure Kap where
  (b s q r n : Nat)

def Kap.k (x : Kap) : Nat := x.b + x.q + x.r + x.n
def Kap.e (x : Kap) : Nat := exk x.b x.s x.q x.r x.n
def Kap.ok (x : Kap) : Bool := x.e ≤ 8 && (x.s == 0 || 2 ≤ x.b)
/-- Key combining the number of men and the excess. -/
def Kap.key (x : Kap) : Nat := 16 * x.e + x.k

theorem Kap.ok_iff (x : Kap) : x.ok = true ↔ x.e ≤ 8 ∧ (x.s = 0 ∨ 2 ≤ x.b) := by
  unfold Kap.ok
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq]

theorem Kap.k_lt (x : Kap) (h : x.ok = true) : x.k < 16 := by
  have := (x.ok_iff.1 h).1
  unfold Kap.e exk at this
  unfold Kap.k; omega

def kapAll : List Kap :=
  (List.range 11).flatMap fun b => [0, 1].flatMap fun s => (List.range 10).flatMap fun q =>
    (List.range 11).flatMap fun r => (List.range 11).map fun n => ⟨b, s, q, r, n⟩

/-- All material distributions of one side with at most eight promotions. -/
def kapL : List Kap := kapAll.filter Kap.ok

/-- Ways to place bishops with colour flag `s` on `N` positions. -/
def bw (N b s : Nat) : Nat := if s = 0 then ch N b - mono N b else mono N b

/-- Ways to place the men `x` on `N` positions. -/
def Kap.w (N : Nat) (x : Kap) : Nat :=
  bw N x.b x.s * (ch (N - x.b) x.q * (ch (N - x.b - x.q) x.r * ch (N - x.b - x.q - x.r) x.n))

/-- Ways for one side to have the numbers of men and promotions given by a key. -/
def A (N j : Nat) : Nat := S kapL (fun x => if x.key = j then x.w N else 0)

theorem exk_large (b s q r n : Nat) (h : 11 ≤ b ∨ 10 ≤ q ∨ 11 ≤ r ∨ 11 ≤ n) :
    8 < exk b s q r n := by unfold exk; omega

theorem qrn_le (Θ : Nat → Nat → Nat → Nat) (h0 : ∀ a k e, 8 < e → Θ a k e = 0) (N b s : Nat) :
    qrn Θ N b s ≤ S (List.range 10) fun q => S (List.range 11) fun r => S (List.range 11) fun n =>
      ch N q * (ch (N - q) r * (ch (N - q - r) n *
        Θ (N - q - r - n) (b + q + r + n) (exk b s q r n))) := by
  unfold qrn
  refine Nat.le_trans (bin_le_range _ 10 _ ?_) ?_
  · intro q hq
    have : ∀ a r n, Θ a (b + q + r + n) (exk b s q r n) = 0 :=
      fun a r n => h0 _ _ _ (exk_large _ _ _ _ _ (by omega))
    simp only [this, bin_eq, Nat.mul_zero, S_zero]
  · apply S_mono; intro q _
    simp only [S_mul_left]
    apply Nat.mul_le_mul_left
    refine Nat.le_trans (bin_le_range _ 11 _ ?_) ?_
    · intro r hr
      have : ∀ a n, Θ a (b + q + r + n) (exk b s q r n) = 0 :=
        fun a n => h0 _ _ _ (exk_large _ _ _ _ _ (by omega))
      simp only [this, bin_eq, Nat.mul_zero, S_zero]
    · apply S_mono; intro r _
      apply Nat.mul_le_mul_left
      apply bin_le_range
      intro n hn
      exact h0 _ _ _ (exk_large _ _ _ _ _ (by omega))

theorem side_eval (Θ : Nat → Nat → Nat → Nat) (h0 : ∀ a k e, 8 < e → Θ a k e = 0) (N : Nat) :
    S (List.range (N + 1)) (fun b =>
        (ch N b - mono N b) * qrn Θ (N - b) b 0 + mono N b * qrn Θ (N - b) b 1) ≤
      S (List.range 144) (fun j => A N j * Θ (N - j % 16) (j % 16) (j / 16)) := by
  have h1 : S (List.range (N + 1)) (fun b =>
        (ch N b - mono N b) * qrn Θ (N - b) b 0 + mono N b * qrn Θ (N - b) b 1) ≤
      S (List.range 11) (fun b => S [0, 1] fun s => bw N b s * qrn Θ (N - b) b s) := by
    refine Nat.le_trans (S_range_le 11 ?_) (Nat.le_of_eq ?_)
    · intro b hb
      have : ∀ s a q r n, Θ a (b + q + r + n) (exk b s q r n) = 0 :=
        fun s a q r n => h0 _ _ _ (exk_large _ _ _ _ _ (by omega))
      simp only [qrn, this, bin_eq, Nat.mul_zero, S_zero, Nat.add_zero]
    · apply S_congr; intro b _; simp [bw]
  refine Nat.le_trans h1 ?_
  have h2 : S (List.range 11) (fun b => S [0, 1] fun s => bw N b s * qrn Θ (N - b) b s) ≤
      S kapAll (fun x => x.w N * (if x.s = 0 ∨ 2 ≤ x.b then Θ (N - x.k) x.k x.e else 0)) := by
    unfold kapAll
    simp only [S_flatMap, S_map]
    apply S_mono; intro b _
    apply S_mono; intro s hs
    by_cases hsb : s = 0 ∨ 2 ≤ b
    · refine Nat.le_trans (Nat.mul_le_mul_left _ (qrn_le Θ h0 _ _ _)) (Nat.le_of_eq ?_)
      simp only [← S_mul_left]
      apply S_congr; intro q _
      apply S_congr; intro r _
      apply S_congr; intro n _
      simp only [Kap.w, Kap.k, Kap.e, hsb, ite_true]
      rw [show N - b - q - r - n = N - (b + q + r + n) by omega]
      ac_rfl
    · have : bw N b s = 0 := by unfold bw mono; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [this, Nat.zero_mul]; exact Nat.zero_le _
  refine Nat.le_trans h2 ?_
  rw [S_filter_le kapAll Kap.ok]
  · change S kapL _ ≤ _
    have hk : ∀ x ∈ kapL, x.ok = true := by
      intro x hx; exact (List.mem_filter.1 hx).2
    have hkey : ∀ x ∈ kapL, x.k < 16 := by
      intro x hx; exact x.k_lt (hk x hx)
    have h3 : S kapL (fun x => x.w N * (if x.s = 0 ∨ 2 ≤ x.b then Θ (N - x.k) x.k x.e else 0)) ≤
        S kapL (fun x => x.w N *
          (fun j => Θ (N - j % 16) (j % 16) (j / 16)) x.key) := by
      apply S_mono; intro x hx
      have := hkey x hx
      have e1 : x.key % 16 = x.k := by unfold Kap.key; omega
      have e2 : x.key / 16 = x.e := by unfold Kap.key; omega
      simp only [e1, e2]
      apply Nat.mul_le_mul_left; split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    refine Nat.le_trans h3 ?_
    rw [S_group kapL (List.range 144) List.nodup_range Kap.key (Kap.w N)
      (fun j => Θ (N - j % 16) (j % 16) (j / 16))]
    · exact Nat.le_refl _
    · intro x hx
      left
      have h4 := hk x hx
      have h5 := hkey x hx
      simp only [Kap.ok, Bool.and_eq_true, decide_eq_true_eq] at h4
      rw [List.mem_range]; unfold Kap.key; omega
  · intro x hx
    simp only [Kap.ok, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx
    rcases hx with hx | hx
    · rw [h0 _ _ _ (by omega)]; simp
    · have : ¬ (x.s = 0 ∨ 2 ≤ x.b) := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hx
        omega
      rw [ite_eq_right this, Nat.mul_zero]

/-! ## Both sides -/

/-- Material conditions: `a`, `b` pawns, `x` other men not counted by `k`, `l`. -/
def matOk (a b m x k e l f : Nat) : Bool :=
  a + e ≤ 8 && b + f ≤ 8 && x + k + l + 2 * (a + b) + e + f ≤ 40 + m

/-- Number of ways to place both sides' men on `N` positions, given the pawn numbers. -/
def matSum (a b m x N : Nat) : Nat :=
  S (List.range 144) fun j => A N j *
    S (List.range 144) fun i => A (N - j % 16) i *
      if matOk a b m x (j % 16) (j / 16) (i % 16) (i / 16) then 1 else 0

section
variable {P : Type u} (dk : P → Bool)

def gE : P → Option Tag := fun _ => some .e

def sideG (c : Color) : List (P → Option Tag) := [gB dk c, gL c .Q, gL c .R, gL c .N]

/-- Content condition; `kw`, `kb` are the numbers of kings placed as letters. -/
def matF (a b m x kw kb : Nat) (κ : Tag → Nat) : Nat :=
  if κ (.m .white .K) = kw ∧ κ (.m .black .K) = kb ∧
    matOk a b m x (tot κ .white) (exc κ .white) (tot κ .black) (exc κ .black) then 1 else 0

theorem matOk_mono {a b m x k e l f e' f' : Nat} (he : e' ≤ e) (hf : f' ≤ f)
    (h : matOk a b m x k e l f = true) : matOk a b m x k e' l f' = true := by
  simp only [matOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega

theorem ite_le_ite {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then 1 else 0) ≤ (if q then 1 else 0 : Nat) := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp [hp]

theorem two_sides (a b m x : Nat) (ps : List P) (kw kb : Nat) (μ : Tag → Nat)
    (hμ : ∀ c l, l ≠ .K → μ (.m c l) = 0) :
    asg (sideG dk .white ++ (sideG dk .black ++ [gE])) ps
      (fun κ => matF a b m x kw kb (plus μ κ)) ≤ matSum a b m x ps.length := by
  have hw : ∀ κ : Tag → Nat, Only .white κ → ∀ ν : Tag → Nat, Only .black ν → ∀ ε : Tag → Nat,
      (∀ c l, ε (.m c l) = 0) →
      tot (plus μ (plus κ (plus ν ε))) .white = tot κ .white ∧
      exc (plus μ (plus κ (plus ν ε))) .white = exc κ .white ∧
      tot (plus μ (plus κ (plus ν ε))) .black = tot ν .black ∧
      exc (plus μ (plus κ (plus ν ε))) .black = exc ν .black := by
    intro κ hκ ν hν ε hε
    obtain ⟨_, _, h3⟩ := hκ
    obtain ⟨_, _, h4⟩ := hν
    simp only [Color.opp] at h3 h4
    simp [tot, exc, plus, h3, h4, hε, hμ]
  let Θ₂ : Nat → Nat → Nat → Nat → Nat → Nat := fun k e _ l f =>
    if matOk a b m x k e l f then 1 else 0
  let Θ₁ : Nat → Nat → Nat → Nat := fun N k e =>
    S (List.range 144) fun i => A N i * Θ₂ k e (N - i % 16) (i % 16) (i / 16)
  refine Nat.le_trans (side_free dk .white (sideG dk .black ++ [gE]) ps _ Θ₁ ?_ ?_)
    (side_eval Θ₁ ?_ ps.length)
  · intro N k e
    apply S_mono; intro i _
    apply Nat.mul_le_mul_left
    exact ite_le_ite (matOk_mono (Nat.le_succ _) (Nat.le_refl _))
  · intro rest κ hκ
    refine Nat.le_trans (side_free dk .black [gE] rest _ (Θ₂ (tot κ .white) (exc κ .white)) ?_ ?_)
      (side_eval (Θ₂ (tot κ .white) (exc κ .white)) ?_ rest.length)
    · intro N k e
      exact ite_le_ite (matOk_mono (Nat.le_refl _) (Nat.le_succ _))
    · intro rest' ν hν
      have hE : ∀ qs : List P, asg [gE] qs (fun μ' => matF a b m x kw kb
          (plus μ (plus κ (plus ν μ')))) =
          matF a b m x kw kb (plus μ (plus κ (plus ν (cnt (qs.map fun _ => Tag.e))))) := by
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
      unfold matF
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

/-- Placing a letter that must occur exactly once. -/
theorem asg_once (l : Lt) (c : Color) (Gs : List (P → Option Tag)) (ps : List P)
    (F : (Tag → Nat) → Nat) (M : Nat)
    (h0 : ∀ κ, κ (.m c l) ≠ 1 → F κ = 0)
    (hG : ∀ g ∈ Gs, ∀ p, g p ≠ some (.m c l))
    (h1 : ∀ rest, rest.length + 1 = ps.length →
      asg Gs rest (fun κ => F (plus (cnt [Tag.m c l]) κ)) ≤ M) :
    asg (gL c l :: Gs) ps F ≤ ps.length * M := by
  have hz : ∀ (qs : List P) (G : (Tag → Nat) → Nat),
      (∀ κ, κ (.m c l) = 0 → G κ = 0) → asg Gs qs G = 0 := by
    intro qs
    induction qs with
    | nil => intro G h; rw [asg_nil]; exact h _ rfl
    | cons q qs ih =>
      intro G h
      rw [asg_cons]
      apply S_eq_zero; intro g hg
      cases hgq : g q with
      | none => rfl
      | some t =>
        simp only [orZero]
        apply ih; intro κ hκ; apply h
        have : Tag.m c l ≠ t := fun h => hG g hg q (h ▸ hgq)
        simp [bump, hκ, this]
  rw [asg_peel]
  have key : S (subs (gL c l) ps) (fun cr => asg Gs cr.2 (fun κ =>
      F (plus (cnt (cr.1.filterMap (gL c l))) κ))) ≤
      S (subs (gL c l) ps) (fun cr => (fun i => if i = 1 then M else 0) cr.1.length) := by
    apply S_mono; intro cr hcr
    have hl := subs_length hcr
    by_cases h : cr.1.length = 1
    · simp only [h, ite_true]
      obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 h
      rw [hp]
      exact h1 cr.2 (by omega)
    · simp only [h, ite_false]
      apply Nat.le_of_eq
      apply hz; intro κ hκ; apply h0
      simp only [plus, cnt_gL, ite_true, hκ]; omega
  refine Nat.le_trans key ?_
  rw [S_subs_length (gL c l) ps (fun i => if i = 1 then M else 0), countP_total _ (fun p => rfl)]
  apply Nat.le_of_eq
  induction ps.length with
  | zero => simp [bin]
  | succ n ih =>
    have : bin n (fun i => if i + 1 = 1 then M else 0) = M := by
      have h2 : ∀ n, bin n (fun i => if i + 1 = 1 then M else 0) = M := by
        intro n
        rw [bin_eq, S_range_succ']
        rw [S_eq_zero]
        · simp
        · intro i _; simp
      exact h2 n
    simp only [bin, this, ih, Nat.succ_mul]; omega

end

end Chess.Count
