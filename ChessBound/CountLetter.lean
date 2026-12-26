import ChessBound.CountSafeCard
import ChessBound.CountEval
/-!
# Letterings of men with restricted classes

`asg (G2 c) ps (matF ...)` is bounded by an explicit sum `LV` that depends only on the
numbers of men per class.
-/

namespace Chess.Count

/-! ## Choosing positions from several classes -/

section
variable {P : Type u} {T : Type v} [DecidableEq T]

theorem S_subs3 (g : P → Option T) (p₁ p₂ : P → Bool) (hd : ∀ p, p₁ p = true → p₂ p = false)
    (ps : List P) (Φ : Nat → Nat → Nat → Nat) :
    S (subs g ps) (fun cr => Φ (cr.1.countP p₁) (cr.1.countP p₂) cr.1.length) =
      bin (ps.countP fun p => (g p).isSome && p₁ p) fun x =>
        bin (ps.countP fun p => (g p).isSome && p₂ p) fun y =>
          bin (ps.countP fun p => (g p).isSome && !(p₁ p || p₂ p)) fun w => Φ x y (x + y + w) := by
  induction ps generalizing Φ with
  | nil => simp [subs, bin]
  | cons p ps ih =>
    rw [S_subs_cons]
    simp only [List.countP_cons, List.length_cons]
    by_cases hs : (g p).isSome = true
    · rw [ite_eq_left hs]
      by_cases h1 : p₁ p = true
      · have h2 := hd p h1
        simp only [hs, h1, h2, Bool.true_and, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero,
          Bool.or_false, Bool.not_true, bin]
        rw [ih (fun a b c => Φ (a + 1) b (c + 1)), ih Φ]
        congr 1
        apply bin_congr; intro x _; apply bin_congr; intro y _; apply bin_congr; intro w _
        congr 1; omega
      · by_cases h2 : p₂ p = true
        · simp only [hs, h1, h2, Bool.true_and, ite_true, Bool.false_eq_true, ite_false,
            Nat.add_zero, Bool.or_true, Bool.not_true, bin, bin_add]
          rw [ih (fun a b c => Φ a (b + 1) (c + 1)), ih Φ]
          congr 1
          apply bin_congr; intro x _; apply bin_congr; intro y _; apply bin_congr; intro w _
          congr 1; omega
        · simp only [hs, h1, h2, Bool.true_and, ite_true, Bool.false_eq_true, ite_false,
            Nat.add_zero, Bool.or_false, Bool.not_false, bin, bin_add]
          rw [ih (fun a b c => Φ a b (c + 1)), ih Φ]
          congr 1
    · simp only [hs, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_zero]
      exact ih Φ

end

/-! ## The letter sum -/

/-- Bishops of one side on `N` positions, others filled by the function `φ`. -/
def Bsum (N : Nat) (φ : Nat → Nat → Nat) : Nat :=
  S (List.range 11) fun b => S [0, 1] fun s => bw N b s * φ b s

/-- Weighted sum over the numbers of enemy knights (`x`, `y`, `w` on orthogonal blockers,
diagonal blockers and free squares), queens `q`, rooks (`z` on diagonal blockers, `v`
elsewhere) and bishops `b` with colour flag `s`. `K` men in total, class sizes `o`, `g`, `h`. -/
def LV (K o g h : Nat) (φ : Nat → Nat → Nat) : Nat :=
  S (List.range (o + 1)) fun x => ch o x * S (List.range (g + 1)) fun y => ch g y *
    S (List.range 11) fun w => ch (K - o - g - h) w *
      S (List.range 10) fun q => ch (K - (x + y + w) - (o - x) - (g - y)) q *
        S (List.range (g - y + 1)) fun z => ch (g - y) z *
          S (List.range 11) fun v => ch (K - (x + y + w) - (o - x) - (g - y) - q) v *
            Bsum (K - (x + y + w) - q - v - (g - y)) fun b s =>
              φ (x + y + w + q + (z + v) + b) (exk b s q (z + v) (x + y + w))

theorem S_congr_le {α : Type u} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    S l f ≤ S l g := S_mono h

theorem countP_len (ps : List (Cls × Sq)) :
    ps.countP (fun p => decide (p.1 = .O)) + ps.countP (fun p => decide (p.1 = .G)) +
      ps.countP (fun p => decide (p.1 = .H)) + ps.countP (fun p => decide (p.1 = .F)) =
      ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨q, s⟩ := p
    simp only [List.countP_cons, List.length_cons]
    cases q <;> simp <;> omega

theorem countP_congr' {α : Type u} {p q : α → Bool} (l : List α) (h : ∀ a, p a = q a) :
    l.countP p = l.countP q := by rw [show p = q from funext h]

theorem cnt_gNe (c : Color) (l : List (Cls × Sq)) (h : ∀ p ∈ l, (gNe c p).isSome = true) (t : Tag) :
    Chess.Count.cnt (l.filterMap (gNe c)) t = if t = .m c .N then l.length else 0 := by
  induction l with
  | nil => simp [Chess.Count.cnt]
  | cons p l ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    have : gNe c p = some (.m c .N) := by
      unfold gNe at h1 ⊢; split at h1
      · cases h1
      · rename_i hh; exact ite_eq_right hh
    simp only [List.filterMap_cons, this, Chess.Count.cnt, h2, List.length_cons]
    split <;> omega

theorem cnt_gQe (c : Color) (l : List (Cls × Sq)) (h : ∀ p ∈ l, (gQe c p).isSome = true) (t : Tag) :
    Chess.Count.cnt (l.filterMap (gQe c)) t = if t = .m c .Q then l.length else 0 := by
  induction l with
  | nil => simp [Chess.Count.cnt]
  | cons p l ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    have : gQe c p = some (.m c .Q) := by
      unfold gQe at h1 ⊢; split at h1
      · cases h1
      · rename_i hh; exact ite_eq_right hh
    simp only [List.filterMap_cons, this, Chess.Count.cnt, h2, List.length_cons]
    split <;> omega

theorem cnt_gRe (c : Color) (l : List (Cls × Sq)) (h : ∀ p ∈ l, (gRe c p).isSome = true) (t : Tag) :
    Chess.Count.cnt (l.filterMap (gRe c)) t = if t = .m c .R then l.length else 0 := by
  induction l with
  | nil => simp [Chess.Count.cnt]
  | cons p l ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    have : gRe c p = some (.m c .R) := by
      unfold gRe at h1 ⊢; split at h1
      · cases h1
      · rename_i hh; exact ite_eq_right hh
    simp only [List.filterMap_cons, this, Chess.Count.cnt, h2, List.length_cons]
    split <;> omega

theorem filterMap_gBe (c : Color) (l : List (Cls × Sq)) (h : ∀ p ∈ l, (gBe c p).isSome = true) :
    l.filterMap (gBe c) = l.filterMap (gB (fun p : Cls × Sq => isDark p.2) c) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 := h p (by simp)
    have : gBe c p = gB (fun p : Cls × Sq => isDark p.2) c p := by
      unfold gBe at h1 ⊢; split at h1
      · cases h1
      · rename_i hh; exact ite_eq_right hh
    simp only [List.filterMap_cons, this, ih fun q hq => h q (by simp [hq])]

/-- Truncation of a binomial sum at `M` when later terms vanish. -/
theorem bin_trunc (n M : Nat) (φ ψ : Nat → Nat) (h0 : ∀ i, M ≤ i → φ i = 0)
    (h : ∀ i < M, φ i ≤ ψ i) : bin n φ ≤ S (List.range M) fun i => ch n i * ψ i :=
  Nat.le_trans (bin_le_range n M φ h0) (S_mono fun i hi =>
    Nat.mul_le_mul_left _ (h i (List.mem_range.1 hi)))

theorem bin_full (n : Nat) (φ ψ : Nat → Nat) (h : ∀ i ≤ n, φ i ≤ ψ i) :
    bin n φ ≤ S (List.range (n + 1)) fun i => ch n i * ψ i := by
  rw [bin_eq]
  exact S_mono fun i hi => Nat.mul_le_mul_left _ (h i (by rw [List.mem_range] at hi; omega))

/-- Own men fill the remaining `N` positions. -/
def ownS (N : Nat) (ω : Nat → Nat) : Nat :=
  if N < 16 then S (List.range 9) fun e => A N (16 * e + N) * ω e else 0

theorem own_bound (c : Color) (ps : List (Cls × Sq)) (F : (Tag → Nat) → Nat) (ω : Nat → Nat)
    (hω : ∀ e, ω (e + 1) ≤ ω e) (hω0 : ∀ e, 8 < e → ω e = 0)
    (H : ∀ κ, Only c κ → tot κ c = ps.length → F κ ≤ ω (exc κ c)) :
    asg (sideG (fun p : Cls × Sq => isDark p.2) c) ps F ≤ ownS ps.length ω := by
  let Θ : Nat → Nat → Nat → Nat := fun N k e => if N = 0 ∧ k = ps.length then ω e else 0
  have hrest : ∀ rest : List (Cls × Sq), asg ([] : List (Cls × Sq → Option Tag)) rest =
      fun F => if rest.length = 0 then F (Chess.Count.cnt []) else 0 := by
    intro rest; funext F
    cases rest with
    | nil => simp
    | cons p l => simp [asg_cons]
  -- count the number of positions explicitly
  let F' : (Tag → Nat) → Nat := fun κ => if tot κ c = ps.length then F κ else 0
  have hF : asg (sideG (fun p : Cls × Sq => isDark p.2) c) ps F =
      asg (sideG (fun p : Cls × Sq => isDark p.2) c) ps F' := by
    unfold asg
    apply S_congr; intro w hw
    have hl : w.length = ps.length := by simpa using length_of_mem_pi hw
    have hin : ∀ t ∈ w, ∃ l, l ≠ Lt.K ∧ t = .m c l := by
      clear hl
      have : ∀ (qs : List (Cls × Sq)) (w : List Tag),
          w ∈ pi (qs.map (opts (sideG (fun p : Cls × Sq => isDark p.2) c))) →
          ∀ t ∈ w, ∃ l, l ≠ Lt.K ∧ t = .m c l := by
        intro qs
        induction qs with
        | nil => intro w hw t ht; simp [pi] at hw; subst hw; cases ht
        | cons q qs ih =>
          intro w hw t ht
          obtain ⟨a, u, rfl, ha, hu⟩ := mem_pi_cons hw
          rcases List.mem_cons.1 ht with rfl | ht
          · obtain ⟨g, hg, hgq⟩ := List.mem_filterMap.1 ha
            simp only [sideG, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · simp only [gB, Option.some.injEq] at hgq
              refine ⟨_, ?_, hgq.symm⟩; split <;> simp
            · exact ⟨.Q, by simp, by simpa [gL] using hgq.symm⟩
            · exact ⟨.R, by simp, by simpa [gL] using hgq.symm⟩
            · exact ⟨.N, by simp, by simpa [gL] using hgq.symm⟩
          · exact ih u hu t ht
      exact this ps w hw
    have htot : tot (Chess.Count.cnt w) c = w.length := by
      clear hl hw
      induction w with
      | nil => rfl
      | cons t w ih =>
        obtain ⟨l, hl, rfl⟩ := hin t (by simp)
        have := ih fun t ht => hin t (by simp [ht])
        unfold tot at this ⊢
        simp only [Chess.Count.cnt, List.length_cons]
        cases l <;> simp at hl ⊢ <;> omega
    simp only [F', htot, hl, ite_true]
  rw [hF]
  have h1 := side_free (fun p : Cls × Sq => isDark p.2) c [] ps F' Θ (by
      intro a k e; simp only [Θ]; split
      · exact hω e
      · exact Nat.le_refl _) (by
      intro rest κ hκ
      rw [hrest]
      by_cases h0 : rest.length = 0
      · simp only [h0, ite_true, Θ, true_and]
        have : plus κ (Chess.Count.cnt []) = κ := by funext t; simp [plus, Chess.Count.cnt]
        rw [this]; simp only [F']
        by_cases h2 : tot κ c = ps.length
        · rw [ite_eq_left h2, ite_eq_left h2]; exact H κ hκ h2
        · simp [h2]
      · simp [h0])
  refine Nat.le_trans h1 (Nat.le_trans (side_eval Θ (by
    intro a k e he; simp only [Θ]; rw [hω0 e he]; simp) ps.length) ?_)
  rw [show 144 = 16 * 9 from rfl, S_range_mul]
  unfold ownS
  by_cases hn : ps.length < 16
  · rw [ite_eq_left hn]
    apply S_mono; intro e he
    rw [List.mem_range] at he
    have h3 : S (List.range 16) (fun k => A ps.length (16 * e + k) *
        Θ (ps.length - (16 * e + k) % 16) ((16 * e + k) % 16) ((16 * e + k) / 16)) =
        S (List.range 16) (fun k => if ps.length = k then A ps.length (16 * e + k) * ω e else 0) := by
      apply S_congr; intro k hk
      rw [List.mem_range] at hk
      rw [show (16 * e + k) % 16 = k by omega, show (16 * e + k) / 16 = e by omega]
      simp only [Θ]
      by_cases h : ps.length = k
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega), Nat.mul_zero]
    rw [h3, S_ite_eq _ List.nodup_range]
    split <;> simp
  · rw [ite_eq_right hn, S_eq_zero]
    · exact Nat.zero_le _
    · intro e he
      rw [List.mem_range] at he
      apply S_eq_zero
      intro k hk
      rw [List.mem_range] at hk
      simp only [Θ]
      rw [ite_eq_right (by omega), Nat.mul_zero]

/-! ## The bound for `asg (G2 c)` -/

/-- Material conditions in terms of the enemy excess `e` and the own excess `eo`; `K` men. -/
def cnd (c : Color) (a b m K e eo : Nat) : Bool :=
  decide ((match c with | .black => a | .white => b) + e ≤ 8) &&
  decide ((match c with | .black => b | .white => a) + eo ≤ 8) &&
  decide (2 + K + 2 * (a + b) + e + eo ≤ 40 + m)

/-- Value attached to `k` enemy men with excess `e`. -/
def ownV (c : Color) (a b m K k e : Nat) : Nat :=
  ownS (K - k) fun eo => if cnd c a b m K e eo then 1 else 0

theorem ownV_zero (c : Color) (a b m K k e : Nat) (h : 8 < e) : ownV c a b m K k e = 0 := by
  unfold ownV ownS
  split
  case isFalse => rfl
  apply S_eq_zero; intro eo _
  have : cnd c a b m K e eo = false := by
    unfold cnd
    rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    left; left; simp only [decide_eq_false_iff_not]; omega
  simp [this]

theorem ownV_mono (c : Color) (a b m K k e : Nat) :
    ownV c a b m K k (e + 1) ≤ ownV c a b m K k e := by
  unfold ownV ownS
  split
  case isFalse => exact Nat.le_refl _
  apply S_mono; intro eo _
  apply Nat.mul_le_mul_left
  apply ite_le_ite
  unfold cnd
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem matF_split (c : Color) (a b m K : Nat) (μ κ : Tag → Nat)
    (hμ : Only c.opp μ) (hκ : Only c κ) (ht : tot μ c.opp + tot κ c = K) :
    matF a b m 2 0 0 (plus μ κ) ≤ if cnd c a b m K (exc μ c.opp) (exc κ c) then 1 else 0 := by
  obtain ⟨_, h1, h2⟩ := hμ
  obtain ⟨_, h3, h4⟩ := hκ
  unfold matF
  apply ite_le_ite
  rintro ⟨_, _, h⟩
  simp only [matOk, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [cnd, Bool.and_eq_true, decide_eq_true_eq]
  cases c <;> simp only [Color.opp] at * <;>
    simp only [tot, exc, plus, h2, h4, Nat.zero_add, Nat.add_zero] at * <;> omega

theorem bin_zero (φ : Nat → Nat) : bin 0 φ = φ 0 := rfl

/-- Rooks and bishops. -/
def LR (len o g : Nat) (ψ : Nat → Nat → Nat → Nat) : Nat :=
  S (List.range (g + 1)) fun z => ch g z * S (List.range 11) fun v => ch (len - o - g) v *
    Bsum (len - v - g) fun b s => ψ (z + v) b s

/-- Queens, rooks and bishops. -/
def LQ (len o g : Nat) (ψ : Nat → Nat → Nat → Nat → Nat) : Nat :=
  S (List.range 10) fun q => ch (len - o - g) q * LR (len - q) o g (ψ q)

theorem Bsum_mono {N : Nat} {φ ψ : Nat → Nat → Nat} (h : ∀ b s, φ b s ≤ ψ b s) :
    Bsum N φ ≤ Bsum N ψ :=
  S_mono fun _ _ => S_mono fun _ _ => Nat.mul_le_mul_left _ (h _ _)

theorem Bsum_zero {N : Nat} {φ : Nat → Nat → Nat} (h : ∀ b s, φ b s = 0) : Bsum N φ = 0 := by
  unfold Bsum
  apply S_eq_zero; intro b _; apply S_eq_zero; intro s _; rw [h, Nat.mul_zero]

theorem LR_zero {len o g : Nat} {ψ : Nat → Nat → Nat → Nat} (h : ∀ r b s, ψ r b s = 0) :
    LR len o g ψ = 0 := by
  unfold LR
  apply S_eq_zero; intro z _
  rw [S_eq_zero, Nat.mul_zero]
  intro v _
  rw [Bsum_zero fun b s => h _ b s, Nat.mul_zero]

theorem LQ_zero {len o g : Nat} {ψ : Nat → Nat → Nat → Nat → Nat}
    (h : ∀ q r b s, ψ q r b s = 0) : LQ len o g ψ = 0 := by
  unfold LQ
  apply S_eq_zero; intro q _
  rw [LR_zero fun r b s => h q r b s, Nat.mul_zero]

/-- Content with `n` knights, `q` queens and `r` rooks of color `d` and nothing else. -/
def Has (d : Color) (n q r : Nat) (μ : Tag → Nat) : Prop :=
  Only d μ ∧ μ (.m d .N) = n ∧ μ (.m d .Q) = q ∧ μ (.m d .R) = r ∧
    μ (.m d .Bd) = 0 ∧ μ (.m d .Bl) = 0

theorem Only_plus {d : Color} {μ κ : Tag → Nat} (h : Only d μ) (h' : Only d κ) :
    Only d (plus μ κ) :=
  ⟨by simp [plus, h.1, h'.1], by simp [plus, h.2.1, h'.2.1], fun l => by
    simp [plus, h.2.2 l, h'.2.2 l]⟩

theorem Only_one (d : Color) (l : Lt) (hl : l ≠ .K) (μ : Tag → Nat) (n : Nat)
    (h : ∀ t, μ t = if t = .m d l then n else 0) : Only d μ := by
  refine ⟨by simp [h], ?_, fun l' => ?_⟩
  · rw [h]; exact ite_eq_right fun e => hl (by simpa using e.symm)
  · rw [h]; exact ite_eq_right fun e => by cases d <;> simp [Color.opp] at e

theorem plus_assoc (a b c : Tag → Nat) : plus a (plus b c) = plus (plus a b) c := by
  funext t; simp only [plus]; omega

theorem len_split (ps : List (Cls × Sq)) :
    cO ps + cG ps + cH ps + ps.countP (fun p => decide (p.1 = .F)) = ps.length :=
  countP_len ps

section
variable (c : Color) (a b m K : Nat)

theorem bw_split (N b : Nat) (φ : Nat → Nat → Nat) :
    S [0, 1] (fun s => bw N b s * φ b s) = (ch N b - mono N b) * φ b 0 + mono N b * φ b 1 := by
  simp [bw]

theorem Bsum_congr {N N' : Nat} (h : N = N') (φ : Nat → Nat → Nat) : Bsum N φ ≤ Bsum N' φ := by
  subst h; exact Nat.le_refl _

theorem stageB (ps : List (Cls × Sq)) (n q r : Nat) (μ : Tag → Nat) (hμ : Has c.opp n q r μ)
    (hK : n + q + r + ps.length = K) :
    asg (gBe c.opp :: sideG (fun p : Cls × Sq => isDark p.2) c) ps
      (fun κ => matF a b m 2 0 0 (plus μ κ)) ≤
    Bsum (ps.length - cG ps) fun β s => ownV c a b m K (n + q + r + β) (exk β s q r n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hμ
  rw [asg_peel]
  have hok : ps.countP (fun p => (gBe c.opp p).isSome) = ps.length - cG ps := by
    have := len_split ps
    have h7 : ps.countP (fun p => (gBe c.opp p).isSome) + cG ps = ps.length := by
      clear this hK
      unfold cG
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.countP_cons, List.length_cons]
        by_cases hp : p.1 = .G <;> simp [gBe, isG, hp] at ih ⊢ <;> omega
    omega
  refine Nat.le_trans ?_ (Nat.le_trans (S_subs_bishops (gBe c.opp) (fun p => isDark p.2) ps
    (fun β => ownV c a b m K (n + q + r + β) (exk β 0 q r n))
    (fun β => ownV c a b m K (n + q + r + β) (exk β 1 q r n))
    (fun β => ownV_mono c a b m K _ _)) ?_)
  · apply S_mono; intro cr hcr
    have hl := subs_length hcr
    have hso := subs_ok hcr
    rw [filterMap_gBe c.opp cr.1 hso]
    have hOnly : Only c.opp (Chess.Count.cnt
        (cr.1.filterMap (gB (fun p : Cls × Sq => isDark p.2) c.opp))) := by
      refine ⟨by simp [cnt_gB], by simp [cnt_gB], fun l => ?_⟩
      cases c <;> simp [cnt_gB, Color.opp]
    have hO2 := Only_plus h1 hOnly
    have hmix := mixed_excess (fun p : Cls × Sq => isDark p.2) cr.1
    have hcn := countP_not (fun p : Cls × Sq => isDark p.2) cr.1
    have htot : tot (plus μ (Chess.Count.cnt
        (cr.1.filterMap (gB (fun p : Cls × Sq => isDark p.2) c.opp)))) c.opp =
        n + q + r + cr.1.length := by
      simp [tot, plus, cnt_gB, h2, h3, h4, h5, h6]; omega
    have hexc : exc (plus μ (Chess.Count.cnt
        (cr.1.filterMap (gB (fun p : Cls × Sq => isDark p.2) c.opp)))) c.opp =
        exk cr.1.length (if mixed (fun p : Cls × Sq => isDark p.2) cr.1 then 0 else 1) q r n := by
      simp [exc, exk, plus, cnt_gB, h2, h3, h4, h5, h6]; omega
    have hb := own_bound c cr.2 (fun κ => matF a b m 2 0 0 (plus μ (plus (Chess.Count.cnt
        (cr.1.filterMap (gB (fun p : Cls × Sq => isDark p.2) c.opp))) κ)))
      (fun eo => if cnd c a b m K (exk cr.1.length
        (if mixed (fun p : Cls × Sq => isDark p.2) cr.1 then 0 else 1) q r n) eo then 1 else 0)
      (by
        intro e; apply ite_le_ite
        unfold cnd; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by
        intro e he
        apply ite_eq_right
        unfold cnd; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      (by
        intro κ hκ ht
        rw [plus_assoc, ← hexc]
        exact matF_split c a b m K _ κ hO2 hκ (by rw [htot, ht]; omega))
    have hlen : cr.2.length = K - (n + q + r + cr.1.length) := by omega
    refine Nat.le_trans hb (Nat.le_of_eq ?_)
    unfold ownV
    rw [hlen]
    by_cases h : mixed (fun p : Cls × Sq => isDark p.2) cr.1 = true
    · simp only [h, ite_true]
    · simp only [h, ite_false, Bool.false_eq_true]
  · rw [hok]
    refine Nat.le_trans (S_range_le 11 ?_) (Nat.le_of_eq ?_)
    · intro β hβ
      rw [ownV_zero _ _ _ _ _ _ _ (exk_large _ _ _ _ _ (by omega)),
        ownV_zero _ _ _ _ _ _ _ (exk_large _ _ _ _ _ (by omega))]
      simp
    · unfold Bsum
      apply S_congr; intro β _
      exact (bw_split (ps.length - cG ps) β
        (fun β s => ownV c a b m K (n + q + r + β) (exk β s q r n))).symm

theorem stageR (ps : List (Cls × Sq)) (n q : Nat) (μ : Tag → Nat) (hμ : Has c.opp n q 0 μ)
    (hK : n + q + ps.length = K) :
    asg (gRe c.opp :: gBe c.opp :: sideG (fun p : Cls × Sq => isDark p.2) c) ps
      (fun κ => matF a b m 2 0 0 (plus μ κ)) ≤
    LR ps.length (cO ps) (cG ps) fun r β s =>
      ownV c a b m K (n + q + r + β) (exk β s q r n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hμ
  rw [asg_peel]
  have hsplit := len_split ps
  let Φ : Nat → Nat → Nat → Nat := fun z _ t =>
    Bsum (ps.length - t - (cG ps - z)) fun β s => ownV c a b m K (n + q + t + β) (exk β s q t n)
  have step : S (subs (gRe c.opp) ps) (fun cr =>
      asg (gBe c.opp :: sideG (fun p : Cls × Sq => isDark p.2) c) cr.2 (fun κ =>
        matF a b m 2 0 0 (plus μ (plus (Chess.Count.cnt (cr.1.filterMap (gRe c.opp))) κ)))) ≤
      S (subs (gRe c.opp) ps) (fun cr =>
        Φ (cr.1.countP fun p => isG p.1) (cr.1.countP fun _ => false) cr.1.length) := by
    apply S_mono; intro cr hcr
    have hl := subs_length hcr
    have hg := subs_countP (fun p : Cls × Sq => isG p.1) hcr
    have hc := cnt_gRe c.opp cr.1 (subs_ok hcr)
    have := stageB c a b m K cr.2 n q cr.1.length
      (plus μ (Chess.Count.cnt (cr.1.filterMap (gRe c.opp))))
      ⟨Only_plus h1 (Only_one c.opp .R (by simp) _ _ hc), by simp [plus, hc, h2],
        by simp [plus, hc, h3], by simp [plus, hc, h4], by simp [plus, hc, h5],
        by simp [plus, hc, h6]⟩ (by omega)
    simp only [← plus_assoc] at this
    have e1 : cr.2.length = ps.length - cr.1.length := by omega
    have e2 : cG cr.2 = cG ps - cr.1.countP (fun p => isG p.1) := by
      unfold cG; omega
    rw [e1, e2] at this
    exact this
  refine Nat.le_trans step ?_
  rw [S_subs3 (gRe c.opp) (fun p => isG p.1) (fun _ => false) (fun _ _ => rfl) ps Φ]
  have n1 : ps.countP (fun p => (gRe c.opp p).isSome && isG p.1) = cG ps := by
    apply countP_congr'; intro p
    by_cases hp : p.1 = .O <;> by_cases hq : p.1 = .G <;> simp [gRe, isG, hp, hq]
  have n2 : ps.countP (fun p => (gRe c.opp p).isSome && false) = 0 := by simp
  have n3 : ps.countP (fun p => (gRe c.opp p).isSome && !(isG p.1 || false)) =
      ps.length - cO ps - cG ps := by
    have : ps.countP (fun p => (gRe c.opp p).isSome && !(isG p.1 || false)) + cO ps + cG ps =
        ps.length := by
      clear step hsplit hK n1 n2 Φ
      unfold cO cG
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.countP_cons, List.length_cons]
        by_cases hp : p.1 = .O <;> by_cases hq : p.1 = .G <;>
          simp [gRe, isG, isO, hp, hq] at ih ⊢ <;> omega
    omega
  rw [n1, n2, n3]
  have key : ∀ z ≤ cG ps, (bin 0 fun y => bin (ps.length - cO ps - cG ps) fun w => Φ z y (z + y + w)) ≤
      S (List.range 11) fun v => ch (ps.length - cO ps - cG ps) v *
        Bsum (ps.length - v - cG ps) fun β s =>
          ownV c a b m K (n + q + (z + v) + β) (exk β s q (z + v) n) := by
    intro z hz
    rw [bin_zero]
    refine bin_trunc (ps.length - cO ps - cG ps) 11 (fun w => Φ z 0 (z + 0 + w)) _ ?_ ?_
    · intro v hv
      exact Bsum_zero fun β s => ownV_zero c a b m K _ _ (exk_large _ _ _ _ _ (by omega))
    · intro v _
      exact Bsum_congr (by omega) _
  exact bin_full (cG ps) _ _ key

theorem stageQ (ps : List (Cls × Sq)) (n : Nat) (μ : Tag → Nat) (hμ : Has c.opp n 0 0 μ)
    (hK : n + ps.length = K) :
    asg (gQe c.opp :: gRe c.opp :: gBe c.opp :: sideG (fun p : Cls × Sq => isDark p.2) c) ps
      (fun κ => matF a b m 2 0 0 (plus μ κ)) ≤
    LQ ps.length (cO ps) (cG ps) fun q r β s =>
      ownV c a b m K (n + q + r + β) (exk β s q r n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hμ
  rw [asg_peel]
  have hsplit := len_split ps
  let Φ : Nat → Nat := fun q => LR (ps.length - q) (cO ps) (cG ps) fun r β s =>
      ownV c a b m K (n + q + r + β) (exk β s q r n)
  have step : S (subs (gQe c.opp) ps) (fun cr =>
      asg (gRe c.opp :: gBe c.opp :: sideG (fun p : Cls × Sq => isDark p.2) c) cr.2 (fun κ =>
        matF a b m 2 0 0 (plus μ (plus (Chess.Count.cnt (cr.1.filterMap (gQe c.opp))) κ)))) ≤
      S (subs (gQe c.opp) ps) (fun cr => Φ cr.1.length) := by
    apply S_mono; intro cr hcr
    have hl := subs_length hcr
    have hg := subs_countP (fun p : Cls × Sq => isG p.1) hcr
    have ho := subs_countP (fun p : Cls × Sq => isO p.1) hcr
    have hso := subs_ok hcr
    have z1 : cr.1.countP (fun p => isG p.1) = 0 := by
      rw [List.countP_eq_zero]; intro p hp hq
      have := hso p hp
      have hq : p.1 = .G := by simpa [isG] using hq
      simp [gQe, hq] at this
    have z2 : cr.1.countP (fun p => isO p.1) = 0 := by
      rw [List.countP_eq_zero]; intro p hp hq
      have := hso p hp
      have hq : p.1 = .O := by simpa [isO] using hq
      simp [gQe, hq] at this
    have hc := cnt_gQe c.opp cr.1 hso
    have := stageR c a b m K cr.2 n cr.1.length
      (plus μ (Chess.Count.cnt (cr.1.filterMap (gQe c.opp))))
      ⟨Only_plus h1 (Only_one c.opp .Q (by simp) _ _ hc), by simp [plus, hc, h2],
        by simp [plus, hc, h3], by simp [plus, hc, h4], by simp [plus, hc, h5],
        by simp [plus, hc, h6]⟩ (by omega)
    simp only [← plus_assoc] at this
    rw [show cr.2.length = ps.length - cr.1.length by omega,
      show cG cr.2 = cG ps by unfold cG; omega, show cO cr.2 = cO ps by unfold cO; omega] at this
    exact this
  refine Nat.le_trans step ?_
  rw [S_subs_length (gQe c.opp) ps Φ]
  have n1 : ps.countP (fun p => (gQe c.opp p).isSome) = ps.length - cO ps - cG ps := by
    have : ps.countP (fun p => (gQe c.opp p).isSome) + cO ps + cG ps = ps.length := by
      clear step hsplit hK Φ
      unfold cO cG
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.countP_cons, List.length_cons]
        by_cases hp : p.1 = .O <;> by_cases hq : p.1 = .G <;>
          simp [gQe, isG, isO, hp, hq] at ih ⊢ <;> omega
    omega
  rw [n1]
  unfold LQ
  apply bin_trunc
  · intro q hq
    apply LR_zero; intro r β s
    exact ownV_zero _ _ _ _ _ _ _ (exk_large _ _ _ _ _ (by omega))
  · intro q _; exact Nat.le_refl _

end

theorem asg_G2 (c : Color) (ps : List (Cls × Sq)) (a b m : Nat) :
    asg (G2 c) ps (matF a b m 2 0 0) ≤
      LV ps.length (cO ps) (cG ps) (cH ps) (ownV c a b m ps.length) := by
  unfold G2
  rw [asg_peel]
  have hsplit := len_split ps
  let Φ : Nat → Nat → Nat → Nat := fun x y n =>
    LQ (ps.length - n) (cO ps - x) (cG ps - y) fun q r β s =>
      ownV c a b m ps.length (n + q + r + β) (exk β s q r n)
  have step : S (subs (gNe c.opp) ps) (fun cr =>
      asg (gQe c.opp :: gRe c.opp :: gBe c.opp :: sideG (fun p : Cls × Sq => isDark p.2) c) cr.2
        (fun κ => matF a b m 2 0 0 (plus (Chess.Count.cnt (cr.1.filterMap (gNe c.opp))) κ))) ≤
      S (subs (gNe c.opp) ps) (fun cr =>
        Φ (cr.1.countP fun p => isO p.1) (cr.1.countP fun p => isG p.1) cr.1.length) := by
    apply S_mono; intro cr hcr
    have hl := subs_length hcr
    have hg := subs_countP (fun p : Cls × Sq => isG p.1) hcr
    have ho := subs_countP (fun p : Cls × Sq => isO p.1) hcr
    have hc := cnt_gNe c.opp cr.1 (subs_ok hcr)
    have := stageQ c a b m ps.length cr.2 cr.1.length
      (Chess.Count.cnt (cr.1.filterMap (gNe c.opp)))
      ⟨Only_one c.opp .N (by simp) _ _ hc, by simp [hc], by simp [hc], by simp [hc], by simp [hc],
        by simp [hc]⟩ hl
    rw [show cr.2.length = ps.length - cr.1.length by omega,
      show cG cr.2 = cG ps - cr.1.countP (fun p => isG p.1) by unfold cG; omega,
      show cO cr.2 = cO ps - cr.1.countP (fun p => isO p.1) by unfold cO; omega] at this
    exact this
  refine Nat.le_trans step ?_
  rw [S_subs3 (gNe c.opp) (fun p => isO p.1) (fun p => isG p.1) (by
    intro p hp; have hp : p.1 = .O := by simpa [isO] using hp
    simp [isG, hp]) ps Φ]
  have n1 : ps.countP (fun p => (gNe c.opp p).isSome && isO p.1) = cO ps := by
    apply countP_congr'; intro p
    by_cases hp : p.1 = .H <;> by_cases hq : p.1 = .O <;> simp [gNe, isO, hp, hq]
  have n2 : ps.countP (fun p => (gNe c.opp p).isSome && isG p.1) = cG ps := by
    apply countP_congr'; intro p
    by_cases hp : p.1 = .H <;> by_cases hq : p.1 = .G <;> simp [gNe, isG, hp, hq]
  have n3 : ps.countP (fun p => (gNe c.opp p).isSome && !(isO p.1 || isG p.1)) =
      ps.length - cO ps - cG ps - cH ps := by
    have : ps.countP (fun p => (gNe c.opp p).isSome && !(isO p.1 || isG p.1)) =
        ps.countP (fun p => decide (p.1 = .F)) := by
      apply countP_congr'; intro p
      obtain ⟨q, s⟩ := p
      cases q <;> simp [gNe, isG, isO]
    omega
  rw [n1, n2, n3]
  unfold LV
  apply bin_full; intro x hx
  apply bin_full; intro y hy
  apply bin_trunc
  · intro w hw
    apply LQ_zero; intro q r β s
    exact ownV_zero _ _ _ _ _ _ _ (exk_large _ _ _ _ _ (by omega))
  · intro w _
    simp only [Φ, LQ, LR]
    apply S_mono; intro q _
    apply Nat.mul_le_mul_left
    apply S_mono; intro z _
    apply Nat.mul_le_mul_left
    apply S_mono; intro v _
    exact Nat.mul_le_mul_right _ (Nat.le_of_eq (congrArg (fun N => ch N v) (by omega)))

end Chess.Count
