import ChessBound.CountPeel
import ChessBound.Inv
/-!
# Placing one side's men on unrestricted positions
-/

namespace Chess.Count

/-- Letters for men other than pawns; bishops carry the colour of their square. -/
inductive Lt | K | Bl | Bd | Q | R | N
  deriving DecidableEq, Repr

/-- `e` is an empty square, `m c l` a man. -/
inductive Tag | e | m (c : Color) (l : Lt)
  deriving DecidableEq, Repr

/-- Promotion excess of a content. -/
def exc (κ : Tag → Nat) (c : Color) : Nat :=
  (κ (.m c .Q) - 1) + (κ (.m c .R) - 2) + (κ (.m c .N) - 2) +
  (κ (.m c .Bd) - 1) + (κ (.m c .Bl) - 1)

/-- Men other than pawns and king. -/
def tot (κ : Tag → Nat) (c : Color) : Nat :=
  κ (.m c .Q) + κ (.m c .R) + κ (.m c .N) + κ (.m c .Bd) + κ (.m c .Bl)

/-- The content consists of non-king men of color `c` only. -/
def Only (c : Color) (κ : Tag → Nat) : Prop :=
  κ .e = 0 ∧ κ (.m c .K) = 0 ∧ ∀ l, κ (.m c.opp l) = 0

/-- Excess in terms of the numbers of each kind; `s` marks single-coloured bishops. -/
def exk (b s q r n : Nat) : Nat := (q - 1) + (r - 2) + (n - 2) + (b - 2 + s)

section
variable {P : Type u} (dk : P → Bool) (c : Color)

def gB : P → Option Tag := fun p => some (.m c (if dk p then .Bd else .Bl))
def gL (l : Lt) : P → Option Tag := fun _ => some (.m c l)

theorem countP_total (g : P → Option Tag) (h : ∀ p, (g p).isSome = true) (ps : List P) :
    ps.countP (fun p => (g p).isSome) = ps.length := by
  rw [List.countP_eq_length]; intro p _; exact h p

theorem cnt_gL (l : Lt) (ch : List P) (t : Tag) :
    cnt (ch.filterMap (gL c l)) t = if t = .m c l then ch.length else 0 := by
  induction ch with
  | nil => simp [cnt]
  | cons p ps ih =>
    simp only [gL, List.filterMap_cons, cnt, List.length_cons] at ih ⊢
    rw [ih]; split <;> omega

theorem cnt_gB (ch : List P) (t : Tag) :
    cnt (ch.filterMap (gB dk c)) t =
      if t = .m c .Bd then ch.countP dk else if t = .m c .Bl then ch.countP (fun p => !dk p)
      else 0 := by
  induction ch with
  | nil => simp [cnt]
  | cons p ps ih =>
    simp only [gB, List.filterMap_cons, cnt, List.countP_cons] at ih ⊢
    rw [ih]
    cases dk p <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true,
      Bool.not_false] <;> by_cases h1 : t = .m c .Bd <;> by_cases h2 : t = .m c .Bl <;>
      simp [h1, h2]

theorem countP_not (ch : List P) : ch.countP dk + ch.countP (fun p => !dk p) = ch.length := by
  induction ch with
  | nil => rfl
  | cons p ps ih => simp only [List.countP_cons, List.length_cons]; cases dk p <;> simp <;> omega

theorem mixed_excess (ch : List P) :
    (ch.countP dk - 1) + (ch.countP (fun p => !dk p) - 1) =
      ch.length - 2 + (if mixed dk ch then 0 else 1) := by
  have h := countP_not dk ch
  have h1 : ch.all dk = true ↔ ch.countP (fun p => !dk p) = 0 := by
    rw [List.countP_eq_zero, List.all_eq_true]; simp
  have h2 : (ch.all fun p => !dk p) = true ↔ ch.countP dk = 0 := by
    rw [List.countP_eq_zero, List.all_eq_true]; simp
  unfold mixed
  by_cases hl : ch.length < 2
  · simp only [hl, decide_true, Bool.true_or, ite_true]; omega
  · by_cases ha : ch.all dk = true
    · have := h1.1 ha
      simp only [hl, ha, decide_false, Bool.true_or, Bool.not_true, Bool.or_false,
        Bool.false_eq_true, ite_false]
      omega
    · have h3 : ch.countP (fun p => !dk p) ≠ 0 := fun h => ha (h1.2 h)
      by_cases hb : (ch.all fun p => !dk p) = true
      · have := h2.1 hb
        simp only [hl, hb, decide_false, Bool.or_true, Bool.not_true, Bool.or_false,
          Bool.false_eq_true, ite_false]
        omega
      · have h4 : ch.countP dk ≠ 0 := fun h => hb (h2.2 h)
        simp only [hl, ha, hb, decide_false, Bool.or_self, Bool.not_false, Bool.or_true,
          ite_true]
        omega

/-- Nested binomial sums over the numbers of queens, rooks and knights. -/
def qrn (Θ : Nat → Nat → Nat → Nat) (N b s : Nat) : Nat :=
  bin N fun q => bin (N - q) fun r => bin (N - q - r) fun n =>
    Θ (N - q - r - n) (b + q + r + n) (exk b s q r n)

theorem side_free (Rest : List (P → Option Tag)) (ps : List P) (F : (Tag → Nat) → Nat)
    (Θ : Nat → Nat → Nat → Nat) (hΘ : ∀ a k e, Θ a k (e + 1) ≤ Θ a k e)
    (H : ∀ rest κ, Only c κ → asg Rest rest (fun μ => F (plus κ μ)) ≤
      Θ rest.length (tot κ c) (exc κ c)) :
    asg (gB dk c :: gL c .Q :: gL c .R :: gL c .N :: Rest) ps F ≤
      S (List.range (ps.length + 1)) (fun b =>
        (ch ps.length b - mono ps.length b) * qrn Θ (ps.length - b) b 0 +
        mono ps.length b * qrn Θ (ps.length - b) b 1) := by
  rw [asg_peel]
  have hN : ps.countP (fun p => (gB dk c p).isSome) = ps.length :=
    countP_total _ (fun p => rfl) ps
  refine Nat.le_trans ?_ (Nat.le_trans (S_subs_bishops (gB dk c) dk ps
    (fun b => qrn Θ (ps.length - b) b 0) (fun b => qrn Θ (ps.length - b) b 1) ?_) ?_)
  · apply S_mono
    intro cr hcr
    have hl1 := subs_length hcr
    have hr : cr.2.length = ps.length - cr.1.length := by omega
    have key : asg (gL c .Q :: gL c .R :: gL c .N :: Rest) cr.2
        (fun κ => F (plus (cnt (cr.1.filterMap (gB dk c))) κ)) ≤
        qrn Θ (ps.length - cr.1.length) cr.1.length (if mixed dk cr.1 then 0 else 1) := by
      rw [asg_peel, ← hr, qrn, ← countP_total (gL c .Q) (fun p => rfl) cr.2, ← S_subs_length]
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
      · simp [plus, cnt_gB, cnt_gL, exc, exk]; omega
    split
    · rename_i h; simpa [h] using key
    · rename_i h; simpa [h] using key
  · intro b
    unfold qrn
    apply bin_mono; intro q _; apply bin_mono; intro r _; apply bin_mono; intro n _
    exact hΘ _ _ _
  · rw [hN]; exact Nat.le_refl _

end

end Chess.Count
