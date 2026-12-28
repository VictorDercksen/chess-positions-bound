import ChessBound.R5TableSum
/-!
# Table for typed squares, part 1: officers with two classes, for any bounds and any weights

As `R5TableClass`, but the bounds `cm`, `wd` of the two sides only need the three order properties `Tp`, and the weight of an officer is
any product of a weight at `M`'s king and a weight at `D`'s king.
-/

namespace Chess.R5.T.Typ
open Count
set_option linter.constructorNameAsVariable false

/-- Order properties of the bounds for the two sides. -/
structure Tp (cm wd : (Fl → Nat) → Nat → Nat) : Prop where
  mono : ∀ κ E, Lim κ → E < 8 → cm κ E ≤ cm κ (E + 1)
  p3 : ∀ κ x E, x ≠ .n → Lim (bump x κ) → E ≤ 8 → cm (bump x κ) E ≤ cm (bump .n κ) E
  p2 : ∀ κ x e, x ≠ .n → Lim (bump x κ) → e ≤ 8 → wd (bump x κ) e ≤ wd (bump .n κ) e

section
variable {cm wd : (Fl → Nat) → Nat → Nat} (hT : Tp cm wd)
include hT

theorem cm_mono' {κ : Fl → Nat} (h : Lim κ) {x y : Nat} (hxy : x ≤ y) (hy : y ≤ 8) : cm κ x ≤ cm κ y := by
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega) (by omega)) (hT.mono κ (x + d) h (by omega))

/-- The sum over the splits is bounded by classes. `W` counts the letters of `M`, up to the factors `α`, `β`. -/
theorem split_le_TT {α β A M C : Nat} (hA : A ≤ 8) (hM : M ≤ 8) {W : Nat → List Of → Nat} (l : List Of)
    (hW : ∀ X E, (∀ x ∈ X, x ∈ l) → E ≤ 8 → Lim (kd (X.map fl2)) → α * W E X ≤ β * cm (kd (X.map fl2)) E)
    (hD : ∀ Y E, (∀ x ∈ Y, x ∈ l) → E ≤ 8 → Lim (km (Y.map fl2)) → wdx E Y ≤ S (List.range (E + 1)) (wd (km (Y.map fl2))))
    (h3 : Lim (km (l.map fl2))) (h4 : Lim (kd (l.map fl2))) :
    α * S (spl l) (fun p => S (pi (p.2.map fun _ => K4)) fun v =>
        if noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ M then W (min A (C - ex1 (p.2.zip v))) p.1 else 0) ≤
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
  refine Nat.le_trans (S_mono (g := fun v => if noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ M then
      β * cm (kd (p.1.map fl2)) (min A (C - ex1 (p.2.zip v))) else 0) fun v _ => ?_)
    (Nat.le_trans (abel (pi (p.2.map fun _ => K4)) (fun v => noh (p.2.zip v))
      (fun v => ex1 (p.2.zip v)) (wd (km (p.2.map fl2))) M (fun E hE => hD p.2 E hm.2 (by omega) l2)
      (fun e => β * cm (kd (p.1.map fl2)) (min A (C - e)))
      fun e => Nat.mul_le_mul_left _ (cm_mono' hT l1 (by omega) (by omega))) (Nat.le_of_eq ?_))
  · split
    · exact hW p.1 _ hm.1 (by omega) l1
    · exact Nat.le_refl _
  · rw [← S_mul_left]
    apply S_congr; intro e _
    exact Nat.mul_left_comm _ _ _

/-- An officer with two classes and one without can be replaced by two with one class. -/
theorem TT_exch' {A M C : Nat} (hA : A ≤ 8) (hM : M ≤ 8) (f g : Fl) (hf : f ≠ .n) (hg : g ≠ .n) (l : List (Fl × Fl))
    (h1 : Lim (km ((f, g) :: (.n, .n) :: l))) (h2 : Lim (kd ((f, g) :: (.n, .n) :: l))) :
    TT cm wd A M C ((f, g) :: (.n, .n) :: l) ≤ TT cm wd A M C ((f, .n) :: (.n, g) :: l) := by
  let H : List (Fl × Fl) → List (Fl × Fl) → Nat := fun X Y =>
    S (List.range (M + 1)) fun e => wd (km Y) e * cm (kd X) (min A (C - e))
  show S (spl _) (fun p => H p.1 p.2) ≤ S (spl _) fun p => H p.1 p.2
  rw [S_spl_cons, S_spl_cons, S_spl_cons _ l fun X Y => H (_ :: X) Y + H X (_ :: Y),
    S_spl_cons _ l fun X Y => H (_ :: X) Y + H X (_ :: Y)]
  apply S_mono; intro p hp
  have hc : ∀ x, kd p.1 x ≤ kd l x ∧ km p.2 x ≤ km l x := by
    intro x
    have e1 := spl_countP (fun y : Fl × Fl => decide (y.2 = x)) hp
    have e2 := spl_countP (fun y : Fl × Fl => decide (y.1 = x)) hp
    unfold kd km; omega
  have l1 : Lim (bump g (kd p.1)) := h2.mono fun x => by
    rw [kd_cons, kd_cons]; have := (hc x).1; simp only [bump]; omega
  have l2 : Lim (bump f (km p.2)) := h1.mono fun x => by
    rw [km_cons, km_cons]; have := (hc x).2; simp only [bump]; omega
  simp only [H, ← S_add]
  apply S_mono; intro e he
  rw [List.mem_range] at he
  simp only [kd_cons, km_cons]
  rw [bump_comm .n g]
  have := exch (hT.p2 (km p.2) f e hf l2 (by omega)) (hT.p3 (kd p.1) g (min A (C - e)) hg l1 (by omega))
  omega

end

/-! ## Weights -/

/-- Product of the weights, `p` at `M`'s king, `q` at `D`'s king. -/
def wG (p q : Fl → Nat) (l : List (Fl × Fl)) : Nat := (l.map fun x => p x.1 * q x.2).prod

theorem wG_perm (p q : Fl → Nat) {l l' : List (Fl × Fl)} (h : l.Perm l') : wG p q l = wG p q l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => unfold wG at ih ⊢; simp only [List.map_cons, List.prod_cons, ih]
  | swap x y l => unfold wG; simp only [List.map_cons, List.prod_cons]; ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

theorem undouble' {cm wd : (Fl → Nat) → Nat → Nat} (hT : Tp cm wd) {A M C : Nat} (hA : A ≤ 8) (hM : M ≤ 8) (k : Nat) :
    ∀ l : List (Fl × Fl), dbl l = k → k ≤ fre l → Lim (km l) → Lim (kd l) →
    ∃ l', dbl l' = 0 ∧ l'.length = l.length ∧ (∀ x, x ≠ .n → km l' x = km l x ∧ kd l' x = kd l x) ∧
      (∀ p q, wG p q l' = wG p q l) ∧ TT cm wd A M C l ≤ TT cm wd A M C l' := by
  induction k with
  | zero => exact fun l h _ _ _ => ⟨l, h, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, Nat.le_refl _⟩
  | succ k ih =>
    intro l hd hf h1 h2
    obtain ⟨x, hx, qx⟩ := exists_countP (l := l) (q := fun x => decide (x.1 ≠ .n) && decide (x.2 ≠ .n)) (by unfold dbl at hd; omega)
    obtain ⟨y, hy, qy⟩ := exists_countP (l := l) (q := fun x => decide (x.1 = .n) && decide (x.2 = .n)) (by unfold fre at hf; omega)
    obtain ⟨f, g⟩ := x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at qx qy
    have hy0 : y = (.n, .n) := Prod.ext qy.1 qy.2
    subst hy0
    have hne : ((.n, .n) : Fl × Fl) ≠ (f, g) := fun h => qx.1 (congrArg Prod.fst h).symm
    have p1 := List.perm_cons_erase hx
    have p2 := List.perm_cons_erase ((List.mem_erase_of_ne hne).2 hy)
    generalize ((l.erase (f, g)).erase (.n, .n)) = r at p2
    have hp : l.Perm ((f, g) :: (.n, .n) :: r) := p1.trans (p2.cons _)
    have d1 : dbl l = dbl r + 1 := by
      unfold dbl; rw [hp.countP_eq, List.countP_cons, List.countP_cons]; simp [qx]
    have d2 : fre l = fre r + 1 := by
      unfold fre; rw [hp.countP_eq, List.countP_cons, List.countP_cons]; simp [qx]
    have d3 : dbl ((f, .n) :: (.n, g) :: r) = dbl r := by
      unfold dbl; rw [List.countP_cons, List.countP_cons]; simp
    have d4 : fre r ≤ fre ((f, .n) :: (.n, g) :: r) := by
      unfold fre; rw [List.countP_cons, List.countP_cons]; omega
    have km1 : ∀ z, z ≠ .n → km ((f, .n) :: (.n, g) :: r) z = km l z := by
      intro z hz; rw [km_perm hp, km_cons, km_cons, km_cons, km_cons]
    have kd1 : ∀ z, z ≠ .n → kd ((f, .n) :: (.n, g) :: r) z = kd l z := by
      intro z hz; rw [kd_perm hp, kd_cons, kd_cons, kd_cons, kd_cons, bump_comm]
    have L1 : Lim (km ((f, .n) :: (.n, g) :: r)) := by
      unfold Lim; rw [km1 _ (by decide), km1 _ (by decide), km1 _ (by decide)]; exact h1
    have L2 : Lim (kd ((f, .n) :: (.n, g) :: r)) := by
      unfold Lim; rw [kd1 _ (by decide), kd1 _ (by decide), kd1 _ (by decide)]; exact h2
    obtain ⟨l', e1, e2, e3, e4, e5⟩ := ih ((f, .n) :: (.n, g) :: r) (by omega) (by omega) L1 L2
    refine ⟨l', e1, ?_, ?_, ?_, ?_⟩
    · rw [e2, hp.length_eq]; rfl
    · intro z hz; rw [← km1 z hz, ← kd1 z hz]; exact e3 z hz
    · intro p q
      rw [e4, wG_perm p q hp]
      unfold wG
      simp only [List.map_cons, List.prod_cons]
      ac_rfl
    · refine Nat.le_trans ?_ e5
      rw [TT_perm cm wd A M C hp]
      exact TT_exch' hT hA hM f g qx.1 qx.2 r (km_perm hp ▸ h1) (kd_perm hp ▸ h2)

/-- Numbers of the classes. -/
def tr3 (κ : Fl → Nat) : Nat × Nat × Nat := (κ .o, κ .g, κ .h)

theorem wG_canon (p q : Fl → Nat) (i j : Nat × Nat × Nat) (F : Nat) :
    wG p q (canon i j F) = (p .n * q .o) ^ i.1 * ((p .n * q .g) ^ i.2.1 * ((p .n * q .h) ^ i.2.2 *
      ((p .o * q .n) ^ j.1 * ((p .g * q .n) ^ j.2.1 * ((p .h * q .n) ^ j.2.2 * (p .n * q .n) ^ F))))) := by
  unfold wG canon
  simp only [List.map_append, List.prod_append, List.map_replicate, prod_replicate', List.map_nil, List.prod_nil, Nat.mul_one]

/-- Shapes with at most as many doubly classified officers as free ones: the normal form. -/
theorem TT_norm {cm wd : (Fl → Nat) → Nat → Nat} (hT : Tp cm wd) {A M C : Nat} (hA : A ≤ 8) (hM : M ≤ 8) (l : List (Fl × Fl))
    (hg : dbl l ≤ fre l) (h1 : Lim (km l)) (h2 : Lim (kd l)) :
    ∃ F, sz3 (tr3 (kd l)) + sz3 (tr3 (km l)) + F = l.length ∧
      (∀ p q, wG p q (canon (tr3 (kd l)) (tr3 (km l)) F) = wG p q l) ∧
      TT cm wd A M C l ≤ TT cm wd A M C (canon (tr3 (kd l)) (tr3 (km l)) F) := by
  obtain ⟨l', e1, e2, e3, e4, e5⟩ := undouble' hT (C := C) hA hM _ l rfl hg h1 h2
  have hp := canon_perm e1
  rw [(e3 .o (by decide)).1, (e3 .g (by decide)).1, (e3 .h (by decide)).1, (e3 .o (by decide)).2, (e3 .g (by decide)).2,
    (e3 .h (by decide)).2] at hp
  refine ⟨fre l', ?_, fun p q => (wG_perm p q hp).symm.trans (e4 p q), ?_⟩
  · have := hp.length_eq
    rw [e2] at this
    rw [this]; unfold canon sz3 tr3
    simp only [List.length_append, List.length_replicate, List.length_nil]; omega
  · refine Nat.le_trans e5 (Nat.le_of_eq ?_)
    exact TT_perm cm wd A M C hp

end Chess.R5.T.Typ
