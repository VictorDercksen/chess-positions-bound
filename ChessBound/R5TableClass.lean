import ChessBound.R5TableSplit
/-!
# Table of constants, part 2: bounds by classes, and officers with two classes

`Tb cm wd` says that `cm` and `wd` bound the letters of one side in terms of the numbers of men per class only. `TT` is the bound
for `NN` that follows. An officer with a class at both kings can be exchanged for two officers with one class each, if there is
an officer without a class. What remains is a sum with binomial coefficients.
-/

namespace Chess.R5.T
open Count
set_option linter.constructorNameAsVariable false

/-- Numbers of men per class at `D`'s king and at `M`'s king. -/
def kd (l : List (Fl × Fl)) : Fl → Nat := fun x => l.countP fun y => decide (y.2 = x)
def km (l : List (Fl × Fl)) : Fl → Nat := fun x => l.countP fun y => decide (y.1 = x)

def bump (x : Fl) (κ : Fl → Nat) : Fl → Nat := fun y => κ y + if x = y then 1 else 0

def Lim (κ : Fl → Nat) : Prop := κ .o ≤ 4 ∧ κ .g ≤ 4 ∧ κ .h ≤ 8

theorem kd_cons (x : Fl × Fl) (l : List (Fl × Fl)) : kd (x :: l) = bump x.2 (kd l) := by
  funext y; simp [kd, bump, List.countP_cons]
theorem km_cons (x : Fl × Fl) (l : List (Fl × Fl)) : km (x :: l) = bump x.1 (km l) := by
  funext y; simp [km, bump, List.countP_cons]
theorem kd_perm {l l' : List (Fl × Fl)} (h : l.Perm l') : kd l = kd l' := by funext y; exact h.countP_eq _
theorem km_perm {l l' : List (Fl × Fl)} (h : l.Perm l') : km l = km l' := by funext y; exact h.countP_eq _

theorem bump_comm (x y : Fl) (κ : Fl → Nat) : bump x (bump y κ) = bump y (bump x κ) := by
  funext z; simp only [bump]; omega

theorem Lim.mono {κ κ' : Fl → Nat} (h : Lim κ) (h' : ∀ x, κ' x ≤ κ x) : Lim κ' :=
  ⟨Nat.le_trans (h' _) h.1, Nat.le_trans (h' _) h.2.1, Nat.le_trans (h' _) h.2.2⟩

/-- Classes of an officer. -/
def fl2 (x : Of) : Fl × Fl := (x.m, x.d)

/-- The geometry fixes the color of the squares of some classes: `c` at `M`'s king, `c'` at `D`'s king. -/
def ColM (c : Bool) (l : List Of) : Prop := ∀ x ∈ l, x.m = .h → x.dark = c
def ColD (c : Bool) (l : List Of) : Prop := ∀ x ∈ l, (x.d = .o → x.dark = c) ∧ (x.d = .h → x.dark = c) ∧ (x.d = .g → x.dark = !c)

/-- Bounds for the letters of one side. -/
structure Tb (cm wd : (Fl → Nat) → Nat → Nat) : Prop where
  M : ∀ X E c, E ≤ 8 → ColD c X → Lim (kd (X.map fl2)) → wm E X ≤ cm (kd (X.map fl2)) E
  D : ∀ Y E c, E ≤ 8 → ColM c Y → Lim (km (Y.map fl2)) → wdx E Y ≤ S (List.range (E + 1)) (wd (km (Y.map fl2)))
  mono : ∀ κ E, Lim κ → E < 8 → cm κ E ≤ cm κ (E + 1)
  p3 : ∀ κ x E, x ≠ .n → Lim (bump x κ) → E ≤ 8 → cm (bump x κ) E ≤ cm (bump .n κ) E
  p2 : ∀ κ x e, x ≠ .n → Lim (bump x κ) → e ≤ 8 → wd (bump x κ) e ≤ wd (bump .n κ) e

/-- The bound for `NN` by classes. -/
def TT (cm wd : (Fl → Nat) → Nat → Nat) (A M C : Nat) (l : List (Fl × Fl)) : Nat :=
  S (spl l) fun p => S (List.range (M + 1)) fun e => wd (km p.2) e * cm (kd p.1) (min A (C - e))

section
variable {cm wd : (Fl → Nat) → Nat → Nat} (hT : Tb cm wd)
include hT

theorem cm_mono {κ : Fl → Nat} (h : Lim κ) {x y : Nat} (hxy : x ≤ y) (hy : y ≤ 8) : cm κ x ≤ cm κ y := by
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega) (by omega)) (hT.mono κ (x + d) h (by omega))

theorem NN_le_TT (a b f : Nat) (l : List Of) (ha : a ≤ 8) (hb : b ≤ 8) {c c' : Bool} (h1 : ColM c l) (h2 : ColD c' l)
    (h3 : Lim (km (l.map fl2))) (h4 : Lim (kd (l.map fl2))) :
    NN a b f l ≤ if 2 * a + 2 * b + l.length ≤ 38 + f then
      TT cm wd (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + l.length))) (38 + f - (2 * a + 2 * b + l.length)) (l.map fl2)
      else 0 := by
  refine Nat.le_trans (NN_le a b f l ha hb) ?_
  split
  case isFalse => exact Nat.le_refl _
  generalize 38 + f - (2 * a + 2 * b + l.length) = C
  unfold TT
  rw [S_spl_map fl2 l fun X Y => S (List.range (min (8 - b) C + 1)) fun e => wd (km Y) e * cm (kd X) (min (8 - a) (C - e))]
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
  refine Nat.le_trans (S_mono fun v _ => ?_) (abel (pi (p.2.map fun _ => K4)) (fun v => noh (p.2.zip v))
    (fun v => ex1 (p.2.zip v)) (wd (km (p.2.map fl2))) (min (8 - b) C) (fun E hE => hT.D p.2 E c (by omega) (fun x hx => h1 x (hm.2 x hx)) l2)
    (fun e => cm (kd (p.1.map fl2)) (min (8 - a) (C - e))) fun e => cm_mono hT l1 (by omega) (by omega))
  split
  · exact hT.M p.1 _ c' (by omega) (fun x hx => h2 x (hm.1 x hx)) l1
  · exact Nat.le_refl _

omit hT in
theorem exch {w0 w1 a0 a1 : Nat} (h1 : w1 ≤ w0) (h2 : a1 ≤ a0) : w0 * a1 + w1 * a0 ≤ w0 * a0 + w1 * a1 := by
  obtain ⟨s, rfl⟩ : ∃ s, w0 = w1 + s := ⟨w0 - w1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, a0 = a1 + t := ⟨a0 - a1, by omega⟩
  simp only [Nat.add_mul, Nat.mul_add]; omega

/-- An officer with two classes and one without can be replaced by two with one class. -/
theorem TT_exch {A M C : Nat} (hA : A ≤ 8) (hM : M ≤ 8) (f g : Fl) (hf : f ≠ .n) (hg : g ≠ .n) (l : List (Fl × Fl))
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

theorem TT_perm (cm wd : (Fl → Nat) → Nat → Nat) (A M C : Nat) {l l' : List (Fl × Fl)} (h : l.Perm l') :
    TT cm wd A M C l = TT cm wd A M C l' :=
  S_spl_perm h (fun X Y => S (List.range (M + 1)) fun e => wd (km Y) e * cm (kd X) (min A (C - e)))
    fun X X' Y Y' h1 h2 => by simp only [kd_perm h1, km_perm h2]

/-! ## Removing double classes -/

def dbl (l : List (Fl × Fl)) : Nat := l.countP fun x => decide (x.1 ≠ .n) && decide (x.2 ≠ .n)
def fre (l : List (Fl × Fl)) : Nat := l.countP fun x => decide (x.1 = .n) && decide (x.2 = .n)

/-- Product of the weights. -/
def wt (l : List (Fl × Fl)) : Nat := (l.map fun x => W512 x.1 x.2).prod

theorem wt_perm {l l' : List (Fl × Fl)} (h : l.Perm l') : wt l = wt l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => unfold wt at ih ⊢; simp only [List.map_cons, List.prod_cons, ih]
  | swap x y l => unfold wt; simp only [List.map_cons, List.prod_cons]; ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

theorem W512_exch (f g : Fl) : W512 f g * W512 .n .n = W512 f .n * W512 .n g := by
  cases f <;> cases g <;> rfl

theorem exists_countP {l : List (Fl × Fl)} {q : Fl × Fl → Bool} (h : 0 < l.countP q) : ∃ x ∈ l, q x = true :=
  List.countP_pos_iff.1 h

theorem undouble {cm wd : (Fl → Nat) → Nat → Nat} (hT : Tb cm wd) {A M C : Nat} (hA : A ≤ 8) (hM : M ≤ 8) (k : Nat) :
    ∀ l : List (Fl × Fl), dbl l = k → k ≤ fre l → Lim (km l) → Lim (kd l) →
    ∃ l', dbl l' = 0 ∧ l'.length = l.length ∧ (∀ x, x ≠ .n → km l' x = km l x ∧ kd l' x = kd l x) ∧ wt l' = wt l ∧
      TT cm wd A M C l ≤ TT cm wd A M C l' := by
  induction k with
  | zero => exact fun l h _ _ _ => ⟨l, h, rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, Nat.le_refl _⟩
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
    · rw [e4, wt_perm hp]
      unfold wt
      simp only [List.map_cons, List.prod_cons]
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, W512_exch]
    · refine Nat.le_trans ?_ e5
      rw [TT_perm cm wd A M C hp]
      exact TT_exch hT hA hM f g qx.1 qx.2 r (km_perm hp ▸ h1) (kd_perm hp ▸ h2)

/-! ## The normal form -/

/-- `i` men with a class at `D`'s king, `j` with a class at `M`'s king, `F` without a class. -/
def canon (i j : Nat × Nat × Nat) (F : Nat) : List (Fl × Fl) :=
  List.replicate i.1 (.n, .o) ++ (List.replicate i.2.1 (.n, .g) ++ (List.replicate i.2.2 (.n, .h) ++
    (List.replicate j.1 (.o, .n) ++ (List.replicate j.2.1 (.g, .n) ++ (List.replicate j.2.2 (.h, .n) ++
      (List.replicate F (.n, .n) ++ []))))))

theorem canon_perm {l : List (Fl × Fl)} (h : dbl l = 0) :
    l.Perm (canon (kd l .o, kd l .g, kd l .h) (km l .o, km l .g, km l .h) (fre l)) := by
  have h0 : ∀ y ∈ l, y.1 = .n ∨ y.2 = .n := by
    intro y hy
    have := List.countP_eq_zero.1 h y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Classical.not_not] at this
    by_cases h1 : y.1 = .n
    · exact .inl h1
    · exact .inr (this h1)
  have c1 : ∀ x, x ≠ .n → kd l x = l.count (.n, x) := by
    intro x hx
    unfold kd List.count
    apply List.countP_congr; intro y hy
    have := h0 y hy
    simp only [decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h1; rcases this with h2 | h2
      · exact Prod.ext h2 h1
      · exact (hx (h1.symm.trans h2)).elim
    · intro h1; rw [h1]
  have c2 : ∀ x, x ≠ .n → km l x = l.count (x, .n) := by
    intro x hx
    unfold km List.count
    apply List.countP_congr; intro y hy
    have := h0 y hy
    simp only [decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h1; rcases this with h2 | h2
      · exact (hx (h1.symm.trans h2)).elim
      · exact Prod.ext h1 h2
    · intro h1; rw [h1]
  have c3 : fre l = l.count (.n, .n) := by
    unfold fre List.count
    apply List.countP_congr; intro y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  rw [List.perm_iff_count]
  intro x
  rw [c1 _ (by decide), c1 _ (by decide), c1 _ (by decide), c2 _ (by decide), c2 _ (by decide), c2 _ (by decide), c3]
  unfold canon
  simp only [List.count_append, List.count_replicate, List.count_nil]
  obtain ⟨x, y⟩ := x
  by_cases h1 : x = .n
  · subst h1; cases y <;> simp
  · by_cases h2 : y = .n
    · subst h2; cases x <;> simp at h1 ⊢
    · have : l.count (x, y) = 0 := by
        rw [List.count_eq_zero]; intro h3
        rcases h0 _ h3 with h4 | h4
        · exact h1 h4
        · exact h2 h4
      rw [this]
      cases x <;> cases y <;> simp at h1 h2 ⊢

theorem pascal (n : Nat) (φ : Nat → Nat) :
    S (List.range (n + 2)) (fun t => ch (n + 1) t * φ t) =
      S (List.range (n + 1)) fun t => ch n t * (φ (t + 1) + φ t) := by
  rw [← bin_eq, bin, bin_eq, bin_eq, ← S_add]
  apply S_congr; intro t _; rw [Nat.mul_add, Nat.add_comm]

theorem spl_rep {α : Type} (x : α) (n : Nat) (l : List α) (H : List α → List α → Nat) :
    S (spl (List.replicate n x ++ l)) (fun p => H p.1 p.2) =
      S (List.range (n + 1)) fun t => ch n t * S (spl l) fun p => H (List.replicate t x ++ p.1) (List.replicate (n - t) x ++ p.2) := by
  induction n generalizing H with
  | zero => simp [List.range_succ]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, S_spl_cons, ih fun X Y => H (x :: X) Y + H X (x :: Y),
      pascal n fun t => S (spl l) fun p => H (List.replicate t x ++ p.1) (List.replicate (n + 1 - t) x ++ p.2)]
    apply S_congr; intro t ht
    rw [List.mem_range] at ht
    rw [← S_add]; congr 1; apply S_congr; intro p _
    rw [show n + 1 - (t + 1) = n - t by omega, show n + 1 - t = (n - t) + 1 by omega, List.replicate_succ, List.replicate_succ]; rfl

theorem spl_rep' {α : Type} (x : α) (n : Nat) (l : List α) (H : List α → List α → Nat) :
    S (spl (List.replicate n x ++ l)) (fun p => H p.1 p.2) =
      S (List.range (n + 1)) fun t => ch n t * S (spl l) fun p => H (List.replicate (n - t) x ++ p.1) (List.replicate t x ++ p.2) := by
  induction n generalizing H with
  | zero => simp [List.range_succ]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, S_spl_cons, ih fun X Y => H (x :: X) Y + H X (x :: Y),
      pascal n fun t => S (spl l) fun p => H (List.replicate (n + 1 - t) x ++ p.1) (List.replicate t x ++ p.2)]
    apply S_congr; intro t ht
    rw [List.mem_range] at ht
    rw [← S_add]; congr 1; apply S_congr; intro p _
    rw [show n + 1 - (t + 1) = n - t by omega, show n + 1 - t = (n - t) + 1 by omega, List.replicate_succ, List.replicate_succ,
      Nat.add_comm]; rfl

/-- Parts of a class vector: number of ways, the part that is kept, number of the others. -/
def ent (i : Nat × Nat × Nat) : List (Nat × (Nat × Nat × Nat) × Nat) :=
  (List.range (i.1 + 1)).flatMap fun x => (List.range (i.2.1 + 1)).flatMap fun y => (List.range (i.2.2 + 1)).map fun z =>
    (ch i.1 x * (ch i.2.1 y * ch i.2.2 z), (x, y, z), (i.1 - x) + ((i.2.1 - y) + (i.2.2 - z)))

theorem S_ent (i : Nat × Nat × Nat) (φ : (Nat × Nat × Nat) → Nat → Nat) :
    S (ent i) (fun y => y.1 * φ y.2.1 y.2.2) =
      S (List.range (i.1 + 1)) fun x => ch i.1 x * S (List.range (i.2.1 + 1)) fun y => ch i.2.1 y *
        S (List.range (i.2.2 + 1)) fun z => ch i.2.2 z * φ (x, y, z) ((i.1 - x) + ((i.2.1 - y) + (i.2.2 - z))) := by
  unfold ent
  rw [S_flatMap]; apply S_congr; intro x _
  rw [S_flatMap, ← S_mul_left]; apply S_congr; intro y _
  rw [S_map, ← S_mul_left, ← S_mul_left]; apply S_congr; intro z _
  simp only [Nat.mul_assoc]

/-- Class numbers as a function. -/
def kf (i : Nat × Nat × Nat) (F : Nat) : Fl → Nat
  | .o => i.1 | .g => i.2.1 | .h => i.2.2 | .n => F

theorem TT_canon (cm wd : (Fl → Nat) → Nat → Nat) (A M C : Nat) (i j : Nat × Nat × Nat) (F : Nat) :
    TT cm wd A M C (canon i j F) =
      S (ent i) fun x => x.1 * S (ent j) fun y => y.1 * S (List.range (F + 1)) fun t => ch F t *
        S (List.range (M + 1)) fun e => wd (kf y.2.1 (x.2.2 + (F - t))) e * cm (kf x.2.1 (y.2.2 + t)) (min A (C - e)) := by
  let H : List (Fl × Fl) → List (Fl × Fl) → Nat := fun X Y =>
    S (List.range (M + 1)) fun e => wd (km Y) e * cm (kd X) (min A (C - e))
  show S (spl _) (fun p => H p.1 p.2) = _
  unfold canon
  rw [spl_rep]
  rw [S_ent i fun i' s => S (ent j) fun y => y.1 * S (List.range (F + 1)) fun t => ch F t *
        S (List.range (M + 1)) fun e => wd (kf y.2.1 (s + (F - t))) e * cm (kf i' (y.2.2 + t)) (min A (C - e))]
  apply S_congr; intro x1 _; congr 1
  rw [spl_rep _ _ _ fun X Y => H (_ ++ X) (_ ++ Y)]
  apply S_congr; intro x2 _; congr 1
  rw [spl_rep _ _ _ fun X Y => H (_ ++ (_ ++ X)) (_ ++ (_ ++ Y))]
  apply S_congr; intro x3 _; congr 1
  rw [S_ent j fun j' r => S (List.range (F + 1)) fun t => ch F t *
        S (List.range (M + 1)) fun e => wd (kf j' ((i.1 - x1) + ((i.2.1 - x2) + (i.2.2 - x3)) + (F - t))) e * cm (kf (x1, x2, x3) (r + t)) (min A (C - e))]
  rw [spl_rep' _ _ _ fun X Y => H (_ ++ (_ ++ (_ ++ X))) (_ ++ (_ ++ (_ ++ Y)))]
  apply S_congr; intro y1 _; congr 1
  rw [spl_rep' _ _ _ fun X Y => H (_ ++ (_ ++ (_ ++ (_ ++ X)))) (_ ++ (_ ++ (_ ++ (_ ++ Y))))]
  apply S_congr; intro y2 _; congr 1
  rw [spl_rep' _ _ _ fun X Y => H (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ X))))) (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ Y)))))]
  apply S_congr; intro y3 _; congr 1
  rw [spl_rep _ _ _ fun X Y => H (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ X)))))) (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ Y))))))]
  apply S_congr; intro t _; congr 1
  simp only [spl, S_cons, S_nil, Nat.add_zero, List.append_nil, H]
  apply S_congr; intro e _
  congr 2
  · funext x; cases x <;> simp [km, kf, List.countP_append, List.countP_replicate] <;> omega
  · congr 1
    funext x; cases x <;> simp [kd, kf, List.countP_append, List.countP_replicate] <;> omega

theorem prod_replicate' (n c : Nat) : (List.replicate n c).prod = c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.prod_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem wt_canon (i j : Nat × Nat × Nat) (F : Nat) :
    wt (canon i j F) = 464 ^ (i.1 + i.2.1) * 488 ^ i.2.2 * (384 ^ (j.1 + j.2.1) * 448 ^ j.2.2) * 512 ^ F := by
  unfold wt canon
  simp only [List.map_append, List.prod_append, List.map_replicate, prod_replicate', W512, List.map_nil, List.prod_nil, Nat.pow_add,
    Nat.mul_one]
  ac_rfl

/-- Summary: for good shapes `NN` is bounded by the sum for a normal form with the same class numbers, length and weight. -/
theorem NN_le_canon {cm wd : (Fl → Nat) → Nat → Nat} (hT : Tb cm wd) (a b f : Nat) (l : List Of) (ha : a ≤ 8) (hb : b ≤ 8)
    {c c' : Bool} (h1 : ColM c l) (h2 : ColD c' l) (h3 : Lim (km (l.map fl2))) (h4 : Lim (kd (l.map fl2)))
    (hg : dbl (l.map fl2) ≤ fre (l.map fl2)) :
    ∃ i j F, Lim (kf i F) ∧ Lim (kf j F) ∧ i.1 + i.2.1 + i.2.2 + (j.1 + j.2.1 + j.2.2) + F = l.length ∧
      wt (canon i j F) = wt (l.map fl2) ∧
      NN a b f l ≤ if 2 * a + 2 * b + l.length ≤ 38 + f then
        TT cm wd (8 - a) (min (8 - b) (38 + f - (2 * a + 2 * b + l.length))) (38 + f - (2 * a + 2 * b + l.length)) (canon i j F)
        else 0 := by
  obtain ⟨l', e1, e2, e3, e4, e5⟩ := undouble hT (A := 8 - a) (M := min (8 - b) (38 + f - (2 * a + 2 * b + l.length)))
    (C := 38 + f - (2 * a + 2 * b + l.length)) (by omega) (by omega) _ (l.map fl2) rfl hg h3 h4
  have hp := canon_perm e1
  refine ⟨_, _, _, ?_, ?_, ?_, (wt_perm hp).symm.trans e4, ?_⟩
  · exact ⟨by simp only [kf]; rw [(e3 .o (by decide)).2]; exact h4.1, by simp only [kf]; rw [(e3 .g (by decide)).2]; exact h4.2.1,
      by simp only [kf]; rw [(e3 .h (by decide)).2]; exact h4.2.2⟩
  · exact ⟨by simp only [kf]; rw [(e3 .o (by decide)).1]; exact h3.1, by simp only [kf]; rw [(e3 .g (by decide)).1]; exact h3.2.1,
      by simp only [kf]; rw [(e3 .h (by decide)).1]; exact h3.2.2⟩
  · have := hp.length_eq
    rw [e2, List.length_map] at this
    rw [this]; unfold canon
    simp only [List.length_append, List.length_replicate, List.length_nil]; omega
  · refine Nat.le_trans (NN_le_TT hT a b f l ha hb h1 h2 h3 h4) ?_
    split
    · rw [← TT_perm cm wd _ _ _ hp]; exact e5
    · exact Nat.le_refl _

end Chess.R5.T
