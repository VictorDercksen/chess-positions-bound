import ChessBound.CountMask
import ChessBound.CountShape
import ChessBound.CountFast
/-!
# Packed evaluation of the shape sums
-/

namespace Chess.Count

set_option exponentiation.threshold 100000

/-! ## Layout -/

/-- Base of the packed polynomials. -/
def BW : Nat := 2 ^ 160

/-- Position of a statistic in the packed number. -/
def ix (s : Stat) : Nat := ((s.w * 15 + s.b) * 12 + s.m) * 39 + s.k

/-- Statistics that can still lead to a valid board. -/
def okT (s : Stat) : Bool :=
  decide (s.w ≤ 8) && decide (s.b ≤ 8) && decide (s.m ≤ 8) && decide (s.k ≤ 30)

def keep (j : Nat) : Bool :=
  decide (j / 7020 ≤ 8) && decide (j / 468 % 15 ≤ 8) && decide (j / 39 % 12 ≤ 8) &&
    decide (j % 39 ≤ 30)

theorem ix_add (s t : Stat) : ix (s.add t) = ix s + ix t := by
  simp only [ix, Stat.add]; omega

theorem add_x (s t : Stat) : (s.add t).x = s.x + t.x := rfl

/-- Statistics that fit the layout. -/
def lo (s : Stat) : Prop := s.b < 15 ∧ s.m < 12 ∧ s.k < 39

theorem keep_ix (s : Stat) (h : lo s) : keep (ix s) = okT s := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : ix s / 7020 = s.w := by unfold ix; omega
  have e2 : ix s / 468 % 15 = s.b := by unfold ix; omega
  have e3 : ix s / 39 % 12 = s.m := by unfold ix; omega
  have e4 : ix s % 39 = s.k := by unfold ix; omega
  unfold keep okT; rw [e1, e2, e3, e4]

/-- The mask of the statistics satisfying `okT`. -/
def MM : Nat :=
  S (List.range 9) fun w => S (List.range 9) fun b => S (List.range 9) fun m =>
    (BW ^ 31 - 1) * BW ^ (((w * 15 + b) * 12 + m) * 39)

theorem geom_sum (B n : Nat) (hB : 1 ≤ B) : S (List.range n) (fun k => (B - 1) * B ^ k) = B ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : B ^ (n + 1) = B * B ^ n := Nat.pow_succ'
    rw [S_range_succ, ih, e, Nat.sub_mul, Nat.one_mul]
    have h1 : 1 ≤ B ^ n := Nat.pow_pos hB
    have h2 : 1 * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ hB
    omega

theorem S_ite_lt (M n : Nat) (h : n ≤ M) (f : Nat → Nat) (c : Nat → Bool)
    (hc : ∀ i, c i = decide (i < n)) :
    S (List.range M) (fun i => if c i then f i else 0) = S (List.range n) f := by
  rw [← S_ite_range M n h f]
  apply S_congr; intro i _; simp [hc]

theorem MM_eq : MM = maskS 160 63180 keep := by
  unfold maskS MM
  rw [show 63180 = 7020 * 9 from rfl, S_range_mul]
  apply S_congr; intro w hw
  rw [List.mem_range] at hw
  rw [show 7020 = 468 * 15 from rfl, S_range_mul]
  rw [← S_ite_range 15 9 (by omega)]
  apply S_congr; intro b hb
  rw [List.mem_range] at hb
  rw [show 468 = 39 * 12 from rfl, S_range_mul]
  by_cases hb9 : b < 9
  · rw [ite_eq_left hb9, ← S_ite_range 12 9 (by omega)]
    apply S_congr; intro m hm
    rw [List.mem_range] at hm
    by_cases hm9 : m < 9
    · rw [ite_eq_left hm9, ← geom_sum BW 31 (by decide), ← S_mul_right,
        ← S_ite_range 39 31 (by omega)]
      apply S_congr; intro k hk
      rw [List.mem_range] at hk
      have e : keep (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) = decide (k < 31) := by
        have e1 : (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) / 7020 = w := by omega
        have e2 : (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) / 468 % 15 = b := by omega
        have e3 : (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) / 39 % 12 = m := by omega
        have e4 : (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) % 39 = k := by omega
        unfold keep; rw [e1, e2, e3, e4]
        simp only [show w ≤ 8 by omega, show b ≤ 8 by omega, show m ≤ 8 by omega, decide_true,
          Bool.true_and]
        congr 1; simp only [eq_iff_iff]; omega
      rw [e]
      by_cases hk31 : k < 31
      · simp only [hk31, decide_true, ite_true]
        change (BW - 1) * BW ^ k * BW ^ _ = (BW - 1) * BW ^ _
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      · simp [hk31]
    · rw [ite_eq_right hm9]
      symm; apply S_eq_zero; intro k hk
      rw [List.mem_range] at hk
      have e : keep (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) = false := by
        have e3 : (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) / 39 % 12 = m := by omega
        unfold keep; rw [e3]; simp [show ¬ m ≤ 8 by omega]
      simp [e]
  · rw [ite_eq_right hb9]
    symm; apply S_eq_zero; intro m hm; apply S_eq_zero; intro k hk
    rw [List.mem_range] at hm hk
    have e : keep (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) = false := by
      have e2 : (39 * 12 * 15 * w + (39 * 12 * b + (39 * m + k))) / 468 % 15 = b := by omega
      unfold keep; rw [e2]; simp [show ¬ b ≤ 8 by omega]
    simp [e]

theorem ev_congr {P : FP} {φ ψ : Stat → Nat} (h : ∀ t ∈ P, φ t.1 = ψ t.1) : ev P φ = ev P ψ :=
  S_congr fun t ht => congrArg (t.2 * ·) (h t ht)

/-- `MM` computed with few large intermediate results. -/
def MF : Nat :=
  S (List.range 9) fun w => (S (List.range 9) fun b => (S (List.range 9) fun m =>
    (2 ^ 4960 - 1) <<< (6240 * m)) <<< (74880 * b)) <<< (1123200 * w)

theorem MF_eq : MF = MM := by
  unfold MF MM
  simp only [Nat.shiftLeft_eq, ← S_mul_right]
  apply S_congr; intro w _; apply S_congr; intro b _; apply S_congr; intro m _
  have h1 : BW ^ 31 = 2 ^ 4960 := by unfold BW; rw [← Nat.pow_mul]
  have h2 : BW ^ (((w * 15 + b) * 12 + m) * 39) =
      2 ^ (6240 * m) * 2 ^ (74880 * b) * 2 ^ (1123200 * w) := by
    unfold BW; rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [h1, h2]; ac_rfl

/-! ## Packed representations -/

/-- Packed parts without and with the enemy king, and a bound for the total weight. -/
structure P3 where
  (t0 t1 t : Nat)

/-- Packed part with `x` enemy kings. -/
def px (x : Nat) (P : FP) : Nat := ev P fun s => if okT s = true ∧ s.x = x then BW ^ ix s else 0
def tx (P : FP) : Nat := ev P fun s => if okT s = true ∧ s.x ≤ 1 then 1 else 0

/-- `p` represents `P`, provided that no overflow is recorded in `p.t`. -/
def Rep (P : FP) (p : P3) : Prop :=
  p.t < BW - 1 → p.t0 = px 0 P ∧ p.t1 = px 1 P ∧ tx P ≤ p.t

def P3.zero : P3 := ⟨0, 0, 0⟩
def P3.add (p q : P3) : P3 := ⟨p.t0 + q.t0, p.t1 + q.t1, p.t + q.t⟩
def P3.scale (c : Nat) (p : P3) : P3 := ⟨c * p.t0, c * p.t1, c * p.t⟩

theorem Rep.nil : Rep [] .zero := fun _ => ⟨rfl, rfl, Nat.le_refl _⟩

theorem Rep.append {P Q : FP} {p q : P3} (hP : Rep P p) (hQ : Rep Q q) : Rep (P ++ Q) (p.add q) := by
  intro h
  simp only [P3.add] at h ⊢
  obtain ⟨a1, a2, a3⟩ := hP (by omega)
  obtain ⟨b1, b2, b3⟩ := hQ (by omega)
  simp only [px, tx, ev_append] at *
  refine ⟨by omega, by omega, by omega⟩

theorem Rep.scale {P : FP} {p : P3} (c : Nat) (hc : 1 ≤ c) (hP : Rep P p) :
    Rep (scale c P) (p.scale c) := by
  intro h
  simp only [P3.scale] at h ⊢
  obtain ⟨a1, a2, a3⟩ := hP (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hc) h)
  simp only [px, tx, ev_scale] at *
  exact ⟨by rw [a1], by rw [a2], Nat.mul_le_mul_left _ a3⟩

def sumP {α : Type} (l : List α) (f : α → P3) : P3 := l.foldr (fun a p => (f a).add p) .zero

theorem Rep.sum {α : Type} (l : List α) (P : α → FP) (f : α → P3) (h : ∀ a ∈ l, Rep (P a) (f a)) :
    Rep (l.flatMap P) (sumP l f) := by
  induction l with
  | nil => exact Rep.nil
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

/-! ## Columns -/

/-- Statistics of one file. -/
def colOK (s : Stat) : Prop := s.w + s.b ≤ 6 ∧ s.m ≤ 3 ∧ s.k ≤ 8

/-- Representation of a file polynomial (no truncation). -/
structure RepC (C : FP) (c : P3) : Prop where
  ok : ∀ t ∈ C, t.2 = 0 ∨ colOK t.1
  c0 : c.t0 = ev C fun s => if s.x = 0 then BW ^ ix s else 0
  c1 : c.t1 = ev C fun s => if s.x = 1 then BW ^ ix s else 0
  tot : ev C (fun _ => 1) ≤ c.t

theorem RepC.nil : RepC [] .zero := ⟨by simp, rfl, rfl, Nat.le_refl _⟩

theorem RepC.append {C D : FP} {c d : P3} (hC : RepC C c) (hD : RepC D d) :
    RepC (C ++ D) (c.add d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact hC.ok t h
    · exact hD.ok t h
  · simp only [P3.add, ev_append, hC.c0, hD.c0]
  · simp only [P3.add, ev_append, hC.c1, hD.c1]
  · simp only [P3.add, ev_append]; exact Nat.add_le_add hC.tot hD.tot

theorem RepC.scale {C : FP} {c : P3} (n : Nat) (hC : RepC C c) :
    RepC (Count.scale n C) (c.scale n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    rcases hC.ok u hu with h | h
    · left; simp [h]
    · right; exact h
  · simp only [P3.scale, ev_scale, hC.c0]
  · simp only [P3.scale, ev_scale, hC.c1]
  · simp only [P3.scale, ev_scale]; exact Nat.mul_le_mul_left _ hC.tot

theorem RepC.sum {α : Type} (l : List α) (P : α → FP) (f : α → P3) (h : ∀ a ∈ l, RepC (P a) (f a)) :
    RepC (l.flatMap P) (sumP l f) := by
  induction l with
  | nil => exact RepC.nil
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

/-! ## Products with truncation -/

/-- Product before truncation. -/
def mul3 (c p : P3) : P3 :=
  ⟨c.t0 * p.t0, c.t0 * p.t1 + c.t1 * p.t0, (c.t + 1) * p.t⟩

/-- `mul3`, skipping vanishing factors. -/
def mulZ (c p : P3) : P3 := if p.t = 0 then .zero else mul3 c p

/-- Truncate, and read the new total weight modulo `BW - 1`. -/
def fin3 (p : P3) : P3 :=
  if p.t < BW - 1 then
    ⟨p.t0 &&& MF, p.t1 &&& MF, (p.t0 &&& MF) % (BW - 1) + (p.t1 &&& MF) % (BW - 1)⟩
  else ⟨0, 0, BW⟩

/-- Untruncated representation. -/
def RepU (Q : FP) (p : P3) : Prop :=
  p.t < BW - 1 → (∀ t ∈ Q, t.2 = 0 ∨ lo t.1) ∧
    p.t0 = ev Q (fun s => if s.x = 0 then BW ^ ix s else 0) ∧
    p.t1 = ev Q (fun s => if s.x = 1 then BW ^ ix s else 0) ∧ ev Q (fun _ => 1) ≤ p.t

theorem RepU.append {C D : FP} {c d : P3} (hC : RepU C c) (hD : RepU D d) :
    RepU (C ++ D) (c.add d) := by
  intro h
  simp only [P3.add] at h ⊢
  obtain ⟨a1, a2, a3, a4⟩ := hC (by omega)
  obtain ⟨b1, b2, b3, b4⟩ := hD (by omega)
  simp only [ev_append]
  refine ⟨?_, by omega, by omega, by omega⟩
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact a1 t h
  · exact b1 t h

theorem RepU.sum {α : Type} (l : List α) (P : α → FP) (f : α → P3) (h : ∀ a ∈ l, RepU (P a) (f a)) :
    RepU (l.flatMap P) (sumP l f) := by
  induction l with
  | nil => intro _; exact ⟨by simp, rfl, rfl, Nat.le_refl _⟩
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

/-- The part of a polynomial that is kept. -/
def cut (P : FP) : FP := P.filter fun t => okT t.1 && decide (t.1.x ≤ 1)

theorem ev_filter (P : FP) (q : Stat × Nat → Bool) (φ : Stat → Nat) :
    ev (P.filter q) φ = S P fun t => if q t then t.2 * φ t.1 else 0 := by
  unfold ev
  induction P with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a = true
    · simp [h, ih]
    · simp [h, ih]

theorem ev_cut (P : FP) (φ : Stat → Nat) :
    ev (cut P) φ = ev P fun s => if okT s = true ∧ s.x ≤ 1 then φ s else 0 := by
  unfold cut
  rw [ev_filter]
  apply S_congr; intro t _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split <;> simp

theorem mul_repU {C P : FP} {c p : P3} (hC : RepC C c) (hP : Rep P p) :
    RepU (mulF C (cut P)) (mul3 c p) := by
  intro h
  simp only [mul3] at h ⊢
  have hp : p.t < BW - 1 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) h
  obtain ⟨a1, a2, a3⟩ := hP hp
  have e0 : ∀ x, x ≤ 1 → px x P = ev (cut P) fun s => if s.x = x then BW ^ ix s else 0 := by
    intro x hx
    rw [ev_cut]; unfold px
    apply S_congr; intro t _
    refine congrArg (t.2 * ·) ?_
    show (if _ then _ else _) = if _ then (if _ then _ else _) else _
    by_cases h1 : okT t.1 = true ∧ t.1.x ≤ 1
    · rw [ite_eq_left h1]
      by_cases h2 : t.1.x = x
      · rw [ite_eq_left ⟨h1.1, h2⟩, ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_right]; rintro ⟨h2, h3⟩; exact h1 ⟨h2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [mulF, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨a, ha, b, hb, rfl⟩ := ht
    rcases hC.ok a ha with h1 | h1
    · left; simp [h1]
    · right
      have h2 := (List.mem_filter.1 hb).2
      simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨g1, g2, g3⟩ := h1
      simp only [lo, Stat.add]; omega
  · rw [hC.c0, a1, e0 0 (by omega), ev_mul]
    unfold ev
    rw [← S_mul_right]
    apply S_congr; intro s _
    rw [Nat.mul_assoc]; congr 1
    rw [← S_mul_left]
    apply S_congr; intro t _
    simp only [ix_add, add_x]
    by_cases h1 : s.1.x = 0 <;> by_cases h2 : t.1.x = 0 <;>
      simp [h1, h2, Nat.pow_add, Nat.mul_left_comm]
  · rw [hC.c0, hC.c1, a1, a2, e0 0 (by omega), e0 1 (by omega), ev_mul]
    unfold ev
    rw [← S_mul_right, ← S_mul_right, ← S_add]
    apply S_congr; intro s _
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]; congr 1
    rw [← S_mul_left, ← S_mul_left, ← S_add]
    apply S_congr; intro t _
    simp only [ix_add, add_x]
    rcases Nat.lt_trichotomy (s.1.x + t.1.x) 1 with h1 | h1 | h1
    · have : s.1.x = 0 := by omega
      have : t.1.x = 0 := by omega
      simp [*]
    · by_cases h2 : s.1.x = 0
      · have : t.1.x = 1 := by omega
        simp [*, Nat.pow_add, Nat.mul_left_comm]
      · have : s.1.x = 1 := by omega
        have : t.1.x = 0 := by omega
        simp [*, Nat.pow_add, Nat.mul_left_comm]
    · rw [ite_eq_right (show ¬ s.1.x + t.1.x = 1 by omega)]
      by_cases h2 : s.1.x = 0
      · have h3 : ¬ t.1.x = 1 := by omega
        simp [h2, h3]
      · by_cases h3 : s.1.x = 1
        · have h4 : ¬ t.1.x = 0 := by omega
          simp [h3, h4]
        · simp [h2, h3]
  · rw [ev_mul]
    have : tx P = ev P fun s => if okT s = true ∧ s.x ≤ 1 then 1 else 0 := rfl
    have h1 : ev C (fun _ => ev P fun s => if okT s = true ∧ s.x ≤ 1 then 1 else 0) =
        ev C (fun _ => 1) * tx P := by
      rw [this]; unfold ev; rw [← S_mul_right]; apply S_congr; intro _ _; rw [Nat.mul_one]
    refine Nat.le_trans (Nat.le_of_eq ((ev_congr fun s _ => ev_cut P _).trans h1)) ?_
    exact Nat.mul_le_mul (Nat.le_succ_of_le hC.tot) a3

theorem mulZ_repU {C P : FP} {c p : P3} (hC : RepC C c) (hP : Rep P p) :
    RepU (mulF C (cut P)) (mulZ c p) := by
  unfold mulZ
  by_cases h : p.t = 0
  · rw [ite_eq_left h]
    obtain ⟨a1, a2, a3⟩ := hP (by rw [h]; decide)
    rw [h] at a3
    have h0 : ∀ x, x ≤ 1 → px x P = 0 := by
      intro x hx
      unfold px ev
      apply S_eq_zero; intro t ht
      have h1 : t.2 * (if okT t.1 = true ∧ t.1.x ≤ 1 then 1 else 0) ≤ tx P :=
        S_le_of_mem ht (fun t => t.2 * if okT t.1 = true ∧ t.1.x ≤ 1 then 1 else 0)
      by_cases h2 : okT t.1 = true ∧ t.1.x = x
      · rw [ite_eq_left ⟨h2.1, by omega⟩] at h1
        have : t.2 = 0 := by omega
        rw [this, Nat.zero_mul]
      · simp [h2]
    have e : mul3 c p = .zero := by
      unfold mul3 P3.zero
      rw [a1, a2, h0 0 (by omega), h0 1 (by omega), h]
      simp
    rw [← e]; exact mul_repU hC hP
  · rw [ite_eq_right h]; exact mul_repU hC hP

theorem okT_add {s t : Stat} (h : okT (s.add t) = true) : okT t = true := by
  unfold okT at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq] at h ⊢
  have e1 : (s.add t).w = s.w + t.w := rfl
  have e2 : (s.add t).b = s.b + t.b := rfl
  have e3 : (s.add t).m = s.m + t.m := rfl
  have e4 : (s.add t).k = s.k + t.k := rfl
  omega

theorem px_eq_cut {α : Type} (l : List α) (C P : α → FP) (x : Nat) (hx : x ≤ 1) :
    px x (l.flatMap fun a => mulF (C a) (P a)) = px x (l.flatMap fun a => mulF (C a) (cut (P a))) := by
  unfold px
  rw [ev_flatMap, ev_flatMap]
  apply S_congr; intro a _
  rw [ev_mul, ev_mul]
  apply ev_congr; intro s _
  rw [ev_cut]
  apply ev_congr; intro t _
  by_cases h : okT t.1 = true ∧ t.1.x ≤ 1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2⟩
    have h3 : s.1.x + t.1.x ≤ 1 := by first | exact h2 | exact Nat.le_trans (Nat.le_of_eq h2) hx
    exact h ⟨okT_add h1, by omega⟩

theorem tx_eq_cut {α : Type} (l : List α) (C P : α → FP) :
    tx (l.flatMap fun a => mulF (C a) (P a)) = tx (l.flatMap fun a => mulF (C a) (cut (P a))) := by
  unfold tx
  rw [ev_flatMap, ev_flatMap]
  apply S_congr; intro a _
  rw [ev_mul, ev_mul]
  apply ev_congr; intro s _
  rw [ev_cut]
  apply ev_congr; intro t _
  by_cases h : okT t.1 = true ∧ t.1.x ≤ 1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2⟩
    have h3 : s.1.x + t.1.x ≤ 1 := by first | exact h2 | exact Nat.le_trans (Nat.le_of_eq h2) hx
    exact h ⟨okT_add h1, by omega⟩

theorem fin_rep {Q : FP} {p : P3} (hQ : RepU Q p) : 
    (fin3 p).t < BW - 1 → (fin3 p).t0 = px 0 Q ∧ (fin3 p).t1 = px 1 Q ∧ tx Q ≤ (fin3 p).t := by
  unfold fin3
  rw [MF_eq]
  by_cases h : p.t < BW - 1
  · rw [ite_eq_left h]
    intro _
    obtain ⟨h1, h2, h3, h4⟩ := hQ h
    have key : ∀ x, ev Q (fun s => if s.x = x then BW ^ ix s else 0) &&& MM = px x Q := by
      intro x
      have e1 : ev Q (fun s => if s.x = x then BW ^ ix s else 0) =
          S Q (fun t => (if t.1.x = x then t.2 else 0) * (2 ^ 160) ^ ix t.1) := by
        apply S_congr; intro t _; show _ * (if _ then (2 ^ 160) ^ _ else _) = _; split <;> simp
      rw [e1, MM_eq, land_mask Q (fun t => if t.1.x = x then t.2 else 0) (fun t => ix t.1) 160 63180
        keep (by decide) ?_ ?_]
      · unfold px
        apply S_congr; intro t ht
        rcases h1 t ht with h5 | h5
        · simp [h5]
        · rw [keep_ix t.1 h5]
          by_cases h6 : okT t.1 = true <;> by_cases h7 : t.1.x = x <;> simp [h6, h7, BW]
      · have : S Q (fun t => if t.1.x = x then t.2 else 0) ≤ ev Q (fun _ => 1) := by
          apply S_mono; intro t _; simp only [Nat.mul_one]; split <;> omega
        have h8 : BW - 1 < 2 ^ 160 := by decide
        omega
      · intro j hj
        unfold keep
        rw [show decide (j / 7020 ≤ 8) = false by rw [decide_eq_false_iff_not]; omega]; rfl
    have tot : ∀ x, px x Q % (BW - 1) = ev Q fun s => if okT s = true ∧ s.x = x then 1 else 0 := by
      intro x
      have e1 : px x Q = S Q (fun t => (if okT t.1 = true ∧ t.1.x = x then t.2 else 0) * BW ^ ix t.1) := by
        apply S_congr; intro t _
        by_cases h5 : okT t.1 = true ∧ t.1.x = x <;> simp [h5]
      rw [e1, S_mod_pred _ _ _ _ (by decide)]
      · apply S_congr; intro t _
        by_cases h5 : okT t.1 = true ∧ t.1.x = x <;> simp [h5]
      · refine Nat.lt_of_le_of_lt (S_mono (g := fun t => t.2 * 1) fun t _ => ?_) (Nat.lt_of_le_of_lt h4 h)
        split <;> omega
    simp only [h2, h3, key, tot]
    refine ⟨trivial, trivial, ?_⟩
    unfold tx
    simp only [ev, ← S_add]
    apply S_mono; intro t _
    by_cases h5 : okT t.1 = true
    · rcases Nat.lt_trichotomy t.1.x 1 with h6 | h6 | h6
      · have : t.1.x = 0 := by omega
        simp [h5, this]
      · simp [h5, h6]
      · have : ¬ t.1.x ≤ 1 := by omega
        simp [this]
    · simp [h5]
  · rw [ite_eq_right h]
    intro h1
    have h2 : BW < BW - 1 := h1
    omega

/-- One step of the dynamic programme. -/
theorem step_rep {α : Type} (l : List α) (C P : α → FP) (c p : α → P3)
    (hC : ∀ a ∈ l, RepC (C a) (c a)) (hP : ∀ a ∈ l, Rep (P a) (p a)) :
    Rep (l.flatMap fun a => mulF (C a) (P a)) (fin3 (sumP l fun a => mulZ (c a) (p a))) := by
  intro h
  rw [px_eq_cut l C P 0 (by omega), px_eq_cut l C P 1 (by omega), tx_eq_cut l C P]
  exact fin_rep (RepU.sum l _ _ fun a ha => mulZ_repU (hC a ha) (hP a ha)) h

end Chess.Count
