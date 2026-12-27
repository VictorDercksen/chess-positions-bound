import ChessBound.R5Const
/-!
# Assembling the evaluation of one pair of kings
-/

namespace Chess.R5
open Count

/-- A table of targets in fast form: `St F s V` is the vector before file `d`. -/
def StepT {n n' : Nat} (d a : Nat) (sp : Bool) (J u : Nat) (T T' : Tab) (rr : P Nat n) (rr' : P Nat n')
    (St : Cur a → Nat → P Nat n' → P Nat n) : Prop :=
  ∀ (k : Nat) (H : PS → Nat → Nat) (fl : Nat → Bool × List Cell) (V : P Nat n') (e : Nat) (M : Nat → Nat)
    (kg : Bool) (cs : List Cell) (F : Cur a) (s : Nat), d = 7 - k → (∀ π, π.dead → ∀ i, H π i = 0) →
    VecOK T' rr' V (VF H fl k) e → MaskOK M → fl d = (kg, cs) → AllEq a F (genL M sp kg cs J u) →
    (Nat.beq a (7 + if sp then (J + 1) * (u + 1) else 0) && (sp || plain cs) && Nat.ble (J + u) 5 &&
      fileOK kg cs J u && Nat.ble (fileGr kg cs + 1) (2 ^ s) && Nat.ble s 60) = true →
    VecOK T rr (St F s V) (VF H fl (k + 1)) (e * 2 ^ s)

theorem StepT.of {n n' : Nat} {d a : Nat} {sp : Bool} {J u m : Nat} {T T' : Tab} {rr : P Nat n} {rr' : P Nat n'}
    {St : Cur a → Nat → P Nat n' → P Nat n} {rows : P Row n} (h : TabOK d m T T' rows rr rr')
    (hS : ∀ F s V, St F s V = rows.map (leafF a F s sp J u V)) : StepT d a sp J u T T' rr rr' St := by
  intro k H fl V e M kg cs F s hd hH hV hM hf hF hc
  subst hd
  rw [hS]
  exact VecOK.fast hH h hV hM hf hF hc

/-- The value depends only on the files still to come. -/
theorem VF_congr (H : PS → Nat → Nat) (fl fl' : Nat → Bool × List Cell) (k : Nat)
    (h : ∀ d < k, fl (7 - d) = fl' (7 - d)) : VF H fl k = VF H fl' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext π i
    simp only [VF]
    rw [h k (by omega), ih fun d hd => h d (by omega)]

theorem VecOK.congr {n : Nat} {T : Tab} {rr : P Nat n} {V : P Nat n} {H : PS → Nat → Nat}
    {fl fl' : Nat → Bool × List Cell} {k e : Nat} (h : VecOK T rr V (VF H fl k) e)
    (hf : ((List.range k).all fun d => decide (fl (7 - d) = fl' (7 - d))) = true) :
    VecOK T rr V (VF H fl' k) e := by
  rwa [← VF_congr H fl fl' k fun d hd => of_decide_eq_true (List.all_eq_true.1 hf d (List.mem_range.2 hd))]

/-- Sum of the first eight digits. -/
def dsum (x : Nat) : Nat := S (List.range 8) fun i => dig W x i

theorem VecOK.fin {T : Tab} {rr : P Nat 0} {V : P Nat 0} {F : PS → Nat → Nat} {e v : Nat} (h : VecOK T rr V F e)
    {π : PS} (hπ : Ix T π 0) (hv : Nat.beq (dsum V) v = true) :
    S (List.range 8) (fun i => F π i) ≤ e * v := by
  obtain ⟨G, h1, h2⟩ := h
  rw [← Nat.eq_of_beq_eq_true hv]
  unfold dsum
  rw [← S_mul_left]
  apply S_mono; intro i _
  have := (h1 π 0 hπ).dg i
  rw [show dig W V i = G 0 i from this]
  exact h2 π 0 hπ i

/-! ## Comparison of vectors -/

def eqP : {n : Nat} → P Nat n → P Nat n → Bool
  | 0, a, b => Nat.beq a b
  | _ + 1, p, q => eqP p.1 q.1 && eqP p.2 q.2

theorem eqP_eq {n : Nat} {p q : P Nat n} (h : eqP p q = true) : p = q := by
  induction n with
  | zero => exact Nat.eq_of_beq_eq_true h
  | succ n ih =>
    simp only [eqP, Bool.and_eq_true] at h
    exact Prod.ext (ih h.1) (ih h.2)

theorem eqP_4 {n : Nat} {p q : P Nat (n + 2)} (h0 : eqP p.1.1 q.1.1 = true) (h1 : eqP p.1.2 q.1.2 = true)
    (h2 : eqP p.2.1 q.2.1 = true) (h3 : eqP p.2.2 q.2.2 = true) : p = q :=
  Prod.ext (Prod.ext (eqP_eq h0) (eqP_eq h1)) (Prod.ext (eqP_eq h2) (eqP_eq h3))

theorem P.map_join {α β : Type} (f : α → β) {n : Nat} {x : P β (n + 1)} {p : P α (n + 1)}
    (h1 : x.1 = P.map f p.1) (h2 : x.2 = P.map f p.2) : x = P.map f p := Prod.ext h1 h2

theorem eqP_join {n : Nat} {p q : P Nat (n + 1)} (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := Prod.ext h1 h2

/-! ## The vector at the end -/

/-- Packed values of a final state. -/
def packH (h : Nat → Nat → Nat → Nat → Nat) (π : PS) : Nat :=
  S (List.range 39) fun n => Nat.mul (Nat.mul (Hv h π (Nat.mul 8 n)) (rep 8)) (2 ^ (Nat.mul Rw n))

def chkTop {n : Nat} (h : Nat → Nat → Nat → Nat → Nat) (T : Tab) (rr V : P Nat n) (q f : Nat) : Bool :=
  (List.range 81).all fun x =>
    match look T ⟨x % 9, x / 9, f, q⟩ with
    | 0 => true
    | t + 1 => Nat.beq (V.get t) (packH h ⟨x % 9, x / 9, f, q⟩) && Nat.ble (rr.get t) 39 &&
      (List.range 39).all fun k => Nat.ble (Hv h ⟨x % 9, x / 9, f, q⟩ (8 * k)) (if k < rr.get t then 2 ^ Pb else 0)

theorem S_blocks (m : Nat) (f : Nat → Nat) :
    S (List.range (8 * m)) f = S (List.range m) fun n => S (List.range 8) fun j => f (8 * n + j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [S_range_succ, ← ih]
    have : ∀ k, S (List.range (8 * m + k)) f = S (List.range (8 * m)) f + S (List.range k) fun j => f (8 * m + j) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [← Nat.add_assoc, S_range_succ, S_range_succ, ih, Nat.add_assoc]
    exact this 8

theorem Hv_row (h : Nat → Nat → Nat → Nat → Nat) (π : PS) (i : Nat) : Hv h π i = Hv h π (8 * (i / 8)) := by
  unfold Hv; rw [Nat.mul_div_cancel_left _ (by decide)]

theorem packH_eq (h : Nat → Nat → Nat → Nat → Nat) (π : PS) :
    packH h π = S (List.range 312) fun i => Hv h π i * (2 ^ W) ^ i := by
  rw [show 312 = 8 * 39 from rfl, S_blocks]
  unfold packH
  apply S_congr; intro n _
  show Hv h π (8 * n) * rep 8 * 2 ^ (Rw * n) = _
  unfold rep
  rw [← S_mul_left, ← S_mul_right]
  apply S_congr; intro j hj
  have hj := List.mem_range.1 hj
  rw [Hv_row h π (8 * n + j), show (8 * n + j) / 8 = n by omega, Rw_eq, Nat.pow_add, ← Nat.pow_mul,
    ← Nat.pow_mul, ← Nat.mul_assoc W 8 n, Nat.one_mul]
  ac_rfl

theorem VecOK.top {n : Nat} {h : Nat → Nat → Nat → Nat → Nat} {T : Tab} {rr V : P Nat n}
    (hc : ∀ q < 64, ∀ f < 9, chkTop h T rr V q f = true) : VecOK T rr V (Hv h) 1 := by
  have key : ∀ π t, Ix T π t → V.get t = packH h π ∧ rr.get t ≤ 39 ∧
      ∀ i, Hv h π i ≤ (if i / 8 < rr.get t then 2 ^ Pb else 0) := by
    intro π t ht
    obtain ⟨h1, h2, h3, hq, h4⟩ := ht
    have h5 := List.all_eq_true.1 (hc π.q hq π.f (by omega)) (π.a + 9 * π.b) (List.mem_range.2 (by omega))
    have e : (⟨(π.a + 9 * π.b) % 9, (π.a + 9 * π.b) / 9, π.f, π.q⟩ : PS) = π := by
      cases π; simp only [PS.mk.injEq, and_true] at *; omega
    rw [e, h4] at h5
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h5
    refine ⟨Nat.eq_of_beq_eq_true h5.1.1, Nat.le_of_ble_eq_true h5.1.2, fun i => ?_⟩
    rw [Hv_row]
    by_cases hi : i / 8 < 39
    · exact Nat.le_of_ble_eq_true (h5.2 _ hi)
    · have : Hv h π (8 * (i / 8)) = 0 := by unfold Hv; exact ite_eq_right (by omega)
      rw [this]; exact Nat.zero_le _
  have hPW : (2 : Nat) ^ Pb < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by unfold Pb W; decide)
  refine ⟨fun t i => dig W (V.get t) i, fun π t ht => ?_, fun π t ht i => ?_⟩
  all_goals
    obtain ⟨h1, h2, h3⟩ := key π t ht
    have hd : Dg W (V.get t) (Hv h π) := by
      rw [h1, packH_eq]
      refine Dg.of_sum _ (fun i => Nat.lt_of_le_of_lt (h3 i) ?_) (fun i hi => ?_)
      · split
        · exact hPW
        · exact Nat.two_pow_pos _
      · have := h3 i
        rw [ite_eq_right (by omega)] at this
        omega
  · refine ⟨fun _ => rfl, fun i => ?_, fun i hi => ?_, h2⟩
    · show dig W (V.get t) i ≤ _
      rw [hd i]
      refine Nat.le_trans (h3 i) ?_
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    · show dig W (V.get t) i = 0
      rw [hd i]
      have := h3 i
      rw [ite_eq_right (by omega)] at this
      omega
  · show _ ≤ 1 * dig W (V.get t) i
    rw [Nat.one_mul, hd i]; exact Nat.le_refl _

/-! ## Masks -/

def MaskT (m0 m1 m2 m3 : Nat) (t : Nat) : Nat :=
  match t with | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3

theorem MaskOK.of {m0 m1 m2 m3 : Nat}
    (h : ((List.range 3).all fun t => Nat.beq (MaskT m0 m1 m2 m3 t) (S (List.range 320) fun j =>
      (if (cl t j && decide (j < 320)) = true then 2 ^ W - 1 else 0) * (2 ^ W) ^ j)) = true)
    (h3 : Nat.beq m3 (S (List.range 320) fun j =>
      (if (decide (j % 8 = 0) && decide (j < 320)) = true then 2 ^ W - 1 else 0) * (2 ^ W) ^ j) = true) :
    MaskOK (MaskT m0 m1 m2 m3) := by
  have hW := Nat.two_pow_pos W
  constructor
  · intro t ht
    rw [Nat.eq_of_beq_eq_true (List.all_eq_true.1 h t (List.mem_range.2 ht))]
    refine Dg.of_sum _ (fun i => ?_) (fun i hi => ?_)
    · split <;> omega
    · rw [ite_eq_right]; simp; omega
  · rw [show MaskT m0 m1 m2 m3 3 = m3 from rfl, Nat.eq_of_beq_eq_true h3]
    refine Dg.of_sum _ (fun i => ?_) (fun i hi => ?_)
    · split <;> omega
    · rw [ite_eq_right]; simp; omega

/-! ## Checks in portions -/

def allR (p : Nat → Bool) (a len : Nat) : Bool := (List.range len).all fun i => p (a + i)

theorem below_zero (p : Nat → Bool) : ∀ t < 0, p t = true := fun _ h => (Nat.not_lt_zero _ h).elim

theorem below_add {p : Nat → Bool} {a len : Nat} (h : ∀ t < a, p t = true) (h1 : allR p a len = true) :
    ∀ t < a + len, p t = true := by
  intro t ht
  by_cases h2 : t < a
  · exact h t h2
  · have := List.all_eq_true.1 h1 (t - a) (List.mem_range.2 (by omega))
    rwa [show a + (t - a) = t by omega] at this

theorem TabOK.of {n n' d m : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'}
    (h1 : ∀ q < 64, (List.range 9).all (fun f => chkQ d m T T' rows q f) = true)
    (h2 : ∀ t < m, szR rr' (rr.get t) (rows.get t) = true) : TabOK d m T T' rows rr rr' :=
  ⟨fun q hq f hf => List.all_eq_true.1 (h1 q hq) f (List.mem_range.2 hf), h2⟩

theorem VecOK.top' {n : Nat} {h : Nat → Nat → Nat → Nat → Nat} {T : Tab} {rr V : P Nat n}
    (hc : ∀ q < 64, (List.range 9).all (fun f => chkTop h T rr V q f) = true) : VecOK T rr V (Hv h) 1 :=
  VecOK.top fun q hq f hf => List.all_eq_true.1 (hc q hq) f (List.mem_range.2 hf)

end Chess.R5
