import ChessBound.R7Lump
/-!
# Packed values with digits of 200 bits

`R5Cell` with another width (the proofs are the same), the rounding of `R5Vec`, and the packed forms of the terms of a cell.
-/

namespace Chess.R7
open Count R5 R6

/-- Width of a digit. -/
@[irreducible] def W : Nat := 200
/-- Width of a row of eight digits. -/
@[irreducible] def Rw : Nat := 1600
/-- The same without the three bits of the usual weight 8. -/
@[irreducible] def Rm : Nat := 1597
theorem Rw_eq : Rw = W * 8 := by unfold Rw W; rfl
theorem Rm_eq : Rw = Rm + 3 := by unfold Rw Rm; rfl

theorem W_pos : 1 ≤ W := by unfold W; decide

/-! ## Packed operations -/



section
variable (m h : Nat)

def lO (e o w a : Nat) : Nat :=
  Nat.add (mulE e a) (Nat.shiftRight (Nat.add (Nat.mul (Nat.land a m) o)
    (Nat.mul (Nat.land (Nat.shiftRight a h) m) w)) Rw)
def lP (b : Nat) : Nat := Nat.add (Nat.land b m) (Nat.land (Nat.shiftRight b h) m)
def rO (e c a : Nat) : Nat := Nat.add (mulE e a) (Nat.shiftRight (Nat.mul (Nat.land a m) c) Rw)
end

/-- Packed operation; `M t` are the masks of the closed lines, `M 3` the mask of the digits `8 n`. -/
def pOp (M : Nat → Nat) (c : Cell) (a b x : Nat) : Nat :=
  match c with
  | .fr e o pw =>
    let y := if e = 1 ∧ o = 8 then Nat.add a (Nat.shiftRight a Rm)
      else Nat.shiftRight (Nat.mul a (e * 2 ^ Rw + o)) Rw
    if pw then Nat.add y (mulE e b) else y
  | .rr t e o w pw =>
    if pw then Nat.add (rO (M t) e (o + w * 2 ^ (W * 2 ^ t)) a) (Nat.mul (Nat.land b (M t)) (e * (1 + 2 ^ (W * 2 ^ t))))
    else rO (M t) e (o + w * 2 ^ (W * 2 ^ t)) a
  | .rs t e o w =>
    Nat.add (rO (M t) e (o + w * 2 ^ (W * 2 ^ t)) a) (Nat.mul (Nat.land x (M t)) (e * (1 + 2 ^ (W * 2 ^ t))))
  | .ll t e o w pw =>
    if pw then Nat.add (lO (M t) (W * 2 ^ t) e o w a) (mulE e (lP (M t) (W * 2 ^ t) b))
    else lO (M t) (W * 2 ^ t) e o w a
  | .ls t e o w => Nat.add (lO (M t) (W * 2 ^ t) e o w a) (mulE e (lP (M t) (W * 2 ^ t) x))
  | .dk => a
  | .dr t => Nat.mul (Nat.land a (M t)) (1 + 2 ^ (W * 2 ^ t))
  | .dl t => lP (M t) (W * 2 ^ t) a
  | .mk => Nat.shiftLeft (Nat.land (Nat.shiftRight a (W * 1)) (M 3)) (W * 1)

/-- The masks are right. -/
structure MaskOK (M : Nat → Nat) : Prop where
  ln : ∀ t < 3, Dg W (M t) fun i => if (cl t i && decide (i < Ln)) = true then 2 ^ W - 1 else 0
  one : Dg W (M 3) fun i => if (decide (i % 8 = 0) && decide (i < Ln)) = true then 2 ^ W - 1 else 0

/-- Digits bounded by `m` and vanishing from row `r` on. -/
structure Bd (r x : Nat) (g : Nat → Nat) (m : Nat) : Prop where
  dg : Dg W x g
  le : ∀ i, g i ≤ m
  z : ∀ i, 8 * r ≤ i → g i = 0
  hr : r ≤ 39

section
variable {r : Nat} {M : Nat → Nat} (hM : MaskOK M)
include hM

theorem land_bd {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) :
    Dg W (Nat.land a (M t)) fun i => if cl t i then f i else 0 := by
  refine (ha.dg.land (hM.ln t ht)).congr fun i => ?_
  by_cases h : i < Ln
  · simp [h]
  · simp [h, ha.z i (by have := ha.hr; omega)]

theorem shr_bd {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) :
    Dg W (Nat.land (Nat.shiftRight a (W * 2 ^ t)) (M t)) fun i => if cl t i then f (i + 2 ^ t) else 0 := by
  refine ((ha.dg.shr (2 ^ t)).land (hM.ln t ht)).congr fun i => ?_
  by_cases h : i < Ln
  · simp [h]
  · simp [h, ha.z (i + 2 ^ t) (Nat.le_trans (by have := ha.hr; omega) (Nat.le_add_right i _))]
end



/-- Product with `o + w 2^(W 2^t)` of a number whose digits live on closed lines. -/
theorem Dg_dup {a : Nat} {f : Nat → Nat} {t : Nat} (o w : Nat)
    (ha : Dg W a fun i => if cl t i then f i else 0) (hs : ∀ i, max o w * f i < 2 ^ W) :
    Dg W (Nat.mul a (o + w * 2 ^ (W * 2 ^ t))) fun i => if cl t i then o * f i else w * f (i - 2 ^ t) := by
  have ho : ∀ i, o * f i < 2 ^ W := fun i =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (hs i)
  have hw : ∀ i, w * f i < 2 ^ W := fun i =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (hs i)
  have h1 := ha.mul W_pos o (fun i => by
    split
    · rw [Nat.mul_comm]; exact ho i
    · rw [Nat.zero_mul]; exact Nat.two_pow_pos _)
  have h2 := (ha.mul W_pos w (fun i => by
    split
    · rw [Nat.mul_comm]; exact hw i
    · rw [Nat.zero_mul]; exact Nat.two_pow_pos _)).shl (2 ^ t)
  have e : Nat.mul a (o + w * 2 ^ (W * 2 ^ t)) = a * o + (a * w) <<< (W * 2 ^ t) := by
    show a * _ = _
    rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_assoc]
  rw [e]
  have key : ∀ i, ((if cl t i then f i else 0) * o +
      if 2 ^ t ≤ i then (if cl t (i - 2 ^ t) then f (i - 2 ^ t) else 0) * w else 0) =
      if cl t i then o * f i else w * f (i - 2 ^ t) := by
    intro i
    by_cases h : cl t i = true
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases h2 : 2 ^ t ≤ i
      · simp [h2, cl_sub' h h2, Nat.mul_comm]
      · simp [h2, Nat.mul_comm]
    · have h' : cl t i = false := by simpa using h
      obtain ⟨h1, h2⟩ := cl_sub h'
      simp [h', h1, h2, Nat.mul_comm]
  refine (Dg.add W_pos h1 h2 fun i => ?_).congr key
  rw [key i]; split
  · exact ho i
  · exact hw _

/-! ## The packed operation acts on the digits as `dOp` -/




theorem Bd.digits {r x m : Nat} {g : Nat → Nat} (h : Bd r x g m) {g' : Nat → Nat} (e : ∀ i, g i = g' i) :
    Bd r x g' m := ⟨h.dg.congr e, fun i => e i ▸ h.le i, fun i hi => e i ▸ h.z i hi, h.hr⟩

theorem Bd.mono {r x m m' : Nat} {g : Nat → Nat} (h : Bd r x g m) (hm : m ≤ m') : Bd r x g m' :=
  ⟨h.dg, fun i => Nat.le_trans (h.le i) hm, h.z, h.hr⟩

theorem Bd.zero {r : Nat} (hr : r ≤ 39) (m : Nat) : Bd r 0 (fun _ => 0) m := ⟨Dg.zero W, fun _ => Nat.zero_le _, fun _ _ => rfl, hr⟩

theorem Bd.add {r x y m n : Nat} {f g : Nat → Nat} (hx : Bd r x f m) (hy : Bd r y g n) (h : m + n < 2 ^ W) :
    Bd r (Nat.add x y) (fun i => f i + g i) (m + n) :=
  ⟨hx.dg.add W_pos hy.dg fun i => Nat.lt_of_le_of_lt (Nat.add_le_add (hx.le i) (hy.le i)) h,
    fun i => Nat.add_le_add (hx.le i) (hy.le i), fun i hi => by rw [hx.z i hi, hy.z i hi], hx.hr⟩

theorem Bd.mul {r x m : Nat} {f : Nat → Nat} (hx : Bd r x f m) (c : Nat) (h : c * m < 2 ^ W) :
    Bd r (Nat.mul c x) (fun i => c * f i) (c * m) :=
  ⟨hx.dg.mul' W_pos c fun i => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (hx.le i)) h,
    fun i => Nat.mul_le_mul_left _ (hx.le i), fun i hi => by rw [hx.z i hi, Nat.mul_zero], hx.hr⟩

theorem Bd.mulr {r x m : Nat} {f : Nat → Nat} (hx : Bd r x f m) (c : Nat) (h : c * m < 2 ^ W) :
    Bd r (Nat.mul x c) (fun i => c * f i) (c * m) := by
  have := hx.mul c h
  rwa [show Nat.mul c x = Nat.mul x c from Nat.mul_comm c x] at this

/-- One officer more: the row below. -/
theorem Bd.row {r x m : Nat} {f : Nat → Nat} (hx : Bd r x f m) :
    Bd r (Nat.shiftRight x Rw) (fun i => f (i + 8)) m :=
  ⟨by have := hx.dg.shr 8; rw [← Rw_eq] at this; exact this, fun i => hx.le _, fun i hi => hx.z _ (by omega), hx.hr⟩

section
variable {r : Nat} {M : Nat → Nat} (hM : MaskOK M)
include hM

theorem Bd.lo {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) :
    Bd r (Nat.land a (M t)) (fun i => if cl t i then f i else 0) A :=
  ⟨land_bd hM ht ha, fun i => by split; exact ha.le i; exact Nat.zero_le _,
    fun i hi => by rw [ha.z i hi, ite_self], ha.hr⟩

theorem Bd.up {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) :
    Bd r (Nat.land (Nat.shiftRight a (W * 2 ^ t)) (M t)) (fun i => if cl t i then f (i + 2 ^ t) else 0) A :=
  ⟨shr_bd hM ht ha, fun i => by split; exact ha.le _; exact Nat.zero_le _,
    fun i hi => by rw [ha.z (i + 2 ^ t) (Nat.le_trans hi (Nat.le_add_right i _)), ite_self], ha.hr⟩

theorem Bd.dup {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) (o w : Nat)
    (h : max o w * A < 2 ^ W) :
    Bd r (Nat.mul (Nat.land a (M t)) (o + w * 2 ^ (W * 2 ^ t)))
      (fun i => if cl t i then o * f i else w * f (i - 2 ^ t)) (max o w * A) :=
  ⟨Dg_dup o w (land_bd hM ht ha) fun i => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (ha.le i)) h,
    fun i => by
      split
      · exact Nat.mul_le_mul (Nat.le_max_left _ _) (ha.le _)
      · exact Nat.mul_le_mul (Nat.le_max_right _ _) (ha.le _),
    fun i hi => by
      split
      · rw [ha.z i hi, Nat.mul_zero]
      · rename_i hc
        rw [ha.z _ (row_sub ht (by simpa using hc) hi), Nat.mul_zero], ha.hr⟩

theorem Bd.rO {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) (e o w : Nat)
    (h : (e + max o w) * A < 2 ^ W) :
    Bd r (rO (M t) e (o + w * 2 ^ (W * 2 ^ t)) a)
      (fun i => if cl t i then e * f i + o * f (i + 8) else e * f i + w * f (i - 2 ^ t + 8))
      ((e + max o w) * A) := by
  unfold R7.rO; rw [mulE_eq]
  rw [Nat.add_mul] at h ⊢
  have h1 := ha.mul e (by omega)
  have h2 := (Bd.dup hM ht ha o w (by omega)).row
  refine (h1.add h2 h).digits fun i => ?_
  have h8 : cl t (i + 8) = cl t i := by
    unfold cl
    match t, ht with
    | 0, _ => simp only [Nat.pow_zero, Nat.div_one]; congr 1; omega
    | 1, _ => simp only [Nat.pow_one]; congr 1; omega
    | 2, _ => simp only [show (2 : Nat) ^ 2 = 4 from rfl]; congr 1; omega
  rw [h8]
  split
  · rfl
  · rename_i hc
    have := (cl_sub (by simpa using hc : cl t i = false)).1
    rw [show i + 8 - 2 ^ t = i - 2 ^ t + 8 by omega]

theorem Bd.lO {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) (e o w : Nat)
    (h : (e + (o + w)) * A < 2 ^ W) :
    Bd r (lO (M t) (W * 2 ^ t) e o w a)
      (fun i => if cl t i then e * f i + (o * f (i + 8) + w * f (i + 8 + 2 ^ t)) else e * f i)
      ((e + (o + w)) * A) := by
  unfold R7.lO; rw [mulE_eq]
  simp only [Nat.add_mul] at h ⊢
  have h1 := ha.mul e (by omega)
  have h2 := (Bd.lo hM ht ha).mulr o (by omega)
  have h3 := (Bd.up hM ht ha).mulr w (by omega)
  refine (h1.add (h2.add h3 (by omega)).row h).digits fun i => ?_
  have h8 : cl t (i + 8) = cl t i := by
    unfold cl
    match t, ht with
    | 0, _ => simp only [Nat.pow_zero, Nat.div_one]; congr 1; omega
    | 1, _ => simp only [Nat.pow_one]; congr 1; omega
    | 2, _ => simp only [show (2 : Nat) ^ 2 = 4 from rfl]; congr 1; omega
  rw [h8]
  split
  · rfl
  · simp

theorem Bd.lP {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) (h : A + A < 2 ^ W) :
    Bd r (lP (M t) (W * 2 ^ t) a) (fun i => if cl t i then f i + f (i + 2 ^ t) else 0) (A + A) := by
  refine ((Bd.lo hM ht ha).add (Bd.up hM ht ha) h).digits fun i => ?_
  split <;> rfl

theorem pOp_bd (c : Cell) (hc : c.line < 3) {a b x m : Nat} {A B X : Nat → Nat} (ha : Bd r a A m)
    (hb : usesB c = true → Bd r b B (2 * m)) (hx : usesX c = true → Bd r x X (2 * m))
    (h : c.gr * m < 2 ^ W) : Bd r (pOp M c a b x) (dOp c A B X) (c.gr * m) := by
  cases c with
  | fr e o pw =>
    have key : ∀ y, (if e = 1 ∧ o = 8 then Nat.add a (Nat.shiftRight a Rm)
        else Nat.shiftRight (Nat.mul a (e * 2 ^ Rw + o)) Rw) = y → (e + o) * m < 2 ^ W →
        Bd r y (fun i => e * A i + o * A (i + 8)) ((e + o) * m) := by
      intro y hy hm
      rw [Nat.add_mul] at hm ⊢
      have h2 := (ha.mul e (by omega)).add (ha.mulr o (by omega)).row hm
      have e1 : y = Nat.add (Nat.mul e a) (Nat.shiftRight (Nat.mul a o) Rw) := by
        rw [← hy]
        show _ = e * a + (a * o) >>> Rw
        split
        · rename_i h1
          obtain ⟨rfl, rfl⟩ := h1
          show a + a >>> Rm = _
          rw [Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Rm_eq, Nat.pow_add,
            Nat.mul_div_mul_right _ _ (by decide)]
        · show (a * (e * 2 ^ Rw + o)) >>> Rw = _
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_add,
            show a * (e * 2 ^ Rw) = 2 ^ Rw * (e * a) by ac_rfl, Nat.mul_add_div (Nat.two_pow_pos _)]
      rw [e1]; exact h2
    cases pw with
    | true =>
      simp only [Cell.gr, ite_true] at h ⊢
      have h1 : (3 * e + o) * m = (e + o) * m + e * (2 * m) := by
        have := Nat.mul_left_comm e 2 m; simp only [Nat.add_mul, Nat.mul_assoc]; omega
      rw [h1] at h ⊢
      have := (key _ rfl (by omega)).add ((hb rfl).mul e (by omega)) h
      simp only [pOp, mulE_eq, ite_true]
      exact this.digits fun i => by simp only [dOp, ite_true]
    | false =>
      simp only [Cell.gr, Bool.false_eq_true, ite_false] at h ⊢
      have := key _ rfl h
      simp only [pOp, Bool.false_eq_true, ite_false]
      exact this.digits fun i => by simp only [dOp, Bool.false_eq_true, ite_false, Nat.add_zero]
  | rr t e o w pw =>
    have ht : t < 3 := hc
    cases pw with
    | true =>
      simp only [Cell.gr, ite_true] at h ⊢
      have h1 : (3 * e + max o w) * m = (e + max o w) * m + e * (2 * m) := by
        have := Nat.mul_left_comm e 2 m; simp only [Nat.add_mul, Nat.mul_assoc]; omega
      rw [h1] at h ⊢
      have h2 := Bd.dup hM ht (hb rfl) e e (by rw [Nat.max_self]; omega)
      rw [Nat.max_self] at h2
      have := (Bd.rO hM ht ha e o w (by omega)).add h2 h
      simp only [pOp, ite_true]
      rw [show e * (1 + 2 ^ (W * 2 ^ t)) = e + e * 2 ^ (W * 2 ^ t) by rw [Nat.mul_add, Nat.mul_one]]
      refine this.digits fun i => ?_
      simp only [dOp, ite_true]; split <;> rfl
    | false =>
      simp only [Cell.gr, Bool.false_eq_true, ite_false] at h ⊢
      have := Bd.rO hM ht ha e o w h
      simp only [pOp, Bool.false_eq_true, ite_false]
      refine this.digits fun i => ?_
      simp only [dOp, Bool.false_eq_true, ite_false, Nat.add_zero]
  | rs t e o w =>
    have ht : t < 3 := hc
    simp only [Cell.gr] at h ⊢
    have h1 : (3 * e + max o w) * m = (e + max o w) * m + e * (2 * m) := by
      have := Nat.mul_left_comm e 2 m; simp only [Nat.add_mul, Nat.mul_assoc]; omega
    rw [h1] at h ⊢
    have h2 := Bd.dup hM ht (hx rfl) e e (by rw [Nat.max_self]; omega)
    rw [Nat.max_self] at h2
    have := (Bd.rO hM ht ha e o w (by omega)).add h2 h
    simp only [pOp]
    rw [show e * (1 + 2 ^ (W * 2 ^ t)) = e + e * 2 ^ (W * 2 ^ t) by rw [Nat.mul_add, Nat.mul_one]]
    refine this.digits fun i => ?_
    simp only [dOp]; split <;> rfl
  | ll t e o w pw =>
    have ht : t < 3 := hc
    cases pw with
    | true =>
      simp only [Cell.gr, ite_true] at h ⊢
      have h1 : (5 * e + (o + w)) * m = (e + (o + w)) * m + e * (2 * m + 2 * m) := by
        have := Nat.mul_left_comm e 2 m; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
      rw [h1] at h ⊢
      have h0 : 2 * m + 2 * m < 2 ^ W ∨ e = 0 := by
        rcases Nat.eq_zero_or_pos e with h | h'
        · right; exact h
        · left
          have := Nat.le_mul_of_pos_left (2 * m + 2 * m) h'
          omega
      rcases h0 with h0 | h0
      · have := (Bd.lO hM ht ha e o w (by omega)).add ((Bd.lP hM ht (hb rfl) h0).mul e (by omega)) h
        simp only [pOp, mulE_eq, ite_true]
        refine this.digits fun i => ?_
        simp only [dOp, ite_true]; split <;> simp
      · subst h0
        have := (Bd.lO hM ht ha 0 o w (by omega)).add (Bd.zero ha.hr 0) (by omega)
        simp only [pOp, mulE_eq, ite_true]
        rw [show Nat.mul 0 (lP (M t) (W * 2 ^ t) b) = 0 from Nat.zero_mul _]
        refine (this.mono (by omega)).digits fun i => ?_
        simp only [dOp, ite_true]; split <;> simp
    | false =>
      simp only [Cell.gr, Bool.false_eq_true, ite_false] at h ⊢
      have := Bd.lO hM ht ha e o w h
      simp only [pOp, Bool.false_eq_true, ite_false]
      refine this.digits fun i => ?_
      simp only [dOp, Bool.false_eq_true, ite_false, Nat.add_zero]
  | ls t e o w =>
    have ht : t < 3 := hc
    simp only [Cell.gr] at h ⊢
    have h1 : (5 * e + (o + w)) * m = (e + (o + w)) * m + e * (2 * m + 2 * m) := by
      have := Nat.mul_left_comm e 2 m; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
    rw [h1] at h ⊢
    have h0 : 2 * m + 2 * m < 2 ^ W ∨ e = 0 := by
      rcases Nat.eq_zero_or_pos e with h | h'
      · right; exact h
      · left
        have := Nat.le_mul_of_pos_left (2 * m + 2 * m) h'
        omega
    rcases h0 with h0 | h0
    · have := (Bd.lO hM ht ha e o w (by omega)).add ((Bd.lP hM ht (hx rfl) h0).mul e (by omega)) h
      simp only [pOp, mulE_eq]
      refine this.digits fun i => ?_
      simp only [dOp]; split <;> simp
    · subst h0
      have := (Bd.lO hM ht ha 0 o w (by omega)).add (Bd.zero ha.hr 0) (by omega)
      simp only [pOp, mulE_eq]
      rw [show Nat.mul 0 (lP (M t) (W * 2 ^ t) x) = 0 from Nat.zero_mul _]
      refine (this.mono (by omega)).digits fun i => ?_
      simp only [dOp]; split <;> simp
  | dk =>
    simp only [pOp, Cell.gr, Nat.one_mul]
    exact ha.digits fun i => rfl
  | dr t =>
    have ht : t < 3 := hc
    simp only [Cell.gr] at h ⊢
    have := Bd.dup hM ht ha 1 1 (by simpa using h)
    simp only [Nat.max_self, Nat.one_mul] at this
    simp only [pOp, Nat.one_mul]
    refine this.digits fun i => ?_
    simp only [dOp]
  | dl t =>
    have ht : t < 3 := hc
    simp only [Cell.gr] at h ⊢
    have := Bd.lP hM ht ha (by omega)
    rw [Nat.two_mul]
    refine this.digits fun i => ?_
    simp only [dOp]
  | mk =>
    simp only [Cell.gr, Nat.one_mul] at h ⊢
    have h1 := ((ha.dg.shr 1).land hM.one).shl 1
    have e1 : ∀ i, (if 1 ≤ i then (if (decide ((i - 1) % 8 = 0) && decide (i - 1 < Ln)) = true then
        A (i - 1 + 1) else 0) else 0) = dOp .mk A B X i := by
      intro i
      simp only [dOp, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h1 : i % 8 = 1
      · rw [ite_eq_left (by omega : 1 ≤ i), show i - 1 + 1 = i by omega, ite_eq_left h1]
        split
        · rfl
        · rw [ha.z i (by have := ha.hr; omega)]
      · rw [ite_eq_right h1]
        split
        · rw [ite_eq_right (by omega)]
        · rfl
    refine ⟨h1.congr e1, fun i => ?_, fun i hi => ?_, ha.hr⟩
    · simp only [dOp]; split
      · exact ha.le i
      · exact Nat.zero_le _
    · simp only [dOp]; rw [ha.z i hi, ite_self]
end

/-! ## The king's file

It starts with all three lines open (digit `8 n + 7` of the vector to the right). In the file, bit 0 is the
line upwards, later the line downwards. The result belongs to all lines to the left open. -/

def pIn (M : Nat → Nat) (a : Nat) : Nat :=
  Nat.mul (Nat.land (Nat.shiftRight a (W * 7)) (M 3)) (1 + 1 * 2 ^ (W * 1))
def pOut (M : Nat → Nat) (a : Nat) : Nat :=
  Nat.shiftLeft (Nat.add (Nat.land a (M 3)) (Nat.land (Nat.shiftRight a (W * 1)) (M 3))) (W * 7)

section
variable {r : Nat} {M : Nat → Nat} (hM : MaskOK M)
include hM

theorem pIn_bd {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) : Bd r (pIn M a) (dIn f) A := by
  have h1 := (ha.dg.shr 7).land hM.one
  have h2 := ((h1.mul W_pos 1 (fun i => by rw [Nat.mul_one]; exact h1.lt i)).shl 1)
  have e : pIn M a = (a >>> (W * 7) &&& M 3) + ((a >>> (W * 7) &&& M 3) * 1) <<< (W * 1) := by
    show (a >>> (W * 7) &&& M 3) * _ = _
    rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  have key : ∀ i, ((if (decide (i % 8 = 0) && decide (i < Ln)) = true then f (i + 7) else 0) +
      (if 1 ≤ i then (if (decide ((i - 1) % 8 = 0) && decide (i - 1 < Ln)) = true then f (i - 1 + 7) else 0) * 1
        else 0)) = dIn f i := by
    intro i
    have hr := ha.hr
    simp only [dIn, Bool.and_eq_true, decide_eq_true_eq, Nat.mul_one]
    by_cases h0 : i % 8 = 0
    · rw [ite_eq_left (by omega : i % 8 ≤ 1), show i / 8 * 8 + 7 = i + 7 by omega]
      have : (if 1 ≤ i then (if (i - 1) % 8 = 0 ∧ i - 1 < Ln then f (i - 1 + 7) else 0) else 0) = 0 := by
        split
        · rw [ite_eq_right (by omega)]
        · rfl
      rw [this]
      by_cases h : i < Ln
      · simp [h0, h]
      · simp [h, ha.z (i + 7) (by omega)]
    · by_cases h1 : i % 8 = 1
      · rw [ite_eq_left (by omega : i % 8 ≤ 1), show i / 8 * 8 + 7 = i - 1 + 7 by omega]
        rw [ite_eq_right (by omega), ite_eq_left (by omega : 1 ≤ i)]
        by_cases h : i - 1 < Ln
        · rw [ite_eq_left (by omega)]; omega
        · rw [ite_eq_right (by omega), ha.z (i - 1 + 7) (by omega)]
      · rw [ite_eq_right (by omega : ¬ (i % 8 = 0 ∧ i < Ln)), ite_eq_right (by omega : ¬ i % 8 ≤ 1)]
        split
        · rw [ite_eq_right (by omega)]
        · rfl
  have hle : ∀ i, dIn f i ≤ A := fun i => by
    unfold dIn; split
    · exact ha.le _
    · exact Nat.zero_le _
  rw [e]
  refine ⟨(h1.add W_pos h2 fun i => ?_).congr key, hle, fun i hi => ?_, ha.hr⟩
  · have := key i
    rw [this]; unfold dIn; split
    · exact ha.dg.lt _
    · exact Nat.two_pow_pos _
  · unfold dIn; rw [ha.z _ (by omega), ite_self]

theorem pOut_bd {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) (h : A + A < 2 ^ W) :
    Bd r (pOut M a) (dOut f) (A + A) := by
  have h1 := ha.dg.land hM.one
  have h2 := (ha.dg.shr 1).land hM.one
  have h3 := (h1.add W_pos h2 fun i => by
    refine Nat.lt_of_le_of_lt (Nat.add_le_add (b := A) (d := A) ?_ ?_) h <;> split <;>
      first | exact ha.le _ | exact Nat.zero_le _).shl 7
  refine ⟨h3.congr fun i => ?_, fun i => ?_, fun i hi => ?_, ha.hr⟩
  · have hr := ha.hr
    simp only [dOut, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h7 : i % 8 = 7
    · rw [ite_eq_left h7, ite_eq_left (by omega : 7 ≤ i), show i - 7 + 1 = i - 6 by omega]
      by_cases h : i - 7 < Ln
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ha.z (i - 7) (by omega), ha.z (i - 6) (by omega)]
    · rw [ite_eq_right h7]
      split
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rfl
  · unfold dOut; split
    · exact Nat.add_le_add (ha.le _) (ha.le _)
    · exact Nat.zero_le _
  · unfold dOut; split
    · rw [ha.z _ (by omega), ha.z _ (by omega)]
    · rfl
end


/-! ## Rounding -/

/-- One in each of the digits below `n`. -/
def rep (n : Nat) : Nat := S (List.range n) fun j => 1 * (2 ^ W) ^ j

theorem rep_dg (n c : Nat) (hc : c < 2 ^ W) : Dg W (Nat.mul (rep n) c) fun i => if i < n then c else 0 := by
  have h1 : Dg W (rep n) fun i => if i < n then 1 else 0 := by
    have := Dg.of_sum (β := W) (n := n) (fun i => if i < n then 1 else 0)
      (fun i => by have := two_le_pow W_pos; split <;> omega) (fun i hi => ite_eq_right (by omega))
    have e : rep n = S (List.range n) fun j => (if j < n then 1 else 0) * (2 ^ W) ^ j := by
      unfold rep; apply S_congr; intro j hj; rw [ite_eq_left (List.mem_range.1 hj)]
    rw [e]; exact this
  refine (h1.mul W_pos c fun i => ?_).congr fun i => ?_
  · split
    · rwa [Nat.one_mul]
    · rw [Nat.zero_mul]; exact Nat.two_pow_pos _
  · split
    · rw [Nat.one_mul]
    · rw [Nat.zero_mul]

/-- Division by `2 ^ s`, rounded up in the rows below `r`. -/
def rnd (s rp x : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add x (Nat.mul rp (2 ^ s - 1))) s) (Nat.mul (rep Ln) (2 ^ (W - s) - 1))

theorem rnd_bd {r s x A p : Nat} {g : Nat → Nat} (hs : s ≤ W) (hx : Bd r x g A)
    (h : A + 2 ^ s ≤ 2 ^ W) (hp : A + 2 ^ s ≤ 2 ^ s * (p + 1)) :
    ∃ g', Bd r (rnd s (rep (8 * r)) x) g' p ∧ ∀ i, g i ≤ 2 ^ s * g' i := by
  have hs0 := Nat.two_pow_pos s
  have hr := hx.hr
  have h1 := rep_dg (8 * r) (2 ^ s - 1) (by omega)
  have h2 := rep_dg Ln (2 ^ (W - s) - 1) (by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le W s)
    have := Nat.two_pow_pos (W - s); omega)
  have h3 := hx.dg.add W_pos h1 fun i => by
    have := hx.le i
    split <;> omega
  refine ⟨_, ⟨h3.sdiv hs h2, fun i => ?_, fun i hi => ?_, hr⟩, fun i => ?_⟩
  · split
    · have hle := hx.le i
      apply Nat.le_of_lt_succ
      apply Nat.div_lt_of_lt_mul
      refine Nat.lt_of_lt_of_le ?_ hp
      split <;> omega
    · exact Nat.zero_le _
  · rw [hx.z i hi, ite_eq_right (by omega : ¬ i < 8 * r)]
    simp
  · by_cases hi : i < 8 * r
    · rw [ite_eq_left (by omega : i < Ln), ite_eq_left hi]
      have := Nat.div_add_mod (g i + (2 ^ s - 1)) (2 ^ s)
      have := Nat.mod_lt (g i + (2 ^ s - 1)) hs0
      omega
    · rw [hx.z i (by omega)]; exact Nat.zero_le _

/-! ## The terms -/

section
variable (M : Nat → Nat)

/-- Packed form of an officer. -/
def uO (p : Km) (o w a : Nat) : Nat :=
  match p with
  | .fr => if o = 8 then Nat.shiftRight a Rm else Nat.shiftRight (Nat.mul a o) Rw
  | .rr t => Nat.shiftRight (Nat.mul (Nat.land a (M t)) (o + w * 2 ^ (W * 2 ^ t))) Rw
  | .ll t => Nat.land (Nat.shiftRight (Nat.mul a (w + o * 2 ^ (W * 2 ^ t))) (W * 2 ^ t + Rw)) (M t)

/-- Packed form of a pawn. -/
def uP (p : Km) (e b : Nat) : Nat :=
  match p with
  | .fr => mulE e b
  | .rr t => Nat.mul (Nat.land b (M t)) (e * (1 + 2 ^ (W * 2 ^ t)))
  | .ll t => Nat.land (Nat.shiftRight (Nat.mul b (e * (1 + 2 ^ (W * 2 ^ t)))) (W * 2 ^ t)) (M t)

/-- Packed form of a term. -/
def uT (p : Km) (tm : Tm) (a b x : Nat) : Nat :=
  match tm with
  | .em e _ => mulE e a
  | .of o w _ => uO M p o w a
  | .pn e _ => uP M p e b
  | .wp e _ => uP M p e x
  | .kd _ => pOp M (cK p) a 0 0
  | .km _ => pOp M .mk a 0 0

end

def Km.ok : Km → Bool | .fr => true | .rr t => Nat.blt t 3 | .ll t => Nat.blt t 3

def grP (p : Km) (e : Nat) : Nat := match p with | .ll _ => 4 * e | _ => 2 * e

/-- Growth of the digits by a term; a value with one more pawn counts twice. -/
def Tm.gr (p : Km) : Tm → Nat
  | .em e _ => e
  | .of o w _ => match p with | .fr => o | .rr _ => max o w | .ll _ => o + w
  | .pn e _ => grP p e
  | .wp e _ => grP p e
  | .kd _ => match p with | .ll _ => 2 | _ => 1
  | .km _ => 1

/-- A cell in order: small lines, pawns with a factor. -/
def Cl.ok (c : Cl) : Bool :=
  c.p.ok && c.t.all fun l => l.all fun tm => match tm with | .pn e _ => Nat.ble 1 e | .wp e _ => Nat.ble 1 e | _ => true

theorem zero_mulE (x : Nat) : mulE 0 x = 0 := by unfold mulE; simp

section
variable {r : Nat} {M : Nat → Nat} (hM : MaskOK M)
include hM

/-- Closed and open line in one product: the sum stands at the digits of the closed lines after the shift. -/
theorem Bd.two {t : Nat} (ht : t < 3) {a A : Nat} {f : Nat → Nat} (ha : Bd r a f A) (o w q : Nat) (h : (o + w) * A < 2 ^ W) :
    Bd r (Nat.land (Nat.shiftRight (Nat.mul a (w + o * 2 ^ (W * 2 ^ t))) (W * 2 ^ t + W * q)) (M t))
      (fun i => if cl t i then o * f (i + q) + w * f (i + q + 2 ^ t) else 0) ((o + w) * A) := by
  rw [Nat.add_mul] at h ⊢
  have h1 := (ha.mulr w (by omega)).dg
  have h2 := (ha.mulr o (by omega)).dg.shl (2 ^ t)
  have hb : ∀ i, w * f i + (if 2 ^ t ≤ i then o * f (i - 2 ^ t) else 0) ≤ o * A + w * A := fun i => by
    have := Nat.mul_le_mul_left w (ha.le i)
    split
    · have := Nat.mul_le_mul_left o (ha.le (i - 2 ^ t)); omega
    · omega
  have h3 := (Dg.add W_pos h1 h2 fun i => Nat.lt_of_le_of_lt (hb i) h).shr (2 ^ t + q)
  have e : Nat.mul a (w + o * 2 ^ (W * 2 ^ t)) = Nat.mul a w + (Nat.mul a o) <<< (W * 2 ^ t) := by
    show a * _ = a * w + (a * o) <<< _
    rw [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_assoc]
  have h4 : Dg W (Nat.shiftRight (Nat.mul a (w + o * 2 ^ (W * 2 ^ t))) (W * 2 ^ t + W * q)) fun i => o * f (i + q) + w * f (i + q + 2 ^ t) := by
    rw [e, ← Nat.mul_add]
    refine h3.congr fun i => ?_
    rw [ite_eq_left (by omega), show i + (2 ^ t + q) - 2 ^ t = i + q by omega, show i + (2 ^ t + q) = i + q + 2 ^ t by omega, Nat.add_comm]
  have hz : ∀ i, 8 * r ≤ i → o * f (i + q) + w * f (i + q + 2 ^ t) = 0 := fun i hi => by
    rw [ha.z (i + q) (by omega), ha.z (i + q + 2 ^ t) (Nat.le_trans (by omega : 8 * r ≤ i + q) (Nat.le_add_right _ _))]; simp
  refine ⟨(h4.land (hM.ln t ht)).congr fun i => ?_, fun i => ?_, fun i hi => ?_, ha.hr⟩
  · by_cases h : i < Ln
    · simp [h]
    · have := hz i (by have := ha.hr; omega)
      simp only [h, decide_false, Bool.and_false, Bool.false_eq_true, this, ite_self]
  · split
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ (ha.le _)) (Nat.mul_le_mul_left _ (ha.le _))
    · exact Nat.zero_le _
  · rw [hz i hi, ite_self]

theorem uT_bd {p : Km} (hp : p.ok = true) (tm : Tm) {a b x m : Nat} {A B X : Nat → Nat} (ha : tm.pw = false → Bd r a A m)
    (hb : tm.pw = true → tm.sp = false → Bd r b B (2 * m)) (hx : tm.sp = true → Bd r x X (2 * m)) (hr : r ≤ 39)
    (h : tm.gr p * m < 2 ^ W) : Bd r (uT M p tm a b x) (tm.val p A B X) (tm.gr p * m) := by
  have z0 := Bd.zero hr 0
  have hP : ∀ (e y : Nat) (Y : Nat → Nat), Bd r y Y (2 * m) → grP p e * m < 2 ^ W →
      Bd r (uP M p e y) (dOp (cP p e) (fun _ => 0) Y fun _ => 0) (grP p e * m) := by
    intro e y Y hy hh
    cases p with
    | fr =>
      simp only [grP] at hh ⊢
      rw [show 2 * e * m = e * (2 * m) by ac_rfl] at hh ⊢
      refine (show Bd r (uP M .fr e y) (fun i => e * Y i) _ by dsimp only [uP]; rw [mulE_eq]; exact hy.mul e hh).digits fun i => ?_
      simp [dOp, cP]
    | rr t =>
      have ht : t < 3 := Nat.le_of_ble_eq_true hp
      simp only [grP] at hh ⊢
      rw [show 2 * e * m = e * (2 * m) by ac_rfl] at hh ⊢
      have h2 := Bd.dup hM ht hy e e (by rw [Nat.max_self]; exact hh)
      rw [Nat.max_self] at h2
      dsimp only [uP]
      rw [show e * (1 + 2 ^ (W * 2 ^ t)) = e + e * 2 ^ (W * 2 ^ t) by rw [Nat.mul_add, Nat.mul_one]]
      refine h2.digits fun i => ?_
      simp only [dOp, cP, ite_true]; split <;> simp
    | ll t =>
      have ht : t < 3 := Nat.le_of_ble_eq_true hp
      simp only [grP] at hh ⊢
      rw [show 4 * e * m = e * (2 * m + 2 * m) by rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm e 2 m]; omega] at hh ⊢
      dsimp only [uP]
      have h2 := Bd.two hM ht hy e e 0 (by rw [Nat.add_mul, ← Nat.mul_add]; exact hh)
      rw [Nat.add_mul e e, ← Nat.mul_add e, show W * 2 ^ t + W * 0 = W * 2 ^ t from rfl, show e + e * 2 ^ (W * 2 ^ t) = e * (1 + 2 ^ (W * 2 ^ t)) by
        rw [Nat.mul_add, Nat.mul_one]] at h2
      refine h2.digits fun i => ?_
      simp only [dOp, cP, ite_true, Nat.add_zero]; split <;> simp [Nat.mul_add]
  cases tm with
  | em e j =>
    have ha := ha rfl
    simp only [Tm.gr] at h ⊢
    refine (show Bd r (uT M p (.em e j) a b x) (fun i => e * A i) _ by
      dsimp only [uT]; rw [mulE_eq]; exact ha.mul e h).digits fun i => ?_
    simp [Tm.val, Tm.pw, Tm.c, dOp]
  | of o w j =>
    have ha := ha rfl
    by_cases hl : ∃ t, p = .ll t
    · obtain ⟨t, rfl⟩ := hl
      have h2 := Bd.two hM (Nat.le_of_ble_eq_true hp : t < 3) ha o w 8 h
      rw [← Rw_eq] at h2
      refine Bd.digits h2 fun i => ?_
      simp only [Tm.val, Tm.pw, Tm.c, dOp, cO, Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    have hO : Bd r (pOp M (cO p o w) a 0 0) (dOp (cO p o w) A (fun _ => 0) fun _ => 0) ((cO p o w).gr * m) := by
      refine pOp_bd hM _ ?_ ha (fun h => ?_) (fun h => ?_) ?_
      · cases p with
        | fr => exact (by decide : 0 < 3)
        | rr t => exact Nat.le_of_ble_eq_true hp
        | ll t => exact Nat.le_of_ble_eq_true hp
      · cases p <;> cases h
      · cases p <;> cases h
      · cases p <;> simpa [cO, Cell.gr, Tm.gr] using h
    have e1 : (cO p o w).gr = (Tm.of o w j).gr p := by cases p <;> simp [cO, Cell.gr, Tm.gr]
    have e2 : pOp M (cO p o w) a 0 0 = uO M p o w a := by
      cases p with
      | fr =>
        simp only [cO, pOp, uO, Bool.false_eq_true, ite_false]
        rw [ite_eq_right (by omega : ¬((0 : Nat) = 1 ∧ o = 8)), Nat.zero_mul, Nat.zero_add]
        split
        · rename_i h8; subst h8
          show (a * 8) >>> Rw = a >>> Rm
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Rm_eq, Nat.pow_add, Nat.mul_div_mul_right _ _ (by decide)]
        · rfl
      | rr t =>
        simp only [cO, pOp, uO, Bool.false_eq_true, ite_false, rO, zero_mulE]
        exact Nat.zero_add _
      | ll t => exact absurd ⟨t, rfl⟩ hl
    rw [e1, e2] at hO
    exact hO
  | pn e j =>
    exact hP e b B (hb rfl rfl) h
  | wp e j =>
    exact hP e x X (hx rfl) h
  | kd j =>
    have ha := ha rfl
    have := pOp_bd hM (cK p) (by
      cases p with
      | fr => exact (by decide : 0 < 3)
      | rr t => exact Nat.le_of_ble_eq_true hp
      | ll t => exact Nat.le_of_ble_eq_true hp) (b := 0) (x := 0) (B := fun _ => 0) (X := fun _ => 0) ha
      (fun h => by cases p <;> cases h) (fun h => by cases p <;> cases h) (by cases p <;> simpa [cK, Cell.gr, Tm.gr] using h)
    have e1 : (cK p).gr = (Tm.kd j).gr p := by cases p <;> rfl
    rw [e1] at this
    exact this
  | km j =>
    have ha := ha rfl
    exact pOp_bd hM .mk (by decide) (b := 0) (x := 0) (B := fun _ => 0) (X := fun _ => 0) ha
      (fun h => by cases h) (fun h => by cases h) (by simpa [Cell.gr, Tm.gr] using h)
end

/-- Sum of the terms of a state. -/
def uL (M : Nat → Nat) (p : Km) (l : List Tm) (A B X : Nat → Nat) : Nat :=
  match l with
  | [] => 0
  | tm :: l => l.foldl (fun s tm => Nat.add s (uT M p tm (A tm.j) (B tm.j) (X tm.j))) (uT M p tm (A tm.j) (B tm.j) (X tm.j))

theorem uL_eq (M : Nat → Nat) (p : Km) (l : List Tm) (A B X : Nat → Nat) :
    uL M p l A B X = S l fun tm => uT M p tm (A tm.j) (B tm.j) (X tm.j) := by
  have : ∀ (l : List Tm) a, l.foldl (fun s tm => Nat.add s (uT M p tm (A tm.j) (B tm.j) (X tm.j))) a =
      a + S l fun tm => uT M p tm (A tm.j) (B tm.j) (X tm.j) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons tm l ih => intro a; rw [List.foldl_cons, ih, S_cons]; show a + _ + _ = _; omega
  cases l with
  | nil => rfl
  | cons tm l => rw [uL, this, S_cons]

/-- Packed evaluation of the cells: `N t j`, `X k t j` are the packed values behind the file. -/
def uG (M : Nat → Nat) : List Cl → (Nat → Nat → Nat) → (Nat → Nat → Nat → Nat) → Nat → Nat
  | [], N, _, j => N 0 j
  | c :: cs, N, X, j => uL M c.p (c.tm j) (uG M cs N X) (uG M cs (fun t => N (t + 1)) fun k => X (k + 1)) (uG M cs (X 0) fun _ _ _ => 0)

/-- Growth of the digits in the cells. -/
def Cl.gr (c : Cl) : Nat := (c.t.map fun l => S l fun tm => tm.gr c.p).foldl max 1

theorem foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons y l ih =>
    have := ih (max a y)
    refine ⟨by rw [List.foldl_cons]; omega, fun x hx => ?_⟩
    rw [List.foldl_cons]
    cases hx with
    | head => omega
    | tail _ hx => exact this.2 x hx

theorem Cl.gr_ge (c : Cl) (j : Nat) : S (c.tm j) (fun tm => tm.gr c.p) ≤ c.gr ∧ 1 ≤ c.gr := by
  have h := foldl_max (c.t.map fun l => S l fun tm => tm.gr c.p) 1
  refine ⟨?_, h.1⟩
  unfold Cl.tm
  rw [List.getD_eq_getElem?_getD]
  cases hj : c.t[j]? with
  | none => exact Nat.zero_le _
  | some l => exact h.2 _ (List.mem_map.2 ⟨l, List.mem_of_getElem? hj, rfl⟩)

theorem Cl.ok_mem {c : Cl} (h : c.ok = true) : c.p.ok = true ∧ ∀ j, ∀ tm ∈ c.tm j,
    (match tm with | .pn e _ => Nat.ble 1 e | .wp e _ => Nat.ble 1 e | _ => true) = true := by
  rw [Cl.ok, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun j tm htm => ?_⟩
  unfold Cl.tm at htm
  rw [List.getD_eq_getElem?_getD] at htm
  cases hj : c.t[j]? with
  | none => rw [hj] at htm; cases htm
  | some l => rw [hj] at htm; exact List.all_eq_true.1 (h.2 l (List.mem_of_getElem? hj)) tm htm

def grs7 (cs : List Cl) : Nat := cs.foldr (fun c n => c.gr * n) 1

theorem uL_bd {M : Nat → Nat} (hM : MaskOK M) {r : Nat} (hr : r ≤ 39) {p : Km} (hp : p.ok = true) (l : List Tm) {m : Nat}
    {A B X : Nat → Nat} {A' B' X' : Fn} (ha : ∀ j, Bd r (A j) (A' j) m)
    (hb : ∀ tm ∈ l, tm.pw = true → ∀ j, Bd r (B j) (B' j) (2 * m)) (hx : ∀ tm ∈ l, tm.pw = true → ∀ j, Bd r (X j) (X' j) (2 * m))
    (h : S l (fun tm => tm.gr p) * m < 2 ^ W) :
    Bd r (S l fun tm => uT M p tm (A tm.j) (B tm.j) (X tm.j)) (fun i => S l fun tm => tm.val p (A' tm.j) (B' tm.j) (X' tm.j) i)
      (S l (fun tm => tm.gr p) * m) := by
  induction l with
  | nil => simp only [S_nil, Nat.zero_mul]; exact (Bd.zero hr 0).digits fun _ => rfl
  | cons tm l ih =>
    simp only [S_cons, Nat.add_mul] at h ⊢
    have h1 := uT_bd hM hp tm (fun _ => ha tm.j) (fun h _ => hb tm List.mem_cons_self h tm.j)
      (fun h => hx tm List.mem_cons_self (by cases tm <;> first | rfl | cases h) tm.j) hr (by omega)
    exact h1.add (ih (fun x hx' => hb x (List.mem_cons_of_mem _ hx')) (fun x hx' => hx x (List.mem_cons_of_mem _ hx')) (by omega)) h

theorem uG_bd {M : Nat → Nat} (hM : MaskOK M) {r : Nat} (hr : r ≤ 39) (cs : List Cl) (hc : ∀ c ∈ cs, c.ok = true)
    (N : Nat → Nat → Nat) (X : Nat → Nat → Nat → Nat) (F : Nat → Fn) (Y : Nat → Nat → Fn) (m : Nat)
    (hN : ∀ t j, Bd r (N t j) (F t j) (2 ^ t * m)) (hX : ∀ k t j, Bd r (X k t j) (Y k t j) (2 ^ (k + t + 1) * m))
    (h : grs7 cs * m < 2 ^ W) (j : Nat) :
    Bd r (uG M cs N X j) (gG cs F Y j) (grs7 cs * m) := by
  induction cs generalizing N X F Y m j with
  | nil => simpa [uG, gG, grs7] using hN 0 j
  | cons c cs ih =>
    have hc0 := hc
    have ih := ih fun c hc' => hc c (List.mem_cons_of_mem _ hc')
    have e1 : grs7 (c :: cs) * m = c.gr * (grs7 cs * m) := by simp only [grs7, List.foldr_cons, Nat.mul_assoc]
    have e2 : grs7 cs * (2 * m) = 2 * (grs7 cs * m) := by ac_rfl
    obtain ⟨g1, g2⟩ := c.gr_ge j
    rw [e1] at h ⊢
    have h0 : grs7 cs * m < 2 ^ W := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ g2) h
    have hA := ih N X F Y m hN hX h0
    have hs : S (c.tm j) (fun tm => tm.gr c.p) * (grs7 cs * m) < 2 ^ W := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ g1) h
    have hg : ∀ tm ∈ c.tm j, tm.pw = true → grs7 cs * (2 * m) < 2 ^ W := by
      intro tm htm hp
      have h3 := S_le_of_mem htm fun tm => tm.gr c.p
      have h5 : 2 ≤ tm.gr c.p := by
        have h4 := (Cl.ok_mem (hc0 c List.mem_cons_self)).2 j tm htm
        have h6 : ∀ e, 1 ≤ e → 2 ≤ grP c.p e := by
          intro e he; unfold grP; split <;> omega
        cases tm with
        | pn e _ => exact h6 e (Nat.le_of_ble_eq_true h4)
        | wp e _ => exact h6 e (Nat.le_of_ble_eq_true h4)
        | _ => cases hp
      rw [e2]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans h5 h3)) hs
    simp only [uG, gG, uL_eq]
    refine Bd.mono ?_ (Nat.mul_le_mul_right _ g1)
    refine uL_bd hM hr (Cl.ok_mem (hc0 c List.mem_cons_self)).1 (c.tm j) hA (fun tm h1 h3 j => ?_) (fun tm h1 h3 j => ?_) hs
    · rw [← e2]
      refine ih _ _ _ _ (2 * m) (fun t j => ?_) (fun k t j => ?_) (hg tm h1 h3) j
      · have := hN (t + 1) j; rwa [show 2 ^ t * (2 * m) = 2 ^ (t + 1) * m by rw [Nat.pow_succ]; ac_rfl]
      · have := hX (k + 1) t j
        rwa [show 2 ^ (k + t + 1) * (2 * m) = 2 ^ (k + 1 + t + 1) * m by
          rw [show k + 1 + t + 1 = (k + t + 1) + 1 by omega, Nat.pow_succ 2 (k + t + 1)]; ac_rfl]
    · rw [← e2]
      refine ih _ _ _ _ (2 * m) (fun t j => ?_) (fun k t j => Bd.zero hr _) (hg tm h1 h3) j
      have := hX 0 t j
      rwa [show 2 ^ t * (2 * m) = 2 ^ (0 + t + 1) * m by rw [Nat.zero_add, Nat.pow_succ]; ac_rfl]

end Chess.R7
