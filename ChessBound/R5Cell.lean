import ChessBound.R5Digit
/-!
# One cell of a file: packed operation and its effect on the digits

The value vector of a pawn state is one number in base `2 ^ 176`. Digit `8 n + s` belongs to `n` officers
and the set `s` of open lines of the king `M` (three bits). A file is read cell by cell, from rank 8 down
to rank 1. `a` is the value with the same number of pawns below the cell, `b` the value with one more,
`x` the value if the cell holds a white pawn.
-/

namespace Chess.R5
open Count

/-- Width of a digit. -/
@[irreducible] def W : Nat := 176
/-- Width of a row of eight digits. -/
@[irreducible] def Rw : Nat := 1408
/-- The same without the three bits of the usual weight 8. -/
@[irreducible] def Rm : Nat := 1405
theorem Rw_eq : Rw = W * 8 := by unfold Rw W; rfl
theorem Rm_eq : Rw = Rm + 3 := by unfold Rw Rm; rfl
/-- Number of digits covered by the masks. -/
notation "Ln" => (320 : Nat)

/-- Line number `t` is closed in digit `i`. -/
def cl (t i : Nat) : Bool := i / 2 ^ t % 2 == 0

theorem W_pos : 1 ≤ W := by unfold W; decide

/-- The cells. `e`: factor of a cell without officer, `o`: weight of an officer (`w`: on an open line of
`M`'s king), both times 8; `pw`: a pawn may stand here. -/
inductive Cell
  /-- no line of `M`'s king -/
  | fr (e o : Nat) (pw : Bool)
  /-- line `t`, right of the king or above it -/
  | rr (t e o w : Nat) (pw : Bool)
  /-- the same, no black pawn -/
  | rs (t e o w : Nat)
  /-- line `t`, left of the king or below it -/
  | ll (t e o w : Nat) (pw : Bool)
  /-- the same, no black pawn -/
  | ls (t e o w : Nat)
  /-- the other king: on no line, on a line to the right, on a line to the left -/
  | dk
  | dr (t : Nat)
  | dl (t : Nat)
  /-- `M`'s king -/
  | mk
  deriving DecidableEq, Repr

/-- Effect on the digits. -/
def dOp (c : Cell) (a b x : Nat → Nat) (i : Nat) : Nat :=
  match c with
  | .fr e o pw => e * a i + o * a (i + 8) + if pw then e * b i else 0
  | .rr t e o w pw =>
    if cl t i then e * a i + o * a (i + 8) + (if pw then e * b i else 0)
    else e * a i + w * a (i - 2 ^ t + 8) + (if pw then e * b (i - 2 ^ t) else 0)
  | .rs t e o w =>
    if cl t i then e * a i + o * a (i + 8) + e * x i
    else e * a i + w * a (i - 2 ^ t + 8) + e * x (i - 2 ^ t)
  | .ll t e o w pw =>
    if cl t i then e * a i + (o * a (i + 8) + w * a (i + 8 + 2 ^ t)) +
      (if pw then e * (b i + b (i + 2 ^ t)) else 0)
    else e * a i
  | .ls t e o w =>
    if cl t i then e * a i + (o * a (i + 8) + w * a (i + 8 + 2 ^ t)) + e * (x i + x (i + 2 ^ t))
    else e * a i
  | .dk => a i
  | .dr t => if cl t i then a i else a (i - 2 ^ t)
  | .dl t => if cl t i then a i + a (i + 2 ^ t) else 0
  | .mk => if i % 8 = 1 then a i else 0

/-- A digit grows at most by this factor (a value with one more pawn counts twice). -/
def Cell.gr : Cell → Nat
  | .fr e o pw => if pw then 3 * e + o else e + o
  | .rr _ e o w pw => if pw then 3 * e + max o w else e + max o w
  | .rs _ e o w => 3 * e + max o w
  | .ll _ e o w pw => if pw then 5 * e + (o + w) else e + (o + w)
  | .ls _ e o w => 5 * e + (o + w)
  | .dl _ => 2
  | _ => 1

/-! ## Packed operations -/

/-- Product without the factor 1. -/
def mulE (e x : Nat) : Nat := if e = 1 then x else Nat.mul e x

theorem mulE_eq (e x : Nat) : mulE e x = Nat.mul e x := by
  unfold mulE; split
  · rename_i h; subst h; exact (Nat.one_mul x).symm
  · rfl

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

/-- Closing a line in a number whose digits live on closed lines. -/
theorem cl_sub {t i : Nat} (h : cl t i = false) : 2 ^ t ≤ i ∧ cl t (i - 2 ^ t) = true := by
  unfold cl at *
  simp only [beq_eq_false_iff_ne, beq_iff_eq, ne_eq] at *
  have hp := Nat.two_pow_pos t
  have h1 : 2 ^ t ≤ i := by
    apply Classical.byContradiction; intro h2
    rw [Nat.div_eq_of_lt (by omega)] at h; exact h rfl
  refine ⟨h1, ?_⟩
  rw [show i = (i - 2 ^ t) + 2 ^ t by omega, Nat.add_div_right _ hp] at h
  omega

theorem cl_sub' {t i : Nat} (h : cl t i = true) (h1 : 2 ^ t ≤ i) : cl t (i - 2 ^ t) = false := by
  unfold cl at *
  simp only [beq_eq_false_iff_ne, beq_iff_eq, ne_eq] at *
  have hp := Nat.two_pow_pos t
  rw [show i = (i - 2 ^ t) + 2 ^ t by omega, Nat.add_div_right _ hp] at h
  omega

/-- Product with `o + w 2^(W 2^t)` of a number whose digits live on closed lines. -/
theorem Dg.dup {a : Nat} {f : Nat → Nat} {t : Nat} (o w : Nat)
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

def Cell.line : Cell → Nat
  | .rr t .. => t | .rs t .. => t | .ll t .. => t | .ls t .. => t | .dr t => t | .dl t => t | _ => 0
def usesB : Cell → Bool
  | .fr _ _ pw => pw | .rr _ _ _ _ pw => pw | .ll _ _ _ _ pw => pw | _ => false
def usesX : Cell → Bool
  | .rs .. => true | .ls .. => true | _ => false

theorem row_sub {r t i : Nat} (ht : t < 3) (h : cl t i = false) (hi : 8 * r ≤ i) : 8 * r ≤ i - 2 ^ t := by
  unfold cl at h
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  match t, ht with
  | 0, _ => simp only [Nat.pow_zero, Nat.div_one] at *; omega
  | 1, _ => simp only [Nat.pow_one] at *; omega
  | 2, _ => simp only [show (2 : Nat) ^ 2 = 4 from rfl] at *; omega

theorem mul_lt_of {a b c d : Nat} (h : a ≤ b) (h' : b * c < d) : c * a < d := by
  rw [Nat.mul_comm]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) h'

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
  ⟨(land_bd hM ht ha).dup o w fun i => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (ha.le i)) h,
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
  unfold R5.rO; rw [mulE_eq]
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
  unfold R5.lO; rw [mulE_eq]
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
        rw [show Nat.mul 0 (R5.lP (M t) (W * 2 ^ t) b) = 0 from Nat.zero_mul _]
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
      rw [show Nat.mul 0 (R5.lP (M t) (W * 2 ^ t) x) = 0 from Nat.zero_mul _]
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
def dIn (A : Nat → Nat) (i : Nat) : Nat := if i % 8 ≤ 1 then A (i / 8 * 8 + 7) else 0
def dOut (A : Nat → Nat) (i : Nat) : Nat := if i % 8 = 7 then A (i - 7) + A (i - 6) else 0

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

end Chess.R5
