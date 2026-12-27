import ChessBound.R5Path
/-!
# The path of a board through the digits

`u f r` is the contents of file `f`, rank `r`. The lines of `M`'s king on `(F, R)` are followed from the king outwards.
-/

namespace Chess.R5
open Count

/-! ## Bits -/

def enc (β : Nat → Bool) : Nat := (β 0).toNat + 2 * (β 1).toNat + 4 * (β 2).toNat

theorem enc_lt (β : Nat → Bool) : enc β < 8 := by
  unfold enc; cases β 0 <;> cases β 1 <;> cases β 2 <;> decide

theorem enc_congr {β β' : Nat → Bool} (h : ∀ t < 3, β t = β' t) : enc β = enc β' := by
  unfold enc; rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]

theorem cl_enc {t : Nat} (ht : t < 3) (n : Nat) (β : Nat → Bool) : cl t (8 * n + enc β) = !β t := by
  unfold cl enc
  match t, ht with
  | 0, _ =>
    simp only [Nat.pow_zero, Nat.div_one]
    cases β 0 <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, beq_iff_eq,
      beq_eq_false_iff_ne, ne_eq] <;> omega
  | 1, _ =>
    simp only [Nat.pow_one]
    cases β 0 <;> cases β 1 <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, beq_iff_eq,
      beq_eq_false_iff_ne, ne_eq] <;> omega
  | 2, _ =>
    simp only [show (2 : Nat) ^ 2 = 4 from rfl]
    cases β 0 <;> cases β 1 <;> cases β 2 <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false,
      Bool.not_true, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] <;> omega

/-- Two states that differ at most in line `t`. -/
def Off (t : Nat) (β β' : Nat → Bool) : Prop := ∀ s < 3, s ≠ t → β s = β' s

theorem enc_off {t : Nat} (ht : t < 3) {β β' : Nat → Bool} (h : Off t β β') :
    enc β + (β' t).toNat * 2 ^ t = enc β' + (β t).toNat * 2 ^ t := by
  unfold enc
  match t, ht with
  | 0, _ => rw [h 1 (by decide) (by decide), h 2 (by decide) (by decide)]; omega
  | 1, _ => rw [h 0 (by decide) (by decide), h 2 (by decide) (by decide)]; omega
  | 2, _ => rw [h 0 (by decide) (by decide), h 1 (by decide) (by decide)]; omega

/-! ## Transitions of the cells -/

/-- One officer more or not. -/
def mm (y : Sh) : Nat := if y = .m then 1 else 0

/-- Weight of the contents. -/
def gy (y : Sh) (e o w : Nat) (op : Bool) : Nat :=
  match y with | .m => if op then w else o | .o => 1 | .x => 1 | _ => e

theorem T_fr (n e o w : Nat) (pw : Bool) (y : Sh) (β β' : Nat → Bool) (h : ∀ t < 3, β t = β' t)
    (hy : y ≠ .o ∧ y ≠ .x) (hp : y = .w ∨ y = .b → pw = true) :
    Trans (.fr e o pw) y (8 * n + enc β) (8 * (n + mm y) + enc β') (gy y e o w false) := by
  intro A P Q
  rw [enc_congr h]
  cases y with
  | o => exact (hy.1 rfl).elim
  | x => exact (hy.2 rfl).elim
  | e => exact Nat.le_refl _
  | m =>
    simp only [mm, gy, pick, cst, ite_true, Bool.false_eq_true, ite_false]
    rw [show 8 * (n + 1) + enc β' = 8 * n + enc β' + 8 by omega]; exact Nat.le_refl _
  | w =>
    have := hp (.inl rfl); subst this
    exact Nat.le_refl _
  | b =>
    have := hp (.inr rfl); subst this
    exact Nat.le_refl _

/-- Line cell to the right. -/
theorem T_right {t : Nat} (ht : t < 3) (n e o w : Nat) (pw : Bool) (y : Sh) (β β' : Nat → Bool)
    (h : Off t β β') (hc : β' t = (β t && decide (y = .e))) (hy : y ≠ .o ∧ y ≠ .x)
    (hp : y = .w ∨ y = .b → pw = true) :
    Trans (.rr t e o w pw) y (8 * n + enc β) (8 * (n + mm y) + enc β') (gy y e o w (β t)) := by
  intro A P Q
  have h1 := enc_off ht h
  have h2 := cl_enc ht n β
  have hp0 := Nat.two_pow_pos t
  by_cases he : y = .e
  · subst he
    have : enc β = enc β' := by
      simp only [decide_true, Bool.and_true] at hc; rw [hc] at h1; omega
    rw [this]; exact Nat.le_refl _
  · have hc : β' t = false := by rw [hc]; simp [he]
    rw [hc, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
    cases hb : β t with
    | true =>
      rw [hb, Bool.toNat_true, Nat.one_mul] at h1
      rw [hb] at h2
      have e1 : 8 * n + enc β - 2 ^ t = 8 * n + enc β' := by omega
      cases y with
      | o => exact (hy.1 rfl).elim
      | x => exact (hy.2 rfl).elim
      | e => exact (he rfl).elim
      | m =>
        simp only [mm, gy, pick, cst, ite_true, h2, Bool.not_true, Bool.false_eq_true, ite_false, e1]
        rw [show 8 * (n + 1) + enc β' = 8 * n + enc β' + 8 by omega]; exact Nat.le_refl _
      | w =>
        have := hp (.inl rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_true, Bool.false_eq_true, ite_false, e1]
        exact Nat.le_refl _
      | b =>
        have := hp (.inr rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_true, Bool.false_eq_true, ite_false, e1]
        exact Nat.le_refl _
    | false =>
      rw [hb, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
      rw [hb] at h2
      rw [h1] at h2 ⊢
      cases y with
      | o => exact (hy.1 rfl).elim
      | x => exact (hy.2 rfl).elim
      | e => exact (he rfl).elim
      | m =>
        simp only [mm, gy, pick, cst, ite_true, h2, Bool.not_false, Bool.false_eq_true, ite_false]
        rw [show 8 * (n + 1) + enc β' = 8 * n + enc β' + 8 by omega]; exact Nat.le_refl _
      | w =>
        have := hp (.inl rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_false]
        exact Nat.le_refl _
      | b =>
        have := hp (.inr rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_false]
        exact Nat.le_refl _

/-- Line cell to the left: `β` is the state outside, `β'` the state nearer to the king. -/
theorem T_left {t : Nat} (ht : t < 3) (n e o w : Nat) (pw : Bool) (y : Sh) (β β' : Nat → Bool)
    (h : Off t β β') (hc : β t = (β' t && decide (y = .e))) (hy : y ≠ .o ∧ y ≠ .x)
    (hp : y = .w ∨ y = .b → pw = true) :
    Trans (.ll t e o w pw) y (8 * n + enc β) (8 * (n + mm y) + enc β') (gy y e o w (β' t)) := by
  intro A P Q
  have h1 := enc_off ht h
  have h2 := cl_enc ht n β
  by_cases he : y = .e
  · subst he
    have : enc β = enc β' := by
      simp only [decide_true, Bool.and_true] at hc; rw [hc] at h1; omega
    rw [this]; exact Nat.le_refl _
  · have hc : β t = false := by rw [hc]; simp [he]
    rw [hc, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
    rw [hc] at h2
    cases hb : β' t with
    | true =>
      rw [hb, Bool.toNat_true, Nat.one_mul] at h1
      have e1 : 8 * n + enc β + 2 ^ t = 8 * n + enc β' := by omega
      have e2 : 8 * n + enc β + 8 + 2 ^ t = 8 * (n + 1) + enc β' := by omega
      cases y with
      | o => exact (hy.1 rfl).elim
      | x => exact (hy.2 rfl).elim
      | e => exact (he rfl).elim
      | m =>
        simp only [mm, gy, pick, cst, ite_true, h2, Bool.not_false, e2]
        exact Nat.le_add_left _ _
      | w =>
        have := hp (.inl rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_false, e1]
        exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      | b =>
        have := hp (.inr rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_false, e1]
        exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    | false =>
      rw [hb, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
      rw [h1] at h2 ⊢
      cases y with
      | o => exact (hy.1 rfl).elim
      | x => exact (hy.2 rfl).elim
      | e => exact (he rfl).elim
      | m =>
        simp only [mm, gy, pick, cst, ite_true, h2, Bool.not_false, Bool.false_eq_true, ite_false]
        rw [show 8 * (n + 1) + enc β' = 8 * n + enc β' + 8 by omega]; exact Nat.le_add_right _ _
      | w =>
        have := hp (.inl rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_false]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      | b =>
        have := hp (.inr rfl); subst this
        simp only [mm, gy, pick, cst, cst.pwn, ite_true, h2, Bool.not_false]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Without a black pawn the special cell behaves as an ordinary one. -/
theorem T_rs {t e o w : Nat} {y : Sh} {i j g : Nat} (h : Trans (.rr t e o w true) y i j g) (hy : y ≠ .b) :
    Trans (.rs t e o w) y i j g := by
  intro A P Q
  have := h A P Q
  cases y <;> first | exact (hy rfl).elim | exact this

theorem T_ls {t e o w : Nat} {y : Sh} {i j g : Nat} (h : Trans (.ll t e o w true) y i j g) (hy : y ≠ .b) :
    Trans (.ls t e o w) y i j g := by
  intro A P Q
  have := h A P Q
  cases y <;> first | exact (hy rfl).elim | exact this

theorem T_dk (n : Nat) (β β' : Nat → Bool) (h : ∀ t < 3, β t = β' t) :
    Trans .dk .x (8 * n + enc β) (8 * n + enc β') 1 := by
  intro A P Q; rw [enc_congr h]; simp [cst, pick]

theorem T_dr {t : Nat} (ht : t < 3) (n : Nat) (β β' : Nat → Bool) (h : Off t β β') (hc : β' t = false) :
    Trans (.dr t) .x (8 * n + enc β) (8 * n + enc β') 1 := by
  intro A P Q
  have h1 := enc_off ht h
  have h2 := cl_enc ht n β
  rw [hc, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
  simp only [cst, pick, h2, Nat.one_mul]
  cases hb : β t with
  | true =>
    rw [hb, Bool.toNat_true, Nat.one_mul] at h1
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [show 8 * n + enc β - 2 ^ t = 8 * n + enc β' by omega]; exact Nat.le_refl _
  | false =>
    rw [hb, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
    simp only [Bool.not_false, ite_true, h1]; exact Nat.le_refl _

theorem T_dl {t : Nat} (ht : t < 3) (n : Nat) (β β' : Nat → Bool) (h : Off t β β') (hc : β t = false) :
    Trans (.dl t) .x (8 * n + enc β) (8 * n + enc β') 1 := by
  intro A P Q
  have h1 := enc_off ht h
  have h2 := cl_enc ht n β
  rw [hc, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
  simp only [cst, pick, h2, hc, Nat.one_mul, Bool.not_false, ite_true]
  cases hb : β' t with
  | true =>
    rw [hb, Bool.toNat_true, Nat.one_mul] at h1
    rw [show 8 * n + enc β + 2 ^ t = 8 * n + enc β' by omega]; exact Nat.le_add_left _ _
  | false =>
    rw [hb, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h1
    rw [h1]; exact Nat.le_add_right _ _

theorem T_mk (n : Nat) (β β' : Nat → Bool) (h0 : β 0 = true) (h1 : β 1 = false) (h2 : β 2 = false)
    (h : ∀ t < 3, β t = β' t) : Trans .mk .o (8 * n + enc β) (8 * n + enc β') 1 := by
  intro A P Q
  rw [← enc_congr h]
  have : (8 * n + enc β) % 8 = 1 := by unfold enc; rw [h0, h1, h2]; simp
  simp only [cst, pick, this, ite_true, Nat.one_mul]; exact Nat.le_refl _

end Chess.R5
