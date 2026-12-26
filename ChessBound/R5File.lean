import ChessBound.R5Cell
/-!
# One file

`uF` runs through the cells of a file (list from rank 1 upwards) with packed numbers, `gF` does the same with the digits.
`N` lists the values after the file for 0, 1, 2, ... pawns, `X j` those for files with a white pawn after `j` other pawns
(1, 2, ... pawns more than `j`). `vc` is the meaning: the weighted sum over the contents of the cells.
-/

namespace Chess.R5
open Count

def uF (M : Nat → Nat) : List Cell → List Nat → List (List Nat) → Nat
  | [], N, _ => N.headD 0
  | c :: cs, N, X => pOp M c (uF M cs N X) (uF M cs N.tail X.tail) (uF M cs (X.headD []) [])

def gF : List Cell → List (Nat → Nat) → List (List (Nat → Nat)) → Nat → Nat
  | [], N, _ => N.headD fun _ => 0
  | c :: cs, N, X => dOp c (gF cs N X) (gF cs N.tail X.tail) (gF cs (X.headD []) [])

def grs (cs : List Cell) : Nat := cs.foldr (fun c n => c.gr * n) 1

/-- Conditions on a cell. -/
def Cell.ok (c : Cell) : Bool :=
  decide (c.line < 3) && decide (1 ≤ c.gr) && (!(usesB c || usesX c) || decide (2 ≤ c.gr))

/-- `N` packs the functions `F`; the bound doubles with every pawn. -/
def RowB (r : Nat) (N : List Nat) (F : List (Nat → Nat)) (m : Nat) : Prop :=
  ∀ t, Bd r (N.getD t 0) (F.getD t fun _ => 0) (2 ^ t * m)

theorem headD_eq {α : Type} (l : List α) (a : α) : l.headD a = l.getD 0 a := by cases l <;> rfl
theorem tail_getD {α : Type} (l : List α) (a : α) (t : Nat) : l.tail.getD t a = l.getD (t + 1) a := by
  cases l <;> simp

theorem RowB.tail {r : Nat} {N : List Nat} {F : List (Nat → Nat)} {m : Nat} (h : RowB r N F m) :
    RowB r N.tail F.tail (2 * m) := by
  intro t
  rw [tail_getD, tail_getD, show 2 ^ t * (2 * m) = 2 ^ (t + 1) * m by rw [Nat.pow_succ]; ac_rfl]
  exact h (t + 1)

theorem uF_bd {r : Nat} {M : Nat → Nat} (hM : MaskOK M) (hr : r ≤ 39) (cs : List Cell)
    (hc : ∀ c ∈ cs, c.ok = true) (N : List Nat) (X : List (List Nat)) (F : List (Nat → Nat))
    (Y : List (List (Nat → Nat))) (m : Nat) (hN : RowB r N F m)
    (hX : ∀ j, RowB r (X.getD j []) (Y.getD j []) (2 ^ j * (2 * m))) (h : grs cs * m < 2 ^ W) :
    Bd r (uF M cs N X) (gF cs F Y) (grs cs * m) := by
  induction cs generalizing N X F Y m with
  | nil =>
    simp only [uF, gF, headD_eq, grs, List.foldr_nil]
    have := hN 0
    rwa [Nat.pow_zero] at this
  | cons c cs ih =>
    have ih := ih fun c hc' => hc c (List.mem_cons_of_mem _ hc')
    have hck := hc c List.mem_cons_self
    simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff] at hck
    obtain ⟨⟨hl, h1⟩, h2⟩ := hck
    have e1 : grs (c :: cs) * m = c.gr * (grs cs * m) := by
      simp only [grs, List.foldr_cons, Nat.mul_assoc]
    rw [e1] at h ⊢
    have e2 : grs cs * (2 * m) = 2 * (grs cs * m) := by ac_rfl
    have h3 : (usesB c = true ∨ usesX c = true) → grs cs * (2 * m) < 2 ^ W := by
      intro hu
      have : 2 ≤ c.gr := by
        rcases h2 with h2 | h2
        · rw [h2.1, h2.2] at hu; simp at hu
        · exact h2
      rw [e2]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ this) h
    refine pOp_bd hM c hl (ih N X F Y m hN hX
      (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h1) h)) (fun hu => ?_) (fun hu => ?_) h
    · rw [← e2]
      refine ih N.tail X.tail F.tail Y.tail (2 * m) hN.tail (fun j => ?_) (h3 (.inl hu))
      rw [tail_getD, tail_getD, show 2 ^ j * (2 * (2 * m)) = 2 ^ (j + 1) * (2 * m) by
        rw [Nat.pow_succ]; ac_rfl]
      exact hX (j + 1)
    · rw [← e2]
      refine ih (X.headD []) [] (Y.headD []) [] (2 * m) ?_ (fun j => ?_) (h3 (.inr hu))
      · have := hX 0
        rwa [Nat.pow_zero, Nat.one_mul, ← headD_eq, ← headD_eq] at this
      · intro t; simpa using Bd.zero hr _

/-! ## Meaning -/

/-- Weighted sum over the contents of the cells; `w` is the list of the pawns below (`true` = white). -/
def vc (Φ : List Bool → Nat → Nat) : List Cell → List Bool → Nat → Nat
  | [], w, i => Φ w i
  | c :: cs, w, i => dOp c (vc Φ cs w) (fun j => vc Φ cs (w ++ [true]) j + vc Φ cs (w ++ [false]) j)
      (vc Φ cs (w ++ [true])) i

theorem dOp_mono (c : Cell) {A B X A' B' X' : Nat → Nat} (hA : ∀ i, A i ≤ A' i)
    (hB : usesB c = true → ∀ i, B i ≤ B' i) (hX : usesX c = true → ∀ i, X i ≤ X' i) (i : Nat) :
    dOp c A B X i ≤ dOp c A' B' X' i := by
  have mul : ∀ (e : Nat) {a b : Nat}, a ≤ b → e * a ≤ e * b := fun e _ _ h => Nat.mul_le_mul_left e h
  cases c with
  | fr e o pw =>
    cases pw with
    | true => exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (mul _ (hB rfl _))
    | false => exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (Nat.le_refl _)
  | rr t e o w pw =>
    simp only [dOp]
    cases pw with
    | true =>
      split
      · exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (mul _ (hB rfl _))
      · exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (mul _ (hB rfl _))
    | false =>
      split
      · exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (Nat.le_refl _)
      · exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (Nat.le_refl _)
  | rs t e o w =>
    simp only [dOp]
    split
    · exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (mul _ (hX rfl _))
    · exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))) (mul _ (hX rfl _))
  | ll t e o w pw =>
    simp only [dOp]
    split
    · refine Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _)))) ?_
      cases pw with
      | true => exact mul _ (Nat.add_le_add (hB rfl _) (hB rfl _))
      | false => exact Nat.le_refl _
    · exact mul _ (hA _)
  | ls t e o w =>
    simp only [dOp]
    split
    · exact Nat.add_le_add (Nat.add_le_add (mul _ (hA _)) (Nat.add_le_add (mul _ (hA _)) (mul _ (hA _))))
        (mul _ (Nat.add_le_add (hX rfl _) (hX rfl _)))
    · exact mul _ (hA _)
  | dk => exact hA _
  | dr t => simp only [dOp]; split <;> exact hA _
  | dl t =>
    simp only [dOp]; split
    · exact Nat.add_le_add (hA _) (hA _)
    · exact Nat.le_refl _
  | mk =>
    simp only [dOp]; split
    · exact hA _
    · exact Nat.le_refl _

theorem S_dOp {α : Type} (l : List α) (c : Cell) (A B X : α → Nat → Nat) (i : Nat) :
    S l (fun a => dOp c (A a) (B a) (X a) i) =
      dOp c (fun j => S l fun a => A a j) (fun j => S l fun a => B a j) (fun j => S l fun a => X a j) i := by
  cases c with
  | fr e o pw => cases pw <;> simp [dOp, S_add, S_mul_left]
  | rr t e o w pw => cases pw <;> simp only [dOp] <;> split <;> simp [S_add, S_mul_left]
  | rs t e o w => simp only [dOp]; split <;> simp [S_add, S_mul_left]
  | ll t e o w pw => cases pw <;> simp only [dOp] <;> split <;> simp [S_add, S_mul_left]
  | ls t e o w => simp only [dOp]; split <;> simp [S_add, S_mul_left]
  | dk => rfl
  | dr t => simp only [dOp]; split <;> rfl
  | dl t => simp only [dOp]; split <;> simp [S_add, S_zero]
  | mk => simp only [dOp]; split <;> simp [S_zero]

/-- `Q (t + 1)` consists of the words of `Q t` with one more letter. -/
def Ext (Q : Nat → List (List Bool)) : Prop :=
  ∀ t (f : List Bool → Nat), S (Q (t + 1)) f = S (Q t) fun w => f (w ++ [true]) + f (w ++ [false])

def pawnCell (c : Cell) : Bool := usesB c || usesX c

/-- At most one cell without black pawns; at most `n` cells for pawns. -/
def fits : List Cell → Nat → Bool
  | [], _ => true
  | c :: cs, n =>
    if usesX c then decide (0 < n) && cs.all (fun c => !usesX c) && decide (cs.countP pawnCell < n)
    else if usesB c then decide (0 < n) && fits cs (n - 1) else fits cs n

/-- `F` bounds the sums over the words of `Q`, up to `n` more letters. -/
def Up (Φ : List Bool → Nat → Nat) (Q : Nat → List (List Bool)) (F : List (Nat → Nat)) (n : Nat) : Prop :=
  ∀ t ≤ n, ∀ i, S (Q t) (fun w => Φ w i) ≤ (F.getD t fun _ => 0) i

theorem Up.tail {Φ : List Bool → Nat → Nat} {Q : Nat → List (List Bool)} {F : List (Nat → Nat)} {n : Nat}
    (h : Up Φ Q F (n + 1)) : Up Φ (fun t => Q (t + 1)) F.tail n := by
  intro t ht i
  rw [tail_getD]; exact h (t + 1) (by omega) i

theorem vc_le_plain (Φ : List Bool → Nat → Nat) (cs : List Cell) (hc : cs.all (fun c => !usesX c) = true)
    (Q : Nat → List (List Bool)) (hQ : Ext Q) (F : List (Nat → Nat)) (Y : List (List (Nat → Nat))) (n : Nat)
    (hn : cs.countP pawnCell ≤ n) (hF : Up Φ Q F n) (i : Nat) :
    S (Q 0) (fun w => vc Φ cs w i) ≤ gF cs F Y i := by
  induction cs generalizing Q F Y n i with
  | nil =>
    simp only [vc, gF, headD_eq]; exact hF 0 (Nat.zero_le _) i
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [vc, gF]
    rw [S_dOp]
    rw [List.countP_cons] at hn
    apply dOp_mono
    · exact ih hc.2 Q hQ F Y n (by omega) hF
    · intro hb j
      have h1 : pawnCell c = true := by simp [pawnCell, hb]
      rw [h1] at hn
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [← hQ 0 fun w => vc Φ cs w j]
      exact ih hc.2 (fun t => Q (t + 1)) (fun t => hQ (t + 1)) F.tail Y.tail n (by simp at hn; omega) hF.tail j
    · intro hx; rw [hc.1] at hx; cases hx

/-- The words for a file with a white pawn after `j` pawns. -/
def ExtW (Q : Nat → List (List Bool)) (P : Nat → Nat → List (List Bool)) : Prop :=
  ∀ j, Ext (P j) ∧ ∀ f : List Bool → Nat, S (P j 0) f = S (Q j) fun w => f (w ++ [true])

theorem vc_le (Φ : List Bool → Nat → Nat) (cs : List Cell) (n : Nat) (hc : fits cs n = true)
    (Q : Nat → List (List Bool)) (hQ : Ext Q) (P : Nat → Nat → List (List Bool)) (hP : ExtW Q P)
    (F : List (Nat → Nat)) (Y : List (List (Nat → Nat))) (hF : Up Φ Q F n)
    (hY : ∀ j < n, Up Φ (P j) (Y.getD j []) (n - 1 - j)) (i : Nat) :
    S (Q 0) (fun w => vc Φ cs w i) ≤ gF cs F Y i := by
  induction cs generalizing Q P F Y n i with
  | nil =>
    simp only [vc, gF, headD_eq]; exact hF 0 (Nat.zero_le _) i
  | cons c cs ih =>
    simp only [vc, gF]
    rw [S_dOp]
    simp only [fits] at hc
    by_cases hx : usesX c = true
    · rw [ite_eq_left hx] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      apply dOp_mono
      · exact vc_le_plain Φ cs hc.1.2 Q hQ F Y n (by omega) hF
      · intro hb; cases c <;> simp_all [usesX, usesB]
      · intro _ j
        rw [← (hP 0).2 fun w => vc Φ cs w j, headD_eq]
        exact vc_le_plain Φ cs hc.1.2 (P 0) (hP 0).1 _ [] (n - 1 - 0) (by omega) (hY 0 hc.1.1) j
    · rw [ite_eq_right hx] at hc
      by_cases hb : usesB c = true
      · rw [ite_eq_left hb] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hc' : fits cs (n + 1) = true := by
          have mono : ∀ cs n, fits cs n = true → fits cs (n + 1) = true := by
            intro cs
            induction cs with
            | nil => intro _ _; rfl
            | cons c cs ih =>
              intro n h
              simp only [fits] at h ⊢
              split
              · rename_i h1; rw [ite_eq_left h1] at h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
                exact ⟨⟨by omega, h.1.2⟩, by omega⟩
              · rename_i h1; rw [ite_eq_right h1] at h
                split
                · rename_i h2; rw [ite_eq_left h2] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
                  refine ⟨by omega, ?_⟩
                  have := ih _ h.2
                  rwa [show n - 1 + 1 = n + 1 - 1 by omega] at this
                · rename_i h2; rw [ite_eq_right h2] at h; exact ih _ h
          exact mono cs n hc.2
        apply dOp_mono
        · exact ih (n + 1) hc' Q hQ P hP F Y hF hY
        · intro _ j
          rw [← hQ 0 fun w => vc Φ cs w j]
          refine ih n hc.2 (fun t => Q (t + 1)) (fun t => hQ (t + 1)) (fun t => P (t + 1))
            (fun t => hP (t + 1)) F.tail Y.tail hF.tail (fun k hk => ?_) j
          rw [tail_getD, show n - 1 - k = n + 1 - 1 - (k + 1) by omega]
          exact hY (k + 1) (by omega)
        · intro h; exact (hx h).elim
      · rw [ite_eq_right hb] at hc
        apply dOp_mono
        · exact ih n hc Q hQ P hP F Y hF hY
        · intro h; exact (hb h).elim
        · intro h; exact (hx h).elim

end Chess.R5
