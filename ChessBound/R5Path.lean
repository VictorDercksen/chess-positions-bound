import ChessBound.R5Geo
import ChessBound.CountCode
/-!
# The value of a shape is part of the value function

The value of the files is a sum over the contents of the squares (`VF_eq`). A path through the digits gives a lower bound
for the part of one shape (`Pth.ge`).
-/

namespace Chess.R5
open Count

/-- Part of `dOp` that belongs to the contents `y` of the cell; `P`, `Q` are the values with a white and a black pawn. -/
def cst (c : Cell) (y : Sh) (A P Q : Nat → Nat) (i : Nat) : Nat :=
  match y with
  | .e => match c with
    | .fr e _ _ => e * A i | .rr _ e _ _ _ => e * A i | .rs _ e _ _ => e * A i
    | .ll _ e _ _ _ => e * A i | .ls _ e _ _ => e * A i | _ => 0
  | .m => match c with
    | .fr _ o _ => o * A (i + 8)
    | .rr t _ o w _ => if cl t i then o * A (i + 8) else w * A (i - 2 ^ t + 8)
    | .rs t _ o w => if cl t i then o * A (i + 8) else w * A (i - 2 ^ t + 8)
    | .ll t _ o w _ => if cl t i then o * A (i + 8) + w * A (i + 8 + 2 ^ t) else 0
    | .ls t _ o w => if cl t i then o * A (i + 8) + w * A (i + 8 + 2 ^ t) else 0
    | _ => 0
  | .w => pwn c P true i
  | .b => pwn c Q false i
  | .x => match c with
    | .dk => A i
    | .dr t => if cl t i then A i else A (i - 2 ^ t)
    | .dl t => if cl t i then A i + A (i + 2 ^ t) else 0
    | _ => 0
  | .o => match c with
    | .mk => if i % 8 = 1 then A i else 0
    | _ => 0
where pwn (c : Cell) (P : Nat → Nat) (wh : Bool) (i : Nat) : Nat :=
  match c with
  | .fr e _ pw => if pw then e * P i else 0
  | .rr t e _ _ pw => if pw then (if cl t i then e * P i else e * P (i - 2 ^ t)) else 0
  | .rs t e _ _ => if wh then (if cl t i then e * P i else e * P (i - 2 ^ t)) else 0
  | .ll t e _ _ pw => if pw then (if cl t i then e * (P i + P (i + 2 ^ t)) else 0) else 0
  | .ls t e _ _ => if wh then (if cl t i then e * (P i + P (i + 2 ^ t)) else 0) else 0
  | _ => 0

theorem dOp_split (c : Cell) (A P Q : Nat → Nat) (i : Nat) :
    dOp c A (fun j => P j + Q j) P i = S allSh fun y => cst c y A P Q i := by
  simp only [allSh, S_cons, S_nil, cst]
  cases c with
  | fr e o pw => cases pw <;> simp [dOp, cst.pwn, Nat.mul_add] <;> omega
  | rr t e o w pw => cases pw <;> simp only [dOp, cst.pwn] <;> split <;> simp [Nat.mul_add] <;> omega
  | rs t e o w => simp only [dOp, cst.pwn]; split <;> simp <;> omega
  | ll t e o w pw => cases pw <;> simp only [dOp, cst.pwn] <;> split <;> simp [Nat.mul_add] <;> omega
  | ls t e o w => simp only [dOp, cst.pwn]; split <;> simp [Nat.mul_add] <;> omega
  | dk => simp [dOp, cst.pwn]
  | dr t => simp [dOp, cst.pwn]
  | dl t => simp [dOp, cst.pwn]
  | mk => simp [dOp, cst.pwn]

theorem S_cst {α : Type} (l : List α) (c : Cell) (y : Sh) (A P Q : α → Nat → Nat) (i : Nat) :
    S l (fun a => cst c y (A a) (P a) (Q a) i) =
      cst c y (fun j => S l fun a => A a j) (fun j => S l fun a => P a j) (fun j => S l fun a => Q a j) i := by
  have pw : ∀ (P : α → Nat → Nat) wh, S l (fun a => cst.pwn c (P a) wh i) =
      cst.pwn c (fun j => S l fun a => P a j) wh i := by
    intro P wh
    cases c with
    | fr e o pw => cases pw <;> simp [cst.pwn, S_mul_left, S_zero]
    | rr t e o w pw => cases pw <;> by_cases h : cl t i = true <;> simp [cst.pwn, h, S_mul_left, S_zero]
    | rs t e o w => cases wh <;> by_cases h : cl t i = true <;> simp [cst.pwn, h, S_mul_left, S_zero]
    | ll t e o w pw => cases pw <;> by_cases h : cl t i = true <;> simp [cst.pwn, h, S_mul_left, S_add, S_zero]
    | ls t e o w => cases wh <;> by_cases h : cl t i = true <;> simp [cst.pwn, h, S_mul_left, S_add, S_zero]
    | _ => simp [cst.pwn, S_zero]
  cases y with
  | w => exact pw P true
  | b => exact pw Q false
  | e => cases c <;> simp [cst, S_mul_left, S_zero]
  | m => cases c with
    | rr t _ _ _ _ => by_cases h : cl t i = true <;> simp [cst, h, S_mul_left]
    | rs t _ _ _ => by_cases h : cl t i = true <;> simp [cst, h, S_mul_left]
    | ll t _ _ _ _ => by_cases h : cl t i = true <;> simp [cst, h, S_mul_left, S_add, S_zero]
    | ls t _ _ _ => by_cases h : cl t i = true <;> simp [cst, h, S_mul_left, S_add, S_zero]
    | _ => simp [cst, S_mul_left, S_zero]
  | x => cases c with
    | dr t => by_cases h : cl t i = true <;> simp [cst, h]
    | dl t => by_cases h : cl t i = true <;> simp [cst, h, S_add, S_zero]
    | _ => simp [cst, S_zero]
  | o => cases c with
    | mk => by_cases h : i % 8 = 1 <;> simp [cst, h, S_zero]
    | _ => simp [cst, S_zero]

/-- Part of the value of a file that belongs to the contents `ys`. -/
def vp (Φ : List Bool → Nat → Nat) : List Cell → List Sh → List Bool → Nat → Nat
  | [], _, w, i => Φ w i
  | _ :: _, [], _, _ => 0
  | c :: cs, y :: ys, w, i => cst c y (vp Φ cs ys w) (vp Φ cs ys (w ++ [true])) (vp Φ cs ys (w ++ [false])) i

theorem vc_eq (Φ : List Bool → Nat → Nat) (cs : List Cell) (w : List Bool) (i : Nat) :
    vc Φ cs w i = S (pi (List.replicate cs.length allSh)) fun ys => vp Φ cs ys w i := by
  induction cs generalizing w i with
  | nil => simp [vc, vp, pi]
  | cons c cs ih =>
    simp only [vc, List.length_cons, List.replicate_succ, S_pi_cons, vp]
    rw [dOp_split]
    apply S_congr; intro y _
    rw [S_cst]
    congr 1 <;> funext j <;> exact ih _ _

theorem S_vp {α : Type} (l : List α) (Φ : α → List Bool → Nat → Nat) (cs : List Cell) (ys : List Sh)
    (w : List Bool) (i : Nat) :
    S l (fun a => vp (Φ a) cs ys w i) = vp (fun w j => S l fun a => Φ a w j) cs ys w i := by
  induction cs generalizing ys w i with
  | nil => rfl
  | cons c cs ih => cases ys with
    | nil => simp [vp, S_zero]
    | cons y ys =>
      simp only [vp]
      rw [S_cst]
      congr 1 <;> funext j <;> exact ih _ _ _

/-- The same for a file with or without `M`'s king. -/
def fp (k : Bool) (cs : List Cell) (ys : List Sh) (Φ : List Bool → Nat → Nat) (i : Nat) : Nat :=
  if k then dOut (vp (fun w => dIn (Φ w)) cs ys []) i else vp Φ cs ys [] i

theorem S_dOut {α : Type} (l : List α) (A : α → Nat → Nat) (i : Nat) :
    S l (fun a => dOut (A a) i) = dOut (fun j => S l fun a => A a j) i := by
  unfold dOut; split
  · exact S_add _ _ _
  · exact S_zero l

theorem fileVal_eq (k : Bool) (cs : List Cell) (hc : cs.length = 8) (Φ : List Bool → Nat → Nat) (i : Nat) :
    fileVal k cs Φ i = S Cols fun ys => fp k cs ys Φ i := by
  unfold fileVal fp Cols
  cases k with
  | true =>
    simp only [ite_true]
    rw [S_dOut]
    refine congrArg (fun f => dOut f i) (funext fun j => ?_)
    rw [vc_eq, hc]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [vc_eq, hc]

theorem S_fp {α : Type} (l : List α) (k : Bool) (cs : List Cell) (ys : List Sh) (Φ : α → List Bool → Nat → Nat)
    (i : Nat) : S l (fun a => fp k cs ys (Φ a) i) = fp k cs ys (fun w j => S l fun a => Φ a w j) i := by
  unfold fp
  cases k with
  | true =>
    simp only [ite_true]
    rw [S_dOut]
    congr 1; funext j
    rw [S_vp]
    congr 1; funext w j
    exact S_dIn _ _ _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact S_vp _ _ _ _ _ _

/-- Part of the value of the last `k` files that belongs to the contents `R`. -/
def bp (H : PS → Nat → Nat) (fl : Nat → Bool × List Cell) : Nat → List (List Sh) → PS → Nat → Nat
  | 0, _, π, i => H π i
  | _ + 1, [], _, _ => 0
  | k + 1, ys :: R, π, i => fp (fl (7 - k)).1 (fl (7 - k)).2 ys (fun w => bp H fl k R (act (7 - k) π w)) i

theorem VF_eq (H : PS → Nat → Nat) (fl : Nat → Bool × List Cell) (hl : ∀ d, (fl d).2.length = 8) (k : Nat)
    (π : PS) (i : Nat) : VF H fl k π i = S (pi (List.replicate k Cols)) fun R => bp H fl k R π i := by
  induction k generalizing π i with
  | zero => simp [VF, bp, pi]
  | succ k ih =>
    simp only [VF, bp, List.replicate_succ, S_pi_cons]
    rw [fileVal_eq _ _ (hl _)]
    apply S_congr; intro ys _
    rw [S_fp]
    congr 1; funext w j
    exact ih _ _

/-! ## Paths -/

/-- Pawns of a column, from rank 1 upwards. -/
def wd (ys : List Sh) : List Bool := ys.filterMap fun y => match y with | .w => some true | .b => some false | _ => none

/-- The value after the contents `y`. -/
def pick (y : Sh) (A P Q : Nat → Nat) : Nat → Nat := match y with | .w => P | .b => Q | _ => A

/-- With contents `y`, digit `i` receives at least `g` times digit `j`. -/
def Trans (c : Cell) (y : Sh) (i j g : Nat) : Prop := ∀ A P Q : Nat → Nat, g * pick y A P Q j ≤ cst c y A P Q i

inductive Pth : List Cell → List Sh → Nat → Nat → Nat → Prop
  | nil (i : Nat) : Pth [] [] i i 1
  | cons {c : Cell} {cs : List Cell} {y : Sh} {ys : List Sh} {i j l g g' : Nat} (h : Trans c y i j g)
      (h' : Pth cs ys j l g') : Pth (c :: cs) (y :: ys) i l (g * g')

theorem Pth.ge {cs : List Cell} {ys : List Sh} {i l g : Nat} (h : Pth cs ys i l g) (Φ : List Bool → Nat → Nat)
    (w : List Bool) : g * Φ (w ++ wd ys) l ≤ vp Φ cs ys w i := by
  induction h generalizing w with
  | nil i => simp [wd, vp]
  | @cons c cs y ys i j l g g' h h' ih =>
    simp only [vp]
    refine Nat.le_trans ?_ (h _ _ _)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    cases y with
    | w => have := ih (w ++ [true]); simpa [wd, pick] using this
    | b => have := ih (w ++ [false]); simpa [wd, pick] using this
    | _ => have := ih w; simpa [wd, pick] using this

/-- A file: from digit `i` before it to digit `l` after it. -/
def FPth (k : Bool) (cs : List Cell) (ys : List Sh) (i l g : Nat) : Prop :=
  if k then ∃ v < 2, i % 8 = 7 ∧ ∃ l', l' % 8 ≤ 1 ∧ l = l' / 8 * 8 + 7 ∧ Pth cs ys (i - 7 + v) l' g
  else Pth cs ys i l g

theorem FPth.ge {k : Bool} {cs : List Cell} {ys : List Sh} {i l g : Nat} (h : FPth k cs ys i l g)
    (Φ : List Bool → Nat → Nat) : g * Φ (wd ys) l ≤ fp k cs ys Φ i := by
  cases k with
  | false =>
    simp only [FPth, Bool.false_eq_true, ite_false] at h
    simpa [fp] using h.ge Φ []
  | true =>
    simp only [FPth, ite_true] at h
    obtain ⟨v, hv, h7, l', h1, rfl, hp⟩ := h
    have := hp.ge (fun w => dIn (Φ w)) []
    simp only [List.nil_append, dIn, h1, ite_true] at this
    simp only [fp, ite_true, dOut, h7]
    refine Nat.le_trans this ?_
    match v, hv with
    | 0, _ => exact Nat.le_add_right _ _
    | 1, _ => rw [show i - 7 + 1 = i - 6 by omega]; exact Nat.le_add_left _ _

/-- All files from file `8 - k` on. -/
theorem bp_ge (H : PS → Nat → Nat) (fl : Nat → Bool × List Cell) (co : Nat → List Sh) (B g : Nat → Nat) (π : Nat → PS)
    (hπ : ∀ d < 8, π (d + 1) = act d (π d) (wd (co d)))
    (hp : ∀ d < 8, FPth (fl d).1 (fl d).2 (co d) (B d) (B (d + 1)) (g d)) (k : Nat) (hk : k ≤ 8) :
    ((List.range k).map fun j => g (7 - j)).prod * H (π 8) (B 8) ≤
      bp H fl k ((List.range k).reverse.map fun j => co (7 - j)) (π (8 - k)) (B (8 - k)) := by
  induction k with
  | zero => simp [bp]
  | succ k ih =>
    have e1 : (List.range (k + 1)).reverse.map (fun j => co (7 - j)) =
        co (7 - k) :: (List.range k).reverse.map fun j => co (7 - j) := by
      rw [List.range_succ, List.reverse_append]; rfl
    have e2 : ((List.range (k + 1)).map fun j => g (7 - j)).prod =
        ((List.range k).map fun j => g (7 - j)).prod * g (7 - k) := by
      rw [List.range_succ, List.map_append, List.prod_append]; simp
    rw [e1, e2]
    show _ ≤ fp (fl (7 - k)).1 (fl (7 - k)).2 (co (7 - k)) (fun w => bp H fl k
      ((List.range k).reverse.map fun j => co (7 - j)) (act (7 - k) (π (8 - (k + 1))) w)) (B (8 - (k + 1)))
    have h1 := (hp (7 - k) (by omega)).ge fun w => bp H fl k ((List.range k).reverse.map fun j => co (7 - j))
      (act (7 - k) (π (7 - k)) w)
    rw [show 8 - (k + 1) = 7 - k by omega]
    refine Nat.le_trans ?_ h1
    have h2 := ih (by omega)
    rw [show 8 - k = 7 - k + 1 by omega, hπ (7 - k) (by omega)] at h2
    have h3 := Nat.mul_le_mul_left (g (7 - k)) h2
    refine Nat.le_trans (Nat.le_of_eq ?_) h3
    ac_rfl

end Chess.R5
