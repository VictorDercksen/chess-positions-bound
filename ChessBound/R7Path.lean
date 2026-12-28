import ChessBound.R7Step
import ChessBound.R5Shape
/-!
# The value of one shape in files with states

As `R5Path`: the value of the files is a sum over the contents of the squares; a path through states and digits gives a lower bound for the
part of one shape.
-/

namespace Chess.R7
open Count R5 R6

/-! ## Parts of the value -/

/-- Part of a term that belongs to the contents `y`; `P`, `Q` are the values with a white and a black pawn. -/
def tpart (p : Km) (tm : Tm) (y : Sh) (A P Q : Nat → Nat) (i : Nat) : Nat :=
  if tm.pw then cst (tm.c p) y (fun _ => 0) P (if tm.sp then fun _ => 0 else Q) i else cst (tm.c p) y A (fun _ => 0) (fun _ => 0) i

theorem dOp_x (p : Km) (e : Nat) (A B X X' : Nat → Nat) (i : Nat) : dOp (cP p e) A B X i = dOp (cP p e) A B X' i := by
  cases p <;> rfl

theorem dOp_zero (c : Cell) (A : Nat → Nat) (i : Nat) : dOp c A (fun _ => 0) (fun _ => 0) i =
    S allSh fun y => cst c y A (fun _ => 0) (fun _ => 0) i := by
  have := dOp_split c A (fun _ => 0) (fun _ => 0) i
  simpa using this

theorem val_split (p : Km) (tm : Tm) (A P Q : Nat → Nat) (i : Nat) :
    tm.val p A (fun j => P j + Q j) P i = S allSh fun y => tpart p tm y A P Q i := by
  cases tm with
  | pn e j =>
    simp only [Tm.val, tpart, Tm.pw, Tm.sp, Tm.c, ite_true, Bool.false_eq_true, ite_false]
    rw [← dOp_split]; exact dOp_x _ _ _ _ _ _ _
  | wp e j =>
    simp only [Tm.val, tpart, Tm.pw, Tm.sp, Tm.c, ite_true]
    rw [← dOp_split]; exact dOp_x _ _ _ _ _ _ _
  | _ => simp only [Tm.val, tpart, Tm.pw, Tm.c, Bool.false_eq_true, ite_false]; exact dOp_zero _ _ _

theorem S_tpart {α : Type} (l : List α) (p : Km) (tm : Tm) (y : Sh) (A P Q : α → Nat → Nat) (i : Nat) :
    S l (fun a => tpart p tm y (A a) (P a) (Q a) i) =
      tpart p tm y (fun j => S l fun a => A a j) (fun j => S l fun a => P a j) (fun j => S l fun a => Q a j) i := by
  unfold tpart
  split
  · rw [S_cst]
    congr 1
    · funext j; exact S_zero l
    · funext j; split
      · exact S_zero l
      · rfl
  · rw [S_cst]
    congr 1 <;> funext j <;> exact S_zero l

/-- Part of the value of the cells that belongs to the contents `ys`. -/
def vp7 (Φ : List Bool → Fn) : List Cl → List Sh → List Bool → Fn
  | [], _, w => Φ w
  | _ :: _, [], _ => fun _ _ => 0
  | c :: cs, y :: ys, w => fun j i => S (c.tm j) fun tm =>
      tpart c.p tm y (vp7 Φ cs ys w tm.j) (vp7 Φ cs ys (w ++ [true]) tm.j) (vp7 Φ cs ys (w ++ [false]) tm.j) i

theorem vc7_eq (Φ : List Bool → Fn) (cs : List Cl) (w : List Bool) (j i : Nat) :
    vc7 Φ cs w j i = S (pi (List.replicate cs.length allSh)) fun ys => vp7 Φ cs ys w j i := by
  induction cs generalizing w j i with
  | nil => simp [vc7, vp7, pi]
  | cons c cs ih =>
    simp only [vc7, dCl, List.length_cons, List.replicate_succ, S_pi_cons, vp7]
    have h1 : ∀ tm : Tm, tm.val c.p (vc7 Φ cs w tm.j) (fun i => vc7 Φ cs (w ++ [true]) tm.j i + vc7 Φ cs (w ++ [false]) tm.j i)
        (vc7 Φ cs (w ++ [true]) tm.j) i = S allSh fun y => S (pi (List.replicate cs.length allSh)) fun ys =>
          tpart c.p tm y (vp7 Φ cs ys w tm.j) (vp7 Φ cs ys (w ++ [true]) tm.j) (vp7 Φ cs ys (w ++ [false]) tm.j) i := by
      intro tm
      rw [val_split]
      apply S_congr; intro y _
      rw [S_tpart]
      congr 1 <;> funext i <;> exact ih _ _ _
    simp only [h1]
    rw [S_comm]
    apply S_congr; intro y _
    rw [S_comm]

theorem S_vp7 {α : Type} (l : List α) (Φ : α → List Bool → Fn) (cs : List Cl) (ys : List Sh) (w : List Bool) (j i : Nat) :
    S l (fun a => vp7 (Φ a) cs ys w j i) = vp7 (fun w j i => S l fun a => Φ a w j i) cs ys w j i := by
  induction cs generalizing ys w j i with
  | nil => rfl
  | cons c cs ih => cases ys with
    | nil => simp [vp7, S_zero]
    | cons y ys =>
      simp only [vp7]
      rw [S_comm]
      apply S_congr; intro tm _
      rw [S_tpart]
      congr 1 <;> funext i <;> exact ih _ _ _ _

/-- Part of the value of a file. -/
def fp7 (f : Fr) (ys : List Sh) (Φ : List Bool → Fn) (j i : Nat) : Nat :=
  S (f.inn.getD j []) fun s =>
    if f.kg then dOut (vp7 (fun w s => dIn (f.o (Φ w) s)) f.cs ys [] s) i else vp7 (fun w => f.o (Φ w)) f.cs ys [] s i

theorem fv7_eq (f : Fr) (hc : f.cs.length = 8) (Φ : List Bool → Fn) (j i : Nat) : fv7 f Φ j i = S Cols fun ys => fp7 f ys Φ j i := by
  unfold fv7 fp7 Cols
  rw [S_comm]
  apply S_congr; intro s _
  split
  · rw [S_dOut]
    refine congrArg (fun g => dOut g i) (funext fun i => ?_)
    rw [vc7_eq, hc]
  · rw [vc7_eq, hc]

theorem S_fp7 {α : Type} (l : List α) (f : Fr) (ys : List Sh) (Φ : α → List Bool → Fn) (j i : Nat) :
    S l (fun a => fp7 f ys (Φ a) j i) = fp7 f ys (fun w j i => S l fun a => Φ a w j i) j i := by
  unfold fp7
  rw [S_comm]
  apply S_congr; intro s _
  split
  · rw [S_dOut]
    refine congrArg (fun g => dOut g i) (funext fun i => ?_)
    rw [S_vp7]
    refine congrArg (fun Φ => vp7 Φ f.cs ys [] s i) (funext fun w => funext fun s => funext fun i => ?_)
    rw [S_dIn]
    refine congrArg (fun g => dIn g i) (funext fun i => ?_)
    exact Fr.S_o _ _ _ _ _
  · rw [S_vp7]
    refine congrArg (fun Φ => vp7 Φ f.cs ys [] s i) (funext fun w => funext fun s => funext fun i => ?_)
    exact Fr.S_o _ _ _ _ _

/-- Part of the value of the last `k` files that belongs to the contents `R`. -/
def bp7 (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → List (List Sh) → PS → Fn
  | 0, _, π => fun _ i => H π i
  | _ + 1, [], _ => fun _ _ => 0
  | k + 1, ys :: R, π => fp7 (fl (7 - k)) ys fun w => bp7 H fl k R (act (7 - k) π w)

theorem VF7_eq (H : PS → Nat → Nat) (fl : Nat → Fr) (hl : ∀ d < 8, (fl d).cs.length = 8) (k : Nat) (π : PS) (j i : Nat) :
    VF7 H fl k π j i = S (pi (List.replicate k Cols)) fun R => bp7 H fl k R π j i := by
  induction k generalizing π j i with
  | zero => simp [VF7, bp7, pi]
  | succ k ih =>
    simp only [VF7, bp7, List.replicate_succ, S_pi_cons]
    rw [fv7_eq _ (hl _ (by omega))]
    apply S_congr; intro ys _
    rw [S_fp7]
    refine congrArg (fun Φ => fp7 _ ys Φ j i) (funext fun w => funext fun j => funext fun i => ?_)
    exact ih _ _ _

/-! ## Paths -/

/-- With contents `y`, state `j` and digit `i` receive at least `g` times state `j'` and digit `i'`. -/
def TStep (c : Cl) (y : Sh) (j i j' i' g : Nat) : Prop :=
  ∃ tm ∈ c.tm j, tm.j = j' ∧ ∀ A P Q : Nat → Nat, g * pick y A P Q i' ≤ tpart c.p tm y A P Q i

inductive Pth7 : List Cl → List Sh → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (j i : Nat) : Pth7 [] [] j i j i 1
  | cons {c : Cl} {cs : List Cl} {y : Sh} {ys : List Sh} {j i j' i' j'' i'' g g' : Nat} (h : TStep c y j i j' i' g)
      (h' : Pth7 cs ys j' i' j'' i'' g') : Pth7 (c :: cs) (y :: ys) j i j'' i'' (g * g')

theorem Pth7.ge {cs : List Cl} {ys : List Sh} {j i j' i' g : Nat} (h : Pth7 cs ys j i j' i' g) (Φ : List Bool → Fn) (w : List Bool) :
    g * Φ (w ++ wd ys) j' i' ≤ vp7 Φ cs ys w j i := by
  induction h generalizing w with
  | nil j i => simp [wd, vp7]
  | @cons c cs y ys j i j' i' j'' i'' g g' h h' ih =>
    obtain ⟨tm, h1, h2, h3⟩ := h
    simp only [vp7]
    refine Nat.le_trans ?_ (S_le_of_mem h1 fun tm => tpart c.p tm y (vp7 Φ cs ys w tm.j) (vp7 Φ cs ys (w ++ [true]) tm.j)
      (vp7 Φ cs ys (w ++ [false]) tm.j) i)
    refine Nat.le_trans ?_ (h3 _ _ _)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    subst h2
    cases y with
    | w => have := ih (w ++ [true]); simpa [wd, pick] using this
    | b => have := ih (w ++ [false]); simpa [wd, pick] using this
    | _ => have := ih w; simpa [wd, pick] using this

/-- A file without combinations: from state and digit before it to state and digit behind it. -/
def FPth7 (f : Fr) (ys : List Sh) (j i j' i' g : Nat) : Prop :=
  f.mx = [] ∧ ∃ s ∈ f.inn.getD j [], ∃ s', f.out.getD s' none = some j' ∧
    if f.kg then ∃ v < 2, i % 8 = 7 ∧ ∃ l, l % 8 ≤ 1 ∧ i' = l / 8 * 8 + 7 ∧ Pth7 f.cs ys s (i - 7 + v) s' l g
    else Pth7 f.cs ys s i s' i' g

theorem FPth7.ge {f : Fr} {ys : List Sh} {j i j' i' g : Nat} (h : FPth7 f ys j i j' i' g) (Φ : List Bool → Fn) :
    g * Φ (wd ys) j' i' ≤ fp7 f ys Φ j i := by
  obtain ⟨hm, s, hs, s', ho, h⟩ := h
  have ho' : ∀ N i, f.o N s' i = N j' i := by intro N i; unfold Fr.o; rw [ho, hm]; rfl
  unfold fp7
  refine Nat.le_trans ?_ (S_le_of_mem hs fun s => if f.kg = true then dOut (vp7 (fun w s => dIn (f.o (Φ w) s)) f.cs ys [] s) i
    else vp7 (fun w => f.o (Φ w)) f.cs ys [] s i)
  cases hk : f.kg with
  | false =>
    simp only [hk, Bool.false_eq_true, ite_false] at h ⊢
    have := h.ge (fun w => f.o (Φ w)) []
    rwa [List.nil_append, ho'] at this
  | true =>
    simp only [hk, ite_true] at h ⊢
    obtain ⟨v, hv, h7, l, h1, rfl, hp⟩ := h
    have := hp.ge (fun w s => dIn (f.o (Φ w) s)) []
    simp only [List.nil_append, dIn, h1, ite_true, ho'] at this
    simp only [dOut, h7, ite_true]
    refine Nat.le_trans this ?_
    match v, hv with
    | 0, _ => exact Nat.le_add_right _ _
    | 1, _ => rw [show i - 7 + 1 = i - 6 by omega]; exact Nat.le_add_left _ _

theorem bp7_ge (H : PS → Nat → Nat) (fl : Nat → Fr) (co : Nat → List Sh) (J B g : Nat → Nat) (π : Nat → PS)
    (hπ : ∀ d < 8, π (d + 1) = act d (π d) (wd (co d)))
    (hp : ∀ d < 8, FPth7 (fl d) (co d) (J d) (B d) (J (d + 1)) (B (d + 1)) (g d)) (k : Nat) (hk : k ≤ 8) :
    ((List.range k).map fun j => g (7 - j)).prod * H (π 8) (B 8) ≤
      bp7 H fl k ((List.range k).reverse.map fun j => co (7 - j)) (π (8 - k)) (J (8 - k)) (B (8 - k)) := by
  induction k with
  | zero => simp [bp7]
  | succ k ih =>
    have e1 : (List.range (k + 1)).reverse.map (fun j => co (7 - j)) =
        co (7 - k) :: (List.range k).reverse.map fun j => co (7 - j) := by
      rw [List.range_succ, List.reverse_append]; rfl
    have e2 : ((List.range (k + 1)).map fun j => g (7 - j)).prod =
        ((List.range k).map fun j => g (7 - j)).prod * g (7 - k) := by
      rw [List.range_succ, List.map_append, List.prod_append]; simp
    rw [e1, e2]
    show _ ≤ fp7 (fl (7 - k)) (co (7 - k)) (fun w => bp7 H fl k
      ((List.range k).reverse.map fun j => co (7 - j)) (act (7 - k) (π (8 - (k + 1))) w)) (J (8 - (k + 1))) (B (8 - (k + 1)))
    have h1 := (hp (7 - k) (by omega)).ge fun w => bp7 H fl k ((List.range k).reverse.map fun j => co (7 - j))
      (act (7 - k) (π (7 - k)) w)
    rw [show 8 - (k + 1) = 7 - k by omega]
    refine Nat.le_trans ?_ h1
    have h2 := ih (by omega)
    rw [show 8 - k = 7 - k + 1 by omega, hπ (7 - k) (by omega)] at h2
    have h3 := Nat.mul_le_mul_left (g (7 - k)) h2
    refine Nat.le_trans (Nat.le_of_eq ?_) h3
    ac_rfl

/-- The weighted sum over any selection of shapes is at most the value function; `J u` are the states of the shape `u`. -/
theorem shapes_le7 (F R : Nat) (fl : Nat → Fr) (hl : ∀ d < 8, (fl d).cs.length = 8) (H : PS → Nat → Nat) (Q : List (List Sh) → Bool)
    (g : List (List Sh) → Nat)
    (h : ∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ (u : Nat → Nat → Sh) (J G : Nat → Nat), cols u = l ∧ J 0 = 0 ∧
      (∀ d < 8, FPth7 (fl d) (colOf u d) (J d) (Bix u F R d) (J (d + 1)) (Bix u F R (d + 1)) (G d)) ∧
      g l ≤ ((List.range 8).map G).prod * H (pst u 8) (Bix u F R 8)) :
    S (pi (List.replicate 8 Cols)) (fun l => if Q l then g l else 0) ≤ S (List.range 8) fun s => VF7 H fl 8 ⟨0, 0, 0, 0⟩ 0 s := by
  rw [show (fun s => VF7 H fl 8 ⟨0, 0, 0, 0⟩ 0 s) = fun s => S (pi (List.replicate 8 Cols)) fun l =>
    bp7 H fl 8 l ⟨0, 0, 0, 0⟩ 0 s from funext fun s => VF7_eq H _ hl 8 _ 0 s]
  rw [S_comm]
  apply S_mono
  intro l hl'
  split
  · rename_i hq
    obtain ⟨u, J, G, rfl, h0, h1, h2⟩ := h l hl' hq
    have := bp7_ge H fl (colOf u) J (Bix u F R) G (pst u) (fun d _ => rfl) h1 8 (Nat.le_refl _)
    rw [prod_reverse8] at this
    have e : Bix u F R (8 - 8) = enc (bord u F R 0) := by simp [Bix, offs]
    rw [e, Nat.sub_self, h0] at this
    refine Nat.le_trans (Nat.le_trans h2 this) ?_
    exact S_le_of_mem (List.mem_range.2 (enc_lt _)) fun s => bp7 H fl 8 (cols u) ⟨0, 0, 0, 0⟩ 0 s
  · exact Nat.zero_le _

end Chess.R7
