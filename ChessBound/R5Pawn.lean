import ChessBound.R5Step
import ChessBound.KAuto
/-!
# Pawn states and their numbering

A pawn state consists of the numbers of white and black pawns, the number of facing pairs and the state of the automaton
`kA5`. States with the same possible continuations share one number. `StepOK` says that a table of targets fits.
-/

namespace Chess.R5
open Count

structure PS where
  (a b f q : Nat)
  deriving DecidableEq, Repr

def bc : Bool → Color | true => .white | false => .black

/-- Matched pairs, from rank 1 upwards: (unmatched white pawns, pairs). -/
def mstep : Nat × Nat → Bool → Nat × Nat
  | (w, m), true => (w + 1, m)
  | (w + 1, m), false => (w, m + 1)
  | st, false => st

/-- Class for the automaton, white pawns, black pawns, pairs of a word. -/
structure Gp where
  (k w b m : Nat)
  deriving DecidableEq, Repr

def grp (w : List Bool) : Gp :=
  ⟨ccls (wcode (w.map bc)), w.countP (· = true), w.countP (· = false), (w.foldl mstep (0, 0)).2⟩

def actG (d : Nat) (π : PS) (g : Gp) : PS :=
  ⟨π.a + g.w, π.b + g.b, π.f + g.m, kA5.step d π.q g.k⟩

/-- State after file `d` with the pawns `w`. -/
def act (d : Nat) (π : PS) (w : List Bool) : PS := actG d π (grp w)

def PS.dead (π : PS) : Prop := 8 < π.a ∨ 8 < π.b

/-- Value of the last `k` files; `fl d` tells whether `M`'s king stands on file `d`, and its cells; `H` is the value at the end. -/
def VF (H : PS → Nat → Nat) (fl : Nat → Bool × List Cell) : Nat → PS → Nat → Nat
  | 0, π, i => H π i
  | k + 1, π, i => fileVal (fl (7 - k)).1 (fl (7 - k)).2 (fun w => VF H fl k (act (7 - k) π w)) i

theorem vc_zero (cs : List Cell) (Φ : List Bool → Nat → Nat) (h : ∀ w i, Φ w i = 0) (w : List Bool) (i : Nat) :
    vc Φ cs w i = 0 := by
  induction cs generalizing w i with
  | nil => exact h w i
  | cons c cs ih =>
    have h0 := dOp_smul c 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) i
    simp only [Nat.zero_mul] at h0
    simp only [vc]
    rw [show vc Φ cs w = fun _ => 0 from funext (ih w), show vc Φ cs (w ++ [true]) = fun _ => 0 from
      funext (ih _), show vc Φ cs (w ++ [false]) = fun _ => 0 from funext (ih _)]
    exact h0

theorem VF_dead {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (fl : Nat → Bool × List Cell)
    (k : Nat) (π : PS) (h : π.dead) (i : Nat) : VF H fl k π i = 0 := by
  induction k generalizing π i with
  | zero => exact hH π h i
  | succ k ih =>
    have h1 : ∀ w i, VF H fl k (act (7 - k) π w) i = 0 := by
      intro w i
      refine ih _ ?_ i
      simp only [PS.dead, act, actG] at *
      omega
    simp only [VF, fileVal]
    split
    · unfold dOut
      rw [vc_zero _ _ (fun w i => by unfold dIn; rw [h1, ite_self]),
        vc_zero _ _ (fun w i => by unfold dIn; rw [h1, ite_self])]
      split <;> rfl
    · exact vc_zero _ _ h1 _ _

/-! ## Groups of words -/

/-- `gs` lists the groups in `l` with their multiplicities. -/
def isGroups (l : List Gp) (gs : List (Nat × Gp)) : Bool :=
  decide ((gs.map (·.2)).Nodup) && gs.all (fun y => Nat.beq (l.countP (· = y.2)) y.1) &&
    l.all fun g => (gs.map (·.2)).contains g

theorem S_groups {l : List Gp} {gs : List (Nat × Gp)} (h : isGroups l gs = true) (F : Gp → Nat) :
    S l F = S gs fun y => y.1 * F y.2 := by
  simp only [isGroups, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := S_group l (gs.map (·.2)) h1 id (fun _ => 1) F (fun a ha => .inl (h3 a ha))
  simp only [Nat.one_mul, id] at h4
  rw [h4, S_map]
  apply S_congr
  intro y hy
  rw [← Nat.eq_of_beq_eq_true (h2 y hy), countP_eq_S]
  congr 1
  apply S_congr; intro a _; simp

/-- Groups of the words of length `k`. -/
def GN : List (List (Nat × Gp)) := 
  [[(1, ⟨0, 0, 0, 0⟩)],
  [(1, ⟨2, 1, 0, 0⟩), (1, ⟨1, 0, 1, 0⟩)],
  [(1, ⟨6, 2, 0, 0⟩), (1, ⟨5, 1, 1, 1⟩), (1, ⟨4, 1, 1, 0⟩), (1, ⟨3, 0, 2, 0⟩)],
  [(1, ⟨12, 3, 0, 0⟩), (2, ⟨11, 2, 1, 1⟩), (2, ⟨9, 1, 2, 1⟩), (1, ⟨10, 2, 1, 0⟩), (1, ⟨8, 1, 2, 0⟩), (1, ⟨7, 0, 3, 0⟩)],
  [(1, ⟨13, 4, 0, 0⟩), (3, ⟨12, 3, 1, 1⟩), (2, ⟨14, 2, 2, 2⟩), (3, ⟨14, 2, 2, 1⟩), (3, ⟨7, 1, 3, 1⟩), (1, ⟨13, 3, 1, 0⟩), (1, ⟨13, 2, 2, 0⟩), (1, ⟨13, 1, 3, 0⟩), (1, ⟨13, 0, 4, 0⟩)],
  [(1, ⟨13, 5, 0, 0⟩), (4, ⟨13, 4, 1, 1⟩), (5, ⟨13, 3, 2, 2⟩), (5, ⟨13, 2, 3, 2⟩), (4, ⟨13, 3, 2, 1⟩), (4, ⟨13, 2, 3, 1⟩), (4, ⟨13, 1, 4, 1⟩), (1, ⟨13, 4, 1, 0⟩), (1, ⟨13, 3, 2, 0⟩), (1, ⟨13, 2, 3, 0⟩), (1, ⟨13, 1, 4, 0⟩), (1, ⟨13, 0, 5, 0⟩)],
  [(1, ⟨13, 6, 0, 0⟩), (5, ⟨13, 5, 1, 1⟩), (9, ⟨13, 4, 2, 2⟩), (5, ⟨13, 3, 3, 3⟩), (9, ⟨13, 3, 3, 2⟩), (9, ⟨13, 2, 4, 2⟩), (5, ⟨13, 4, 2, 1⟩), (5, ⟨13, 3, 3, 1⟩), (5, ⟨13, 2, 4, 1⟩), (5, ⟨13, 1, 5, 1⟩), (1, ⟨13, 5, 1, 0⟩), (1, ⟨13, 4, 2, 0⟩), (1, ⟨13, 3, 3, 0⟩), (1, ⟨13, 2, 4, 0⟩), (1, ⟨13, 1, 5, 0⟩), (1, ⟨13, 0, 6, 0⟩)]]

/-- Groups of the words of length `j + 1 + t` with a white pawn after `j` letters. -/
def GX : List (List (List (Nat × Gp))) := 
  [[[(1, ⟨2, 1, 0, 0⟩)],
   [(1, ⟨6, 2, 0, 0⟩), (1, ⟨5, 1, 1, 1⟩)],
   [(1, ⟨12, 3, 0, 0⟩), (2, ⟨11, 2, 1, 1⟩), (1, ⟨9, 1, 2, 1⟩)],
   [(1, ⟨13, 4, 0, 0⟩), (3, ⟨12, 3, 1, 1⟩), (2, ⟨14, 2, 2, 2⟩), (1, ⟨14, 2, 2, 1⟩), (1, ⟨7, 1, 3, 1⟩)],
   [(1, ⟨13, 5, 0, 0⟩), (4, ⟨13, 4, 1, 1⟩), (5, ⟨13, 3, 2, 2⟩), (3, ⟨13, 2, 3, 2⟩), (1, ⟨13, 3, 2, 1⟩), (1, ⟨13, 2, 3, 1⟩), (1, ⟨13, 1, 4, 1⟩)],
   [(1, ⟨13, 6, 0, 0⟩), (5, ⟨13, 5, 1, 1⟩), (9, ⟨13, 4, 2, 2⟩), (5, ⟨13, 3, 3, 3⟩), (4, ⟨13, 3, 3, 2⟩), (4, ⟨13, 2, 4, 2⟩), (1, ⟨13, 4, 2, 1⟩), (1, ⟨13, 3, 3, 1⟩), (1, ⟨13, 2, 4, 1⟩), (1, ⟨13, 1, 5, 1⟩)]],
  [[(1, ⟨6, 2, 0, 0⟩), (1, ⟨4, 1, 1, 0⟩)],
   [(1, ⟨12, 3, 0, 0⟩), (1, ⟨11, 2, 1, 1⟩), (1, ⟨9, 1, 2, 1⟩), (1, ⟨10, 2, 1, 0⟩)],
   [(1, ⟨13, 4, 0, 0⟩), (2, ⟨12, 3, 1, 1⟩), (1, ⟨14, 2, 2, 2⟩), (2, ⟨14, 2, 2, 1⟩), (1, ⟨7, 1, 3, 1⟩), (1, ⟨13, 3, 1, 0⟩)],
   [(1, ⟨13, 5, 0, 0⟩), (3, ⟨13, 4, 1, 1⟩), (3, ⟨13, 3, 2, 2⟩), (3, ⟨13, 2, 3, 2⟩), (3, ⟨13, 3, 2, 1⟩), (1, ⟨13, 2, 3, 1⟩), (1, ⟨13, 1, 4, 1⟩), (1, ⟨13, 4, 1, 0⟩)],
   [(1, ⟨13, 6, 0, 0⟩), (4, ⟨13, 5, 1, 1⟩), (6, ⟨13, 4, 2, 2⟩), (3, ⟨13, 3, 3, 3⟩), (6, ⟨13, 3, 3, 2⟩), (4, ⟨13, 2, 4, 2⟩), (4, ⟨13, 4, 2, 1⟩), (1, ⟨13, 3, 3, 1⟩), (1, ⟨13, 2, 4, 1⟩), (1, ⟨13, 1, 5, 1⟩), (1, ⟨13, 5, 1, 0⟩)]],
  [[(1, ⟨12, 3, 0, 0⟩), (1, ⟨11, 2, 1, 1⟩), (1, ⟨10, 2, 1, 0⟩), (1, ⟨8, 1, 2, 0⟩)],
   [(1, ⟨13, 4, 0, 0⟩), (2, ⟨12, 3, 1, 1⟩), (1, ⟨14, 2, 2, 2⟩), (1, ⟨14, 2, 2, 1⟩), (1, ⟨7, 1, 3, 1⟩), (1, ⟨13, 3, 1, 0⟩), (1, ⟨13, 2, 2, 0⟩)],
   [(1, ⟨13, 5, 0, 0⟩), (3, ⟨13, 4, 1, 1⟩), (3, ⟨13, 3, 2, 2⟩), (2, ⟨13, 2, 3, 2⟩), (2, ⟨13, 3, 2, 1⟩), (2, ⟨13, 2, 3, 1⟩), (1, ⟨13, 1, 4, 1⟩), (1, ⟨13, 4, 1, 0⟩), (1, ⟨13, 3, 2, 0⟩)],
   [(1, ⟨13, 6, 0, 0⟩), (4, ⟨13, 5, 1, 1⟩), (6, ⟨13, 4, 2, 2⟩), (3, ⟨13, 3, 3, 3⟩), (4, ⟨13, 3, 3, 2⟩), (4, ⟨13, 2, 4, 2⟩), (3, ⟨13, 4, 2, 1⟩), (3, ⟨13, 3, 3, 1⟩), (1, ⟨13, 2, 4, 1⟩), (1, ⟨13, 1, 5, 1⟩), (1, ⟨13, 5, 1, 0⟩), (1, ⟨13, 4, 2, 0⟩)]],
  [[(1, ⟨13, 4, 0, 0⟩), (2, ⟨12, 3, 1, 1⟩), (2, ⟨14, 2, 2, 1⟩), (1, ⟨13, 3, 1, 0⟩), (1, ⟨13, 2, 2, 0⟩), (1, ⟨13, 1, 3, 0⟩)],
   [(1, ⟨13, 5, 0, 0⟩), (3, ⟨13, 4, 1, 1⟩), (2, ⟨13, 3, 2, 2⟩), (2, ⟨13, 2, 3, 2⟩), (3, ⟨13, 3, 2, 1⟩), (1, ⟨13, 2, 3, 1⟩), (1, ⟨13, 1, 4, 1⟩), (1, ⟨13, 4, 1, 0⟩), (1, ⟨13, 3, 2, 0⟩), (1, ⟨13, 2, 3, 0⟩)],
   [(1, ⟨13, 6, 0, 0⟩), (4, ⟨13, 5, 1, 1⟩), (5, ⟨13, 4, 2, 2⟩), (2, ⟨13, 3, 3, 3⟩), (5, ⟨13, 3, 3, 2⟩), (3, ⟨13, 2, 4, 2⟩), (4, ⟨13, 4, 2, 1⟩), (2, ⟨13, 3, 3, 1⟩), (2, ⟨13, 2, 4, 1⟩), (1, ⟨13, 1, 5, 1⟩), (1, ⟨13, 5, 1, 0⟩), (1, ⟨13, 4, 2, 0⟩), (1, ⟨13, 3, 3, 0⟩)]],
  [[(1, ⟨13, 5, 0, 0⟩), (3, ⟨13, 4, 1, 1⟩), (2, ⟨13, 3, 2, 2⟩), (3, ⟨13, 3, 2, 1⟩), (3, ⟨13, 2, 3, 1⟩), (1, ⟨13, 4, 1, 0⟩), (1, ⟨13, 3, 2, 0⟩), (1, ⟨13, 2, 3, 0⟩), (1, ⟨13, 1, 4, 0⟩)],
   [(1, ⟨13, 6, 0, 0⟩), (4, ⟨13, 5, 1, 1⟩), (5, ⟨13, 4, 2, 2⟩), (2, ⟨13, 3, 3, 3⟩), (3, ⟨13, 3, 3, 2⟩), (3, ⟨13, 2, 4, 2⟩), (4, ⟨13, 4, 2, 1⟩), (4, ⟨13, 3, 3, 1⟩), (1, ⟨13, 2, 4, 1⟩), (1, ⟨13, 1, 5, 1⟩), (1, ⟨13, 5, 1, 0⟩), (1, ⟨13, 4, 2, 0⟩), (1, ⟨13, 3, 3, 0⟩), (1, ⟨13, 2, 4, 0⟩)]],
  [[(1, ⟨13, 6, 0, 0⟩), (4, ⟨13, 5, 1, 1⟩), (5, ⟨13, 4, 2, 2⟩), (5, ⟨13, 3, 3, 2⟩), (4, ⟨13, 4, 2, 1⟩), (4, ⟨13, 3, 3, 1⟩), (4, ⟨13, 2, 4, 1⟩), (1, ⟨13, 5, 1, 0⟩), (1, ⟨13, 4, 2, 0⟩), (1, ⟨13, 3, 3, 0⟩), (1, ⟨13, 2, 4, 0⟩), (1, ⟨13, 1, 5, 0⟩)]]]

theorem GN_ok : (List.range 7).all (fun k => isGroups ((Wd k).map grp) (GN.getD k [])) = true := by
  decide +kernel

theorem GX_ok : (List.range 6).all (fun j => (List.range (6 - j)).all fun t =>
    isGroups ((Wx j t).map grp) ((GX.getD j []).getD t [])) = true := by
  decide +kernel

theorem S_Wd (k : Nat) (hk : k ≤ 6) (F : Gp → Nat) :
    S (Wd k) (fun w => F (grp w)) = S (GN.getD k []) fun y => y.1 * F y.2 := by
  have h := List.all_eq_true.1 GN_ok k (List.mem_range.2 (by omega))
  rw [← S_groups h, S_map]

theorem S_Wx (j t : Nat) (h : j + t ≤ 5) (F : Gp → Nat) :
    S (Wx j t) (fun w => F (grp w)) = S ((GX.getD j []).getD t []) fun y => y.1 * F y.2 := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 GX_ok j (List.mem_range.2 (by omega))) t
    (List.mem_range.2 (by omega))
  rw [← S_groups h, S_map]

/-! ## Numbering -/

/-- A numbering of states: for every automaton state one number with 13-bit digits, at position `a + 9 (b + 9 f)`;
digit 0 means that the state does not occur, digit `t + 1` that it has number `t`. -/
abbrev Tab := List Nat

def look (T : Tab) (π : PS) : Nat :=
  Nat.mod (Nat.shiftRight (T.getD π.q 0) (Nat.mul 13 (Nat.add π.a (Nat.mul 9 (Nat.add π.b (Nat.mul 9 π.f)))))) 8192

/-- `π` has number `t`. -/
def Ix (T : Tab) (π : PS) (t : Nat) : Prop := π.a ≤ 8 ∧ π.b ≤ 8 ∧ π.f ≤ 8 ∧ look T π = t + 1

/-- Compare the targets of a list of groups with a row. -/
def chkL (d : Nat) (T : Tab) (π : PS) : List (Nat × Gp) → List (Nat × Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | y :: gs, N =>
    let ρ := actG d π y.2
    match Nat.ble ρ.a 8 && Nat.ble ρ.b 8 with
    | false => chkL d T π gs N
    | true => match N with
      | [] => false
      | z :: N' => Nat.ble ρ.f 8 && (Nat.beq y.1 z.1 && (Nat.beq (look T ρ) (z.2 + 1) && chkL d T π gs N'))

theorem chkL_ok {d : Nat} {T : Tab} {π : PS} {gs : List (Nat × Gp)} {N : List (Nat × Nat)}
    (h : chkL d T π gs N = true) (φ : PS → Nat) (ψ : Nat → Nat) (hd : ∀ ρ : PS, ρ.dead → φ ρ = 0)
    (hφ : ∀ ρ t, Ix T ρ t → φ ρ ≤ ψ t) :
    S gs (fun y => y.1 * φ (actG d π y.2)) ≤ S N fun z => z.1 * ψ z.2 := by
  induction gs generalizing N with
  | nil => simp
  | cons y gs ih =>
    rw [S_cons]
    simp only [chkL] at h
    split at h
    · rename_i h1
      have : (actG d π y.2).dead := by
        simp only [Bool.and_eq_false_iff] at h1
        unfold PS.dead
        rcases h1 with h1 | h1
        · left; apply Nat.lt_of_not_le; intro h2; rw [Nat.ble_eq_true_of_le h2] at h1; cases h1
        · right; apply Nat.lt_of_not_le; intro h2; rw [Nat.ble_eq_true_of_le h2] at h1; cases h1
      rw [hd _ this, Nat.mul_zero, Nat.zero_add]
      exact ih h
    · rename_i h1
      cases N with
      | nil => cases h
      | cons z N =>
        simp only [Bool.and_eq_true] at h h1
        obtain ⟨h2, h3, h4, h5⟩ := h
        rw [S_cons, Nat.eq_of_beq_eq_true h3]
        refine Nat.add_le_add (Nat.mul_le_mul_left _ (hφ _ _ ⟨Nat.le_of_ble_eq_true h1.1,
          Nat.le_of_ble_eq_true h1.2, Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h4⟩)) (ih h5)

/-- All rows of a state fit; `J`, `u` limit the files with a special cell. -/
def chkR (d : Nat) (T : Tab) (π : PS) (R : Row) : Bool :=
  (List.range 7).all (fun k => chkL d T π (GN.getD k []) (R.N.getD k [])) &&
  (List.range 6).all fun j => (List.range (6 - j)).all fun t =>
    chkL d T π ((GX.getD j []).getD t []) ((R.X.getD j []).getD t [])

/-- The check for automaton state `q` and `f` pairs: `T` numbers the states before file `d`, `T'` those after it. -/
def chkQ {n : Nat} (d : Nat) (T T' : Tab) (rows : P Row n) (q f : Nat) : Bool :=
  (List.range 81).all fun x =>
    let π : PS := ⟨x % 9, x / 9, f, q⟩
    match look T π with
    | 0 => true
    | t + 1 => chkR d T' π (rows.get t)

end Chess.R5
