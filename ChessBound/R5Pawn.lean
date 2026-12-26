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

theorem chkL_mem {d : Nat} {T : Tab} {π : PS} {gs : List (Nat × Gp)} {N : List (Nat × Nat)}
    (h : chkL d T π gs N = true) (z : Nat × Nat) (hz : z ∈ N) : ∃ ρ, Ix T ρ z.2 := by
  induction gs generalizing N with
  | nil => cases N with
    | nil => cases hz
    | cons _ _ => cases h
  | cons y gs ih =>
    simp only [chkL] at h
    split at h
    · exact ih h hz
    · rename_i h1
      cases N with
      | nil => cases h
      | cons z' N =>
        simp only [Bool.and_eq_true] at h h1
        obtain ⟨h2, h3, h4, h5⟩ := h
        cases hz with
        | head => exact ⟨_, Nat.le_of_ble_eq_true h1.1,
            Nat.le_of_ble_eq_true h1.2, Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h4⟩
        | tail _ hz => exact ih h5 hz

/-- All rows of a state fit. -/
def chkR (d : Nat) (T : Tab) (π : PS) (R : Row) : Bool :=
  (List.range 7).all (fun k => chkL d T π (GN.getD k []) (R.N.getD k [])) &&
  (List.range 6).all fun j => (List.range (6 - j)).all fun t =>
    chkL d T π ((GX.getD j []).getD t []) ((R.X.getD j []).getD t [])

/-- The check for automaton state `q` and `f` pairs: `T` numbers the states before file `d`, `T'` those after it. -/
def chkQ {n : Nat} (d m : Nat) (T T' : Tab) (rows : P Row n) (q f : Nat) : Bool :=
  (List.range 81).all fun x =>
    match look T ⟨x % 9, x / 9, f, q⟩ with
    | 0 => true
    | t + 1 => Nat.blt t m && chkR d T' ⟨x % 9, x / 9, f, q⟩ (rows.get t)

/-- Sizes of one list of targets: `rr` gives the rows used by the targets, `r` the rows of the state. -/
def szL {n : Nat} (rr : P Nat n) (r c : Nat) (N : List (Nat × Nat)) : Bool :=
  Nat.ble (S N fun y => y.1) (min c 64) && N.all fun z => Nat.ble (rr.get z.2) r

/-- Sizes of the data of a state. -/
def szR {n : Nat} (rr : P Nat n) (r : Nat) (R : Row) : Bool :=
  Nat.beq R.r r && Nat.ble r 39 && Nat.ble R.N.length 7 && Nat.ble R.X.length 6 &&
  (List.range 7).all (fun k => szL rr r (2 ^ k) (R.N.getD k [])) &&
  (List.range 6).all fun j => Nat.ble (R.X.getD j []).length (6 - j) &&
    (List.range (6 - j)).all fun t => szL rr r (2 ^ (j + t)) ((R.X.getD j []).getD t [])

/-- A complete table of targets for file `d` with `m` states before the file. -/
structure TabOK {n n' : Nat} (d m : Nat) (T T' : Tab) (rows : P Row n) (rr : P Nat n) (rr' : P Nat n') : Prop where
  fit : ∀ q < T.length, ∀ f < 9, chkQ d m T T' rows q f = true
  sz : ∀ t < m, szR rr' (rr.get t) (rows.get t) = true

/-- `V` bounds the function `F` of pawn state and digit, up to the factor `e`; `rr` gives the rows used. -/
def VecOK {n : Nat} (T : Tab) (rr : P Nat n) (V : P Nat n) (F : PS → Nat → Nat) (e : Nat) : Prop :=
  ∃ G : Nat → Nat → Nat, (∀ π t, Ix T π t → Bd (rr.get t) (V.get t) (G t) (2 ^ Pb)) ∧
    ∀ π t, Ix T π t → ∀ i, F π i ≤ e * G t i

theorem getD_ge {α : Type} (l : List α) (t : Nat) (a : α) (h : l.length ≤ t) : l.getD t a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem TabOK.row {n n' : Nat} {d m : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'}
    (h : TabOK d m T T' rows rr rr') {π : PS} {t : Nat} (ht : Ix T π t) :
    t < m ∧ chkR d T' π (rows.get t) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have hq : π.q < T.length := by
    apply Nat.lt_of_not_le; intro hq
    unfold look at h4
    rw [getD_ge T π.q 0 hq] at h4
    have : Nat.mod (Nat.shiftRight 0 (Nat.mul 13 (Nat.add π.a (Nat.mul 9 (Nat.add π.b (Nat.mul 9 π.f)))))) 8192 = 0 := by
      show (0 >>> _) % 8192 = 0
      rw [Nat.zero_shiftRight]
    omega
  have h5 := List.all_eq_true.1 (h.fit π.q hq π.f (by omega)) (π.a + 9 * π.b) (List.mem_range.2 (by omega))
  have e : (⟨(π.a + 9 * π.b) % 9, (π.a + 9 * π.b) / 9, π.f, π.q⟩ : PS) = π := by
    cases π; simp only [PS.mk.injEq, and_true] at *; omega
  rw [e, h4] at h5
  simp only [Bool.and_eq_true] at h5
  exact ⟨by simpa using h5.1, h5.2⟩

theorem VecOK.step {n n' : Nat} {k m : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'}
    {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) {fl : Nat → Bool × List Cell}
    (hT : TabOK (7 - k) m T T' rows rr rr') {V : P Nat n'} {e : Nat} (hV : VecOK T' rr' V (VF H fl k) e)
    {M : Nat → Nat} (hM : MaskOK M) {kg : Bool} {cs : List Cell} (hf : fl (7 - k) = (kg, cs)) {J u s : Nat}
    (hJ : J + u ≤ 5) (hc : fileOK kg cs J u = true) (hs : fileGr kg cs + 1 ≤ 2 ^ s) (hs' : s ≤ 60) :
    VecOK T rr (rows.map (leafV M kg cs s V)) (VF H fl (k + 1)) (e * 2 ^ s) := by
  obtain ⟨G, hG1, hG2⟩ := hV
  have key : ∀ t, (∃ π, Ix T π t) → ∃ g, Bd (rr.get t) ((rows.map (leafV M kg cs s V)).get t) g (2 ^ Pb) ∧
      ∀ π, Ix T π t → ∀ i, VF H fl (k + 1) π i ≤ e * 2 ^ s * g i := by
    rintro t ⟨π₀, hπ₀⟩
    obtain ⟨htm, hr0⟩ := hT.row hπ₀
    have hsz := hT.sz t htm
    simp only [szR, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hsz
    obtain ⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩ := hsz
    have z1 := Nat.eq_of_beq_eq_true z1
    have z2 := Nat.le_of_ble_eq_true z2
    have z3 := Nat.le_of_ble_eq_true z3
    have z4 := Nat.le_of_ble_eq_true z4
    simp only [chkR, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hr0
    have szL_use : ∀ (N : List (Nat × Nat)) (gs : List (Nat × Gp)) (c : Nat),
        szL rr' (rr.get t) c N = true → chkL (7 - k) T' π₀ gs N = true →
        S N (fun y => y.1) ≤ min c 64 ∧
          ∀ y ∈ N, ∃ r' ≤ (rows.get t).r, Bd r' (V.get y.2) (G y.2) (2 ^ Pb) := by
      intro N gs c h1 h2
      simp only [szL, Bool.and_eq_true, List.all_eq_true] at h1
      refine ⟨Nat.le_of_ble_eq_true h1.1, fun y hy => ?_⟩
      obtain ⟨ρ, hρ⟩ := chkL_mem h2 y hy
      exact ⟨rr'.get y.2, by rw [z1]; exact Nat.le_of_ble_eq_true (h1.2 y hy), hG1 ρ _ hρ⟩
    have hz : RowSz V G (2 ^ Pb) (rows.get t) := by
      refine ⟨by rw [z1]; exact z2, fun a => ?_, fun j a => ?_⟩
      · by_cases ha : a < 7
        · exact szL_use _ _ _ (z5 a ha) (hr0.1 a ha)
        · rw [getD_ge _ _ _ (by omega)]
          exact ⟨Nat.zero_le _, fun y hy => by cases hy⟩
      · by_cases hj : j < 6
        · have := z6 j hj
          by_cases ha : a < 6 - j
          · exact szL_use _ _ _ (this.2 a ha) (hr0.2 j hj a ha)
          · have h3 := Nat.le_of_ble_eq_true this.1
            rw [getD_ge ((rows.get t).X.getD j []) _ _ (by omega)]
            exact ⟨Nat.zero_le _, fun y hy => by cases hy⟩
        · rw [getD_ge (rows.get t).X _ _ (by omega)]
          exact ⟨Nat.zero_le _, fun y hy => by cases hy⟩
    have hu : ∀ π, Ix T π t → RowUp (fun w => VF H fl k (act (7 - k) π w)) G e (rows.get t) J u := by
      intro π hπ
      have hr := (hT.row hπ).2
      simp only [chkR, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hr
      have fin : ∀ N i, S N (fun z => z.1 * (e * G z.2 i)) = e * smG G N i := by
        intro N i; unfold smG; rw [← S_mul_left]; apply S_congr; intro z _; ac_rfl
      refine ⟨fun a ha i => ?_, fun j hj a ha i => ?_⟩
      · refine Nat.le_trans (Nat.le_of_eq (S_Wd a ha fun g => VF H fl k (actG (7 - k) π g) i)) ?_
        rw [← fin]
        exact chkL_ok (hr.1 a (by omega)) (fun ρ => VF H fl k ρ i) (fun t => e * G t i)
          (fun ρ hρ => VF_dead hH fl k ρ hρ i) (fun ρ t h => hG2 ρ t h i)
      · refine Nat.le_trans (Nat.le_of_eq (S_Wx j a (by omega) fun g => VF H fl k (actG (7 - k) π g) i)) ?_
        rw [← fin]
        exact chkL_ok (hr.2 j (by omega) a (by omega)) (fun ρ => VF H fl k ρ i) (fun t => e * G t i)
          (fun ρ hρ => VF_dead hH fl k ρ hρ i) (fun ρ t h => hG2 ρ t h i)
    rw [P.get_map]
    -- the entry does not depend on the state, so one digit function serves all
    have h0 := leafV_ok hM hc hs hs' hz (hu π₀ hπ₀)
    obtain ⟨g, h1, _⟩ := h0
    refine ⟨g, by rw [← z1]; exact h1, fun π hπ i => ?_⟩
    obtain ⟨g', h2, h3⟩ := leafV_ok hM hc hs hs' hz (hu π hπ)
    have : g' i = g i := by rw [← h2.dg i, ← h1.dg i]
    rw [← this]
    have := h3 i
    simp only [VF, hf]
    exact this
  classical
  refine ⟨fun t => if h : ∃ π, Ix T π t then (key t h).choose else fun _ => 0, fun π t hπ => ?_,
    fun π t hπ i => ?_⟩
  · have h : ∃ π, Ix T π t := ⟨π, hπ⟩
    simp only [h, dite_true]
    exact (key t h).choose_spec.1
  · have h : ∃ π, Ix T π t := ⟨π, hπ⟩
    simp only [h, dite_true]
    exact (key t h).choose_spec.2 π hπ i

end Chess.R5
