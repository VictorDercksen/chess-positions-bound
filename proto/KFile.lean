import KEval
/-!
# Prototype: table of one file by a recursion over its cells

NOT PROVED (see `KSum.lean`). `fileT` enumerates all fillings, which is too slow in the kernel. Here
the cells are read from rank 8 down to rank 1 for all 127 columns at once. The children of a node
`t` of the tree are the columns with one more pawn below `t`.
-/
namespace Chess.KP

/-- Values for `x * 8 + ρ`: enemy king already placed (0, 1), open rays (up 4, horizontal 2, down 1).
A value is packed in base `2^40` with index `(x * 8 + ρ') * 8 + D`. -/
inductive WT
  | nil
  | nd (v : List Nat) (w b : WT)

def clr (t : Ty) (ρ : Nat) : Nat :=
  match t with
  | .up => Nat.land ρ 3 | .hor => Nat.land ρ 5 | .down => Nat.land ρ 6 | _ => ρ

def isOpen (t : Ty) (ρ : Nat) : Bool := !(Nat.beq (clr t ρ) ρ)

/-- One cell for one column; `p` belongs to the column without its lowest pawn. -/
def cellV (t : Ty) (king pawn : Bool) (v p : List Nat) : List Nat :=
  (List.range 16).map fun j =>
    let x := Nat.div j 8
    let ρ := Nat.mod j 8
    let o := v.getD j 0
    let c := clr t ρ
    let free := match t with
      | .kn => Nat.add (Nat.mul 7 o) (Nat.shiftLeft o 40)
      | _ => if isOpen t ρ then Nat.shiftLeft o 40 else o
    let taken := Nat.add (if king && Nat.beq x 0 then v.getD (Nat.add 8 c) 0 else 0)
      (if pawn then p.getD (Nat.add (Nat.mul x 8) c) 0 else 0)
    Nat.add free (match t with | .kn => Nat.mul 8 taken | _ => taken)

def stepT (t : Ty) (king pw pb : Bool) : WT → List Nat → Bool → WT
  | .nil, _, _ => .nil
  | .nd v w b, p, pawn => .nd (cellV t king pawn v p) (stepT t king pw pb w v pw) (stepT t king pw pb b v pb)

def zeroT : Nat → WT
  | 0 => .nil
  | n + 1 => .nd [] (zeroT n) (zeroT n)

/-- Rays that are still on the board after the file at distance `i` of `n`. -/
def onb (r n i : Nat) : Nat :=
  if i == n then 0 else (if r + i + 1 ≤ 7 then 4 else 0) + 2 + (if i + 1 ≤ r then 1 else 0)

def startT (r n i : Nat) : WT :=
  .nd ((List.range 16).map fun j =>
    2 ^ (40 * (8 * (8 * (j / 8) + Nat.land (j % 8) (onb r n i))))) (zeroT 6) (zeroT 6)

def cellsT (r i : Nat) : Nat → WT → WT
  | 0, T => T
  | y + 1, T =>
    let inner := decide (1 ≤ y ∧ y ≤ 6)
    cellsT r i y (stepT (ty r i y) (!(i == 1 && y ≤ r + 1 && r ≤ y + 1))
      (inner && !(i == 1 && y + 1 == r)) inner T [] false)

/-- Columns with their values, as reader states. -/
def flat : WT → Rd → List (Rd × List Nat)
  | .nil, _ => []
  | .nd v w b, s => (s, v) :: (flat w s.w ++ flat b s.bl)

/-- The tree is indexed from the top pawn downwards; this gives the column code. -/
def codeUp : List Bool → Rd → Rd
  | [], s => s
  | c :: l, s => codeUp l (if c then s.w else s.bl)

def flatU : WT → List Bool → List (Combo × List Nat)
  | .nil, _ => []
  | .nd v w b, l => ((codeUp l ⟨1, 0, 0, 0, 0⟩).combo, v) :: (flatU w (true :: l) ++ flatU b (false :: l))

/-- Per combination and set of open rays (all 8, only the first 8 values): the packed polynomial. -/
def fileD (r n i : Nat) : List (List Nat) :=
  let l := flatU (cellsT r i 8 (startT r n i)) []
  combos.map fun c =>
    let vs := l.filterMap fun p => if decide (p.1 = c) then some p.2 else none
    (List.range 8).map fun ρ => sumR (fun v : List Nat => v.getD ρ 0) vs

/-- The same from the enumeration, for a test (`i ≥ 2`). -/
def fileE (r n i : Nat) : List (List Nat) :=
  let on := onb r n (i - 1)
  let nx := rays r n (i + 1)
  let bits := fun (ρ : Bool × Bool × Bool) => 4 * b2n ρ.1 + 2 * b2n ρ.2.1 + b2n ρ.2.2
  let T := (List.range 8).map fun ρ => fileRaw r n i (ρ &&& 4 != 0, ρ &&& 2 != 0, ρ &&& 1 != 0)
  let _ := on
  combos.map fun c => T.map fun l => l.foldl (fun s (c', rho, dx, D, w) =>
    if c' = c then s + w * 2 ^ (40 * (8 * (8 * dx + bits (nx.getD rho (false, false, false))) + D)) else s) 0

end Chess.KP

open Lean Elab Command Meta Chess Chess.KP
set_option maxRecDepth 1000000
set_option Elab.async false
set_option exponentiation.threshold 100000000
def nl (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

run_cmd do
  for (r, n, i) in [(3, 4, 4), (3, 4, 2), (3, 4, 1), (0, 7, 5), (5, 3, 1)] do
    let D := fileD r n i
    IO.println s!"rank {r} distance {i} of {n}: agrees with the enumeration: {D == fileE r n i}"
    let nm := Name.mkSimple s!"F{r}_{n}_{i}"
    addLit nm D
    let id := mkIdent (Name.mkSimple s!"Fok{r}_{n}_{i}")
    discard <| timed s!"file table rank {r} distance {i} of {n}" `(command|
      theorem $id : eqNN (fileD $(nl r) $(nl n) $(nl i)) $(mkIdent nm) = true := by decide +kernel)
