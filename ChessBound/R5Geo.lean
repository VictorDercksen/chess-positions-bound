import ChessBound.R5Fast
import ChessBound.Inv
/-!
# Geometry of the two kings, weights, and the interface to the table of constants

`M` = side that has just moved, king on file `mf`, rank `mr`; `D` = side to move, king on `(df, dr)`. In this file `M` is
White. `Fl` is the class of an officer's square as seen from a king.
-/

namespace Chess.R5
open Count

/-- Class of a square: none, on an orthogonal line (first man), on a diagonal (first man), a knight's move away.
For `D`'s king only the neighbouring squares count as lines. -/
inductive Fl | n | o | g | h
  deriving DecidableEq, Repr

/-- 512 times the weight of an officer: class at `M`'s king, class at `D`'s king. -/
def W512 : Fl → Fl → Nat
  | .n, .n => 512 | .n, .h => 488 | .n, _ => 464
  | .h, .n => 448 | .h, .h => 427 | .h, _ => 406
  | _, .n => 384 | _, .h => 366 | _, _ => 348

/-- An officer: class at `M`'s king, at `D`'s king, color of the square. -/
structure Of where
  (m d : Fl)
  dark : Bool
  deriving DecidableEq, Repr

/-- A man of kind `k` on a square of this class attacks the king. -/
def hits : Fl → Kind → Bool
  | .o, .rook => true | .o, .queen => true
  | .g, .bishop => true | .g, .queen => true
  | .h, .knight => true
  | _, _ => false

/-- The eight kinds of officers. -/
def Lt : List Piece := [⟨.white, .knight⟩, ⟨.white, .bishop⟩, ⟨.white, .rook⟩, ⟨.white, .queen⟩,
  ⟨.black, .knight⟩, ⟨.black, .bishop⟩, ⟨.black, .rook⟩, ⟨.black, .queen⟩]

/-- Promoted men of color `c` in a list of officers. -/
def exL (c : Color) (z : List (Of × Piece)) : Nat :=
  (z.countP (fun y => y.2 = ⟨c, .queen⟩) - 1) + (z.countP (fun y => y.2 = ⟨c, .rook⟩) - 2) +
  (z.countP (fun y => y.2 = ⟨c, .knight⟩) - 2) +
  (z.countP (fun y => y.2 = ⟨c, .bishop⟩ ∧ y.1.dark = true) - 1) +
  (z.countP (fun y => y.2 = ⟨c, .bishop⟩ ∧ y.1.dark = false) - 1)

/-- Conditions on the pieces chosen for the officers `l`, with `a`, `b` pawns of `M` and `D` and `f` facing pairs: no man
of `D` attacks `M`'s king, at most one officer of `M` attacks `D`'s king from a near square, and the limits of `Inv`. -/
def okL (a b f : Nat) (l : List Of) (τ : List Piece) : Bool :=
  let z := l.zip τ
  z.all (fun y => !(decide (y.2.color = .black) && hits y.1.m y.2.kind)) &&
  Nat.ble (z.countP fun y => decide (y.2.color = .white) && hits y.1.d y.2.kind) 1 &&
  Nat.ble (a + exL .white z) 8 && Nat.ble (b + exL .black z) 8 &&
  Nat.ble (2 + 2 * a + 2 * b + l.length + (exL .white z + exL .black z)) (40 + f)

/-- Number of ways to choose the pieces. -/
def NN (a b f : Nat) (l : List Of) : Nat :=
  S (pi (l.map fun _ => Lt)) fun τ => if okL a b f l τ then 1 else 0

/-- What the geometry guarantees for the classes. -/
structure Few (l : List Of) : Prop where
  mo : l.countP (fun x => x.m = .o) ≤ 4
  mg : l.countP (fun x => x.m = .g) ≤ 4
  mh : l.countP (fun x => x.m = .h) ≤ 8
  d : l.countP (fun x => x.d = .o) ≤ 4 ∧ l.countP (fun x => x.d = .g) ≤ 4 ∧ l.countP (fun x => x.d = .h) ≤ 8

/-- Shapes with more doubly classified officers than unclassified ones are counted separately. -/
def good (l : List Of) : Bool :=
  Nat.ble (l.countP fun x => decide (x.m ≠ .n) && decide (x.d ≠ .n)) (l.countP fun x => decide (x.m = .n) && decide (x.d = .n))

/-- The table: `h n a b f / (S 8^n)` bounds `NN` divided by the weights. -/
def TableOK (h : Nat → Nat → Nat → Nat → Nat) (Sc : Nat) : Prop :=
  ∀ (l : List Of) (a b f : Nat), Few l → good l = true → l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 →
    NN a b f l * Sc * 64 ^ l.length ≤ h l.length a b f * (l.map fun x => W512 x.m x.d).prod

/-! ## Cells -/

/-- Distance. -/
def absd (x y : Nat) : Nat := (x - y) + (y - x)

/-- Class of `(f, r)` at `D`'s king. -/
def dcls (df dr f r : Nat) : Fl :=
  if absd f df ≤ 1 ∧ absd r dr ≤ 1 then (if f = df ∨ r = dr then .o else .g)
  else if absd f df * absd r dr = 2 then .h else .n

/-- Number of the line of `M`'s king through `(f, r)`, for squares outside its file: 0 downwards, 1 on the rank, 2 upwards. -/
def lineOf (mf mr f r : Nat) : Option Nat :=
  if r = mr + absd f mf then some 2 else if r = mr then some 1 else if r + absd f mf = mr then some 0 else none

/-- Factor of a cell: 1 if no officer there has a class at `D`'s king. -/
def eOf (dbl : Bool) (d : Fl) : Nat := if d = .n then 1 else if dbl then 64 else 16

/-- Weight of an officer with the factor of its cell. -/
def oOf (e : Nat) (m d : Fl) : Nat := e * W512 m d / 64

def pawnRk (r : Nat) : Bool := Nat.ble 1 r && Nat.ble r 6

/-- The cell `(f, r)`. -/
def cellAt (mf mr df dr f r : Nat) : Cell :=
  if f = df ∧ r = dr then
    if f = mf then (if mr < r then .dr 0 else .dl 0)
    else match lineOf mf mr f r with
      | some t => if mf < f then .dr t else .dl t
      | none => .dk
  else
    let d := dcls df dr f r
    if f = mf then
      if r = mr then .mk
      else
        let e := eOf true d
        if mr < r then .rr 0 e (oOf e .n d) (oOf e .o d) (pawnRk r) else .ll 0 e (oOf e .n d) (oOf e .o d) (pawnRk r)
    else match lineOf mf mr f r with
      | some t =>
        let e := eOf true d
        let o := oOf e .n d
        let w := oOf e .o d
        if absd f mf = 1 ∧ r = mr + 1 ∧ pawnRk r = true then (if mf < f then .rs t e o w else .ls t e o w)
        else if mf < f then .rr t e o w (pawnRk r) else .ll t e o w (pawnRk r)
      | none =>
        if absd f mf * absd r mr = 2 then
          let e := eOf true d; .fr e (oOf e .h d) (pawnRk r)
        else let e := eOf false d; .fr e (oOf e .n d) (pawnRk r)

/-- The cells of file `f`, from rank 1 upwards, and whether `M`'s king stands there. -/
def fileAt (mf mr df dr f : Nat) : Bool × List Cell :=
  (decide (f = mf), (List.range 8).map (cellAt mf mr df dr f))

/-! ## Value at the end -/

/-- Value of `n` officers and the final pawn state: zero if condition K fails. -/
def Hv (h : Nat → Nat → Nat → Nat → Nat) (π : PS) (i : Nat) : Nat :=
  if π.a ≤ 8 ∧ π.b ≤ 8 ∧ i / 8 + π.a + π.b + 2 + π.q ≤ 32 then h (i / 8) π.a π.b π.f else 0

theorem Hv_dead (h : Nat → Nat → Nat → Nat → Nat) (π : PS) (hd : π.dead) (i : Nat) : Hv h π i = 0 := by
  unfold Hv; unfold PS.dead at hd; exact ite_eq_right (by omega)

end Chess.R5
