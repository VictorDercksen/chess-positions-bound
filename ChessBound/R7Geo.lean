import ChessBound.R7Lump
import ChessBound.R5Geo
import ChessBound.R6Iface
/-!
# The files of a board with two kings, lines of `D`'s king to distance `DK`

`M`'s king at `(F, R)`, `D`'s king at `(df, dr)`. State between two files: the set of the open lines of `D`'s king (bit 0 downwards, 1 on
the rank, 2 upwards) that still have a square at distance at most `DK` on the next file. A man on an open line is seen.
-/

namespace Chess.R7
open Count R5 R6

/-- Position of a square at `M`'s king. -/
def kmP (F R f r : Nat) : Km :=
  if f = F then (if R < r then .rr 0 else .ll 0)
  else match lineOf F R f r with | some t => if F < f then .rr t else .ll t | none => .fr

def kmN (F R f r : Nat) : Bool := absd f F * absd r R == 2

/-- Does the line `t` of the king at `(df, dr)` have a square at distance `i` to the right or to the left, `1 ≤ i ≤ DK`? -/
def lnX (DK df dr : Nat) (right : Bool) (t i : Nat) : Bool :=
  Nat.ble i DK && (if right then Nat.blt (df + i) 8 else Nat.ble i df) &&
    (match t with | 0 => Nat.ble i dr | 1 => true | _ => Nat.blt (dr + i) 8)

/-- The lines in the state before file `f`. -/
def liveL (DK df dr f : Nat) : Nat :=
  ((List.range 3).filter fun t => if f ≤ df then lnX DK df dr false t (df + 1 - f) else lnX DK df dr true t (f - df)).foldl
    (fun a t => a + 2 ^ t) 0

/-- Position of a square at `D`'s king: on no line; on a line to the right or above, to the left or below, with the bit of the line and
whether the line goes on; the king. -/
inductive Kp | no | rt (b : Nat) (nx : Bool) | lt (b : Nat) (nx : Bool) | kd
  deriving DecidableEq, Repr

def kdP (DK df dr f r : Nat) : Kp :=
  if f = df then
    if r = dr then .kd
    else if DK < absd r dr then .no
    else if dr < r then .rt 1 (Nat.blt (r - dr) DK && Nat.blt r 7)
    else .lt 1 (Nat.blt (dr - r) DK && Nat.ble 1 r)
  else if DK < absd f df then .no
  else match lineOf df dr f r with
    | some t => if df < f then .rt (2 ^ t) (lnX DK df dr true t (absd f df + 1)) else .lt (2 ^ t) (lnX DK df dr false t (absd f df + 1))
    | none => .no

/-- Factor of a cell on a line of `D`'s king and a knight's move away: the weights become nearly whole numbers. -/
def eL (td : Nat) : Nat := [25, 37, 50, 4, 25, 25].getD td 1
def eH (td : Nat) : Nat := [25, 55, 55, 43, 13, 43].getD td 1

/-- Weight of an officer with the factor `e`, times 8, rounded up. -/
def ofW (e td : Nat) (m d : Fl) : Nat := (e * (wM m * wD td d) + 999) / 1000

/-- The terms of a man: `d` is his class at `D`'s king if he is an officer. -/
def manT (F R df dr td e f r : Nat) (d : Fl) (j : Nat) : List Tm :=
  if f = F ∧ r = R then [.km j]
  else if f = df ∧ r = dr then [.kd j]
  else .of (ofW e td (if kmN F R f r then .h else .n) d) (ofW e td .o d) j ::
    (if pawnRk r then [if absd f F = 1 ∧ r = R + 1 then .wp e j else .pn e j] else [])

def empT (F R df dr e f r j : Nat) : List Tm := if f = F ∧ r = R ∨ f = df ∧ r = dr then [] else [.em e j]

def bitB (j b : Nat) : Bool := Nat.beq (j / b % 2) 1

/-- The factor of a cell. -/
def cellE (DK df dr td f r : Nat) : Nat :=
  match kdP DK df dr f r with
  | .rt _ _ => eL td | .lt _ _ => eL td | .kd => 1 | .no => if absd f df * absd r dr = 2 then eH td else 1

/-- The terms of a cell for the state `j` before it. -/
def cellT (DK F R df dr td f r j : Nat) : List Tm :=
  let e := cellE DK df dr td f r
  let em := empT F R df dr e f r
  let mn := manT F R df dr td e f r
  match kdP DK df dr f r with
  | .no => em j ++ mn (if absd f df * absd r dr = 2 then .h else .n) j
  | .rt b nx => if bitB j b then em (if nx then j else j - b) ++ mn .o (j - b) else em j ++ mn .n j
  | .lt b nx => if bitB j b then (if nx then em j else [])
      else em j ++ (if nx then [] else em (j + b)) ++ mn .n j ++ mn .o (j + b)
  | .kd => if j = (if 1 ≤ dr then 1 else 0) then mn .n (if dr ≤ 6 then 1 else 0) else []

/-- The states before file `f`: sets of the lines of `liveL`. -/
def states (DK df dr f : Nat) : List Nat :=
  let L := liveL DK df dr f
  if f = df then [L] else (List.range 8).filter fun j => (List.range 3).all fun t => !bitB j (2 ^ t) || bitB L (2 ^ t)

/-- File `f`. -/
def fileS (DK F R df dr td f : Nat) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellT DK F R df dr td f r)⟩
    inn := (List.range 8).map fun j => if f = df then (if j = liveL DK df dr f then [0] else []) else [j]
    out := if f = df then [some (liveL DK df dr (f + 1)), none] else (List.range 8).map fun j => if (states DK df dr (f + 1)).contains j then some j else none
    mx := [] }

end Chess.R7
