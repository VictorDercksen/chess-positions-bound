import ChessBound.Few.Bits
import ChessBound.LowGraph

/-! Fast masks over the 4,096 pairs (White king, Black king) with fixed other men.
Every number is forced before it is reused, so that the kernel can recognise it again. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

structure Man where
  c : Color
  k : Kind
  s : Nat
  deriving DecidableEq

def isW : Color → Bool
  | .white => true
  | .black => false

def same (a b : Color) : Bool := isW a == isW b

def rep : Nat := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001

/-- All pairs with the white (true) or the black king on z. -/
def line (t : Bool) (z : Nat) : Nat :=
  cond t (Nat.shiftLeft rep z) (Nat.shiftLeft 0xffffffffffffffff (Nat.mul 64 z))

def less (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

noncomputable def both (x y : Nat) : Nat := force (Nat.lor x y) fun z => z

/-- Union over a list, forcing each partial result. -/
noncomputable def cup {α : Type} (f : α → Nat) (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ m => force m fun m => force (f a) fun x => Nat.lor x m) l

def sep : Nat := 0x3f3fffffffffffff1f1fffffffffffff8f8fffffffffffffc7c7ffffffffffffe3e3fffffffffffff1f1fffffffffffff8f8fffffffffffffcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3fffffffffffff1f1fffffffffffff8f8fffffffffffffc7c7ffffffffffffe3e3fffffffffffff1f1fffffffffffff8f8fffffffffffffcfc

/-- The next square in direction (dx-1,dy-1), or 64 beyond the edge. -/
noncomputable def nxt (dx dy s : Nat) : Nat :=
  force (Nat.add (Nat.mod s 8) dx) fun f => force (Nat.add (Nat.div s 8) dy) fun r =>
  cond (Nat.ble 1 f) (cond (Nat.ble f 8) (cond (Nat.ble 1 r) (cond (Nat.ble r 8)
    (Nat.sub (Nat.add (Nat.mul 8 r) f) 9) 64) 64) 64) 64

/-- Direction from s to q when both lie on a common line. -/
def toward (s q : Nat) : Option (Nat × Nat) :=
  let a := Nat.mod s 8; let b := Nat.mod q 8; let x := Nat.div s 8; let y := Nat.div q 8
  cond (Nat.beq s q) none
    (cond (Nat.beq a b) (some (1, cond (Nat.ble x y) 2 0))
      (cond (Nat.beq x y) (some (cond (Nat.ble a b) 2 0, 1))
        (cond (Nat.beq (Nat.add a x) (Nat.add b y)) (some (cond (Nat.ble a b) 2 0, cond (Nat.ble x y) 2 0))
          (cond (Nat.beq (Nat.add a y) (Nat.add b x)) (some (cond (Nat.ble a b) 2 0, cond (Nat.ble x y) 2 0))
            none))))

/-- Squares from z on, in one direction, before the square e or the edge. -/
noncomputable def walkTo (dx dy e : Nat) (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih z => cond (Nat.ble 64 z) [] (cond (Nat.beq z e) []
      (z :: force (nxt dx dy z) fun z => ih z))) n

/-- The squares strictly between two squares of one line. -/
noncomputable def btw (z s : Nat) : List Nat :=
  match toward z s with
  | none => []
  | some d => force (nxt d.1 d.2 z) fun y => walkTo d.1 d.2 s 7 y

/-- The squares hidden from s by a man on q. -/
noncomputable def beyond (s q : Nat) : List Nat :=
  match toward s q with
  | none => []
  | some d => force (nxt d.1 d.2 q) fun y => walkTo d.1 d.2 64 7 y

def rookN : List (Nat × Nat) := [(0,1),(2,1),(1,0),(1,2)]
def bishopN : List (Nat × Nat) := [(0,0),(2,0),(0,2),(2,2)]

noncomputable def slideTo (ds : List (Nat × Nat)) (s : Nat) : List Nat :=
  ds.flatMap fun d => force (nxt d.1 d.2 s) fun y => walkTo d.1 d.2 64 7 y

/-- A square displaced by (dx-2,dy-2), or the empty list beyond the edge. -/
noncomputable def hop (s : Nat) (d : Nat × Nat) : List Nat :=
  force (Nat.add (Nat.mod s 8) d.1) fun f => force (Nat.add (Nat.div s 8) d.2) fun r =>
  cond (Nat.ble 2 f) (cond (Nat.ble f 9) (cond (Nat.ble 2 r) (cond (Nat.ble r 9)
    [Nat.sub (Nat.add (Nat.mul 8 r) f) 18] []) []) []) []

def knightN : List (Nat × Nat) := [(0,1),(0,3),(1,0),(1,4),(3,0),(3,4),(4,1),(4,3)]

/-- Squares attacked from s on an otherwise empty board. -/
noncomputable def hits (c : Color) (k : Kind) (s : Nat) : List Nat :=
  match k with
  | .knight => knightN.flatMap (hop s)
  | .bishop => slideTo bishopN s
  | .rook => slideTo rookN s
  | .queen => slideTo (rookN ++ bishopN) s
  | .pawn => match c with
    | .white => [(1,3),(3,3)].flatMap (hop s)
    | .black => [(1,1),(3,1)].flatMap (hop s)
  | .king => []

def cA : Nat := 0xfefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefe
def cH : Nat := 0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f
def r1 : Nat := 0xffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00
def r8 : Nat := 0xffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff
def rA : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000
def rH : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def q1 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def q8 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- Pairs in which the man attacks the other king, with nothing else on the board
except the king of its own colour. -/
noncomputable def solo (c : Color) (k : Kind) (s : Nat) : Nat :=
  cup (fun z => less (line (!isW c) z) (cup (line (isW c)) (btw z s))) (hits c k s)

/-- Pairs in which a man on q stands between s and the king attacked from s. -/
noncomputable def hide (c : Color) (s q : Nat) : Nat := cup (line (!isW c)) (beyond s q)

/-- Pairs in which the man attacks past all the blockers in L. -/
noncomputable def att (c : Color) (k : Kind) (s : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (solo c k s)
    (fun q _ m => force m fun m => force (hide c s q) fun h => less m h) L

/-- Pairs with a king on p. -/
def exc (p : Nat) : Nat := Nat.lor (line true p) (line false p)

/-- One step of the white king. -/
noncomputable def spreadW (m : Nat) : Nat :=
  force (Nat.lor (Nat.land (Nat.shiftLeft m 1) cA) (Nat.land (Nat.shiftRight m 1) cH)) fun s =>
  force (Nat.lor m s) fun y =>
  Nat.lor s (Nat.lor (Nat.land (Nat.shiftLeft y 8) r1) (Nat.land (Nat.shiftRight y 8) r8))

/-- One step of the black king. -/
noncomputable def spreadB (m : Nat) : Nat :=
  force (Nat.lor (Nat.land (Nat.shiftLeft m 64) rA) (Nat.land (Nat.shiftRight m 64) rH)) fun s =>
  force (Nat.lor m s) fun y =>
  Nat.lor s (Nat.lor (Nat.land (Nat.shiftLeft y 512) q1) (Nat.land (Nat.shiftRight y 512) q8))

end Chess.Few.Four.Grid
