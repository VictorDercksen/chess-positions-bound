import ChessBound.HomePawns.Masks

/-! Forward propagation. A rook may move from its original corner to the
inner slot, then back once. Within a rook configuration propagate knight
jumps in alternating half-steps, retaining all previous discoveries. -/
namespace Chess.HomePawns.Bits

def deltas : List Nat := [3,5,6,7,9,10,15,17]
def origin (up : Bool) (d : Nat) (y : Cell) :=
  Fin.ofNat 40 (if up then y.val - d else y.val + d)
def allowed (up : Bool) (d : Nat) (y : Cell) : Bool :=
  let x := origin up d y
  (if up then y.val == x.val+d else x.val == y.val+d) &&
    travel .knight (square x) (square y)

def shiftSet (a : Axis) (up : Bool) (d x : Nat) :=
  (if up then x <<< (d * stride a) else x >>> (d * stride a)) &&&
    line a (allowed up d)
def jumps (a : Axis) (x : Nat) :=
  join deltas fun d => shiftSet a true d x ||| shiftSet a false d x

def source (r : RookId) (c : Color) (x : Nat) :=
  x &&& turnSet r c &&& neg (check c)
def dest (r : RookId) (c : Color) (x : Nat) :=
  x &&& valid r &&& turnSet r c.opp

def advance (r : RookId) (c : Color) (x : Nat) :=
  let y := source r c x
  x ||| dest r c (match c with
    | .white => jumps 0 y ||| jumps 1 y
    | .black => jumps 2 y ||| jumps 3 y)

def prev (r : RookId) (i : Wing) : RookId :=
  Fin.ofNat 81 (if digit r i = 2 then r.val - 2*3^i.val else r.val + 3^i.val)

def entry (r : RookId) (i : Wing) :=
  let q := prev r i
  if digit r i = 0 then 0 else dest r (owner i) (source q (owner i) (target q))

def seeds (r : RookId) :=
  if r = 0 then variants (quad 1 2 37 38)
  else join (List.finRange 4) (entry r)

def flood (r : RookId) : Nat → Nat
  | 0 => seeds r
  | n+1 => advance r (if n%2 = 0 then .white else .black) (flood r n)

def verify (r : RookId) (k : Nat) : Bool := (target r &&& flood r k) == target r

end Chess.HomePawns.Bits
