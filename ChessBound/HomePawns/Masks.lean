import ChessBound.HomePawns.Grid

namespace Chess.HomePawns.Bits

def quad (x y u v : Cell) : Tuple
  | 0 => x | 1 => y | 2 => u | _ => v

def coords (z : Key) := quad (cell (squares z.w).1) (cell (squares z.w).2)
  (cell (squares z.b).1) (cell (squares z.b).2)

def variants (t : Tuple) :=
  one t ||| one (quad (t 1) (t 0) (t 2) (t 3)) |||
  one (quad (t 0) (t 1) (t 3) (t 2)) ||| one (quad (t 1) (t 0) (t 3) (t 2))

def holes (r : RookId) := join blocked fun i =>
  if (unpack i).r = r then variants (coords (unpack i)) else 0

def base (r : RookId) : Board := fun s =>
  if s = place r (wing s) then some (rook (wing s)) else wall s

def loc (t : Tuple) (a : Axis) := square (t a)
def board (r : RookId) (t : Tuple) : Board := fun s =>
  if loc t 0 = s ∨ loc t 1 = s then some ⟨.white,.knight⟩
  else if loc t 2 = s ∨ loc t 3 = s then some ⟨.black,.knight⟩
  else base r s

def pos (r : RookId) (t : Tuple) (c : Color) : Position := ⟨board r t,c,rights r,none⟩

def distinct (a b : Axis) := neg (relation a b fun x y => x == y)
def available (r : RookId) (a : Axis) := line a fun x => (base r (square x)).isNone
def valid (r : RookId) :=
  distinct 0 1 &&& distinct 0 2 &&& distinct 0 3 &&& distinct 1 2 &&& distinct 1 3 &&&
  distinct 2 3 &&& available r 0 &&& available r 1 &&& available r 2 &&& available r 3

def before (a b : Axis) := join (List.finRange 40) fun x =>
  line a (· == x) &&& neg (tiles (40 * stride b) (low ((x.val+1) * stride b)) (if b = 3 then 0 else 16 - 5*b.val))
def ordered := before 0 1 &&& before 2 3

def dark (a : Axis) := line a fun x => isDark (square x)
def black (r : RookId) :=
  (if darkCount (base r) % 2 = 0 then 0 else whole) ^^^
  dark 0 ^^^ dark 1 ^^^ dark 2 ^^^ dark 3

def turnSet (r : RookId) : Color → Nat
  | .white => neg (black r)
  | .black => black r

def hit (a b : Axis) (s : Sq) := eqAt a s ||| eqAt b s
def check : Color → Nat
  | .white => hit 2 3 21 ||| hit 2 3 19
  | .black => hit 0 1 45 ||| hit 0 1 43
def double : Color → Nat
  | .white => hit 2 3 21 &&& hit 2 3 19
  | .black => hit 0 1 45 &&& hit 0 1 43

def side (r : RookId) (c : Color) :=
  turnSet r c &&& neg (check c.opp) &&& neg (double c)
def target (r : RookId) :=
  valid r &&& (side r .white ||| side r .black) &&& neg (holes r)
def rowBits (r : RookId) := whole &&& (ordered &&& target r)

end Chess.HomePawns.Bits
