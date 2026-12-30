import ChessBound.Invariant
import ChessBound.Few.Tree

namespace Chess.Few

/-- More than one file or more than one rank apart. -/
def far (x y : Sq) : Bool :=
  file x + 1 < file y || file y + 1 < file x ||
  rank x + 1 < rank y || rank y + 1 < rank x

/-- King steps exclude staying put. -/
def step (x y : Sq) : Bool := x != y && !far x y

/-- A field is a five-bit depth followed by a six-bit predecessor square. -/
def field (x y : Sq) : Nat := (rows[x.val]?.getD 0 >>> (11 * y.val)) % 2048

def depth (x y : Sq) : Nat := field x y / 64

def source (x y : Sq) : Sq := ⟨field x y % 64, Nat.mod_lt _ (by decide)⟩

/-- Back up one move, exchanging the roles of the two kings. -/
def valid (x y : Sq) : Bool :=
  let z := source x y
  !far x y || (x == 4 && y == 29) ||
    (far z x && step z y && depth z x < depth x y)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- The kernel checks every entry, including the decrease to its parent. -/
theorem tree_ok : allSq.all (fun x => allSq.all (valid x)) = true := by decide +kernel

/-- Every allowed ordered pair is a root or has a strictly earlier parent. -/
theorem parent {x y : Sq} (h : far x y = true) :
    (x = 4 ∧ y = 29) ∨ ∃ z, far z x = true ∧ step z y = true ∧ depth z x < depth x y := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp tree_ok x (mem_allSq x)) y (mem_allSq y)
  simp [valid, h, and_assoc] at v
  exact v.imp_right fun w => ⟨source x y, w⟩

end Chess.Few
