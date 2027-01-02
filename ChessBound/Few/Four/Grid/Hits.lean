import ChessBound.Few.Four.Grid.MaskSpec

/-! Finite checks of the fast geometry against the directions in the rules. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bits (l : List Nat) : List Bool := (List.range 64).map l.contains

theorem slider_hits : ∀ k ∈ [Kind.bishop,.rook], ∀ s : Sq, ∀ z : Sq,
    (hits .white k s.val).contains z.val = check (fun _ => none) .white k z s := by decide +kernel

theorem queen_hits : ∀ s : Sq, ∀ z : Sq,
    (hits .white .queen s.val).contains z.val = check (fun _ => none) .white .queen z s := by
  decide +kernel

theorem knight_hits : ∀ s : Sq, ∀ z : Sq,
    (hits .white .knight s.val).contains z.val = check (fun _ => none) .white .knight z s := by
  decide +kernel

theorem pawn_hits : ∀ c ∈ [Color.white,.black], ∀ s : Sq, ∀ z : Sq,
    (hits c .pawn s.val).contains z.val = check (fun _ => none) c .pawn z s := by decide +kernel

theorem hits_lt : ∀ c ∈ [Color.white,.black], ∀ k ∈ [Kind.pawn,.knight,.bishop,.rook,.queen], ∀ s : Sq,
    (hits c k s.val).all (fun z => Nat.ble (z+1) 64) = true := by decide +kernel

theorem hits_ok (c : Color) (k : Kind) (nk : k ≠ .king) (s z : Sq) :
    z.val ∈ hits c k s.val ↔ check (fun _ => none) c k z s = true := by
  rw [← List.contains_iff_mem]
  have e : (hits c k s.val).contains z.val = check (fun _ => none) c k z s := by
    cases k with
    | king => exact (nk rfl).elim
    | pawn => exact pawn_hits c (by cases c <;> decide) s z
    | knight => exact (by cases c <;> exact knight_hits s z)
    | bishop => exact (by cases c <;> exact slider_hits .bishop (by decide) s z)
    | rook => exact (by cases c <;> exact slider_hits .rook (by decide) s z)
    | queen => exact (by cases c <;> exact queen_hits s z)
  rw [e]

end Chess.Few.Four.Grid
