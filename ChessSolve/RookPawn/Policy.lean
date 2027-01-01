import ChessSolve.Closed
import ChessBound.Invariant

/-! Black can shuttle between a8 and a7, using b8 when White guards a7.
A pawn on a7 must never get the move against a king on b8. -/
namespace Chess.RookPawn
open Box

def board (w a b : Sq) : Board := fun s =>
  if s = b then some ⟨.black, .king⟩ else
  if s = a then some ⟨.white, .pawn⟩ else
  if s = w then some ⟨.white, .king⟩ else none

def pos (w a b : Sq) (c : Color) : Position :=
  ⟨board w a b, c, ⟨false, false, false, false⟩, none⟩

def pawns : List Sq := [8,16,24,32,40,48]
def posts : List Sq := [56,48,57]

def apart (w b : Sq) : Bool := w != b && !(w ∈ kgT b)

/-- Choose the corner whenever possible. On a8 take the pawn if it is
unguarded. With a guarded pawn on a7, Black is stalemated. -/
def reply (w a b : Sq) : Option Sq :=
  if b != 56 then some 56
  else if apart w 48 then some 48
  else if a != 48 then some 57
  else none

def checkReply (w a b : Sq) : Bool :=
  let p := pos w a b .black
  match reply w a b with
  | none => kingSafe p.board .black && allLegal p (fun _ => false)
  | some d => legal p ⟨b,d,none⟩ && posts.contains d && apart w d &&
      !(d == 57 && a == 48)

/-- Check the policy at all three posts, including check and stalemate. -/
theorem replies :
    (posts.all fun b => pawns.all fun a => allSq.all fun w =>
      a == b || w == a || !apart w b || checkReply w a b) = true := by
  decide +kernel

end Chess.RookPawn
