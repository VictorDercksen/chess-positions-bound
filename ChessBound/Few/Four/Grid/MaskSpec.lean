import ChessBound.Few.Four.Grid.Mask

namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {w b : Sq} {x y m : Nat}

theorem has_less : Has (less x y) w b ↔ Has x w b ∧ ¬Has y w b := hit_diff

theorem cup_nil {α : Type} {f : α → Nat} : cup f [] = 0 := rfl

theorem cup_cons {α : Type} {f : α → Nat} {a : α} {l : List α} :
    cup f (a :: l) = f a ||| cup f l := by
  change force (cup f l) (fun m => force (f a) fun x => Nat.lor x m) = _
  rw [force_eq,force_eq]; rfl

theorem has_zero : ¬Has 0 w b := by simp [Has]

theorem has_cup {α : Type} {f : α → Nat} {l : List α} :
    Has (cup f l) w b ↔ ∃ a ∈ l, Has (f a) w b := by
  induction l with
  | nil => simp [cup_nil,has_zero]
  | cons a l ih => rw [cup_cons,hit_or,ih]; simp

theorem line_eq : ∀ z : Sq, line true z.val = liftBits false (2^z.val) ∧
    line false z.val = liftBits true (2^z.val) := by decide +kernel

theorem has_line {t : Bool} {z : Sq} : Has (line t z.val) w b ↔ (if t then w else b) = z := by
  cases t
  · rw [(line_eq z).2,hit_lift]
    simp [Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  · rw [(line_eq z).1,hit_lift]
    simp [Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

theorem has_exc {p : Sq} : Has (exc p.val) w b ↔ w = p ∨ b = p := by
  rw [exc]
  change Has (line true p.val ||| line false p.val) w b ↔ _
  rw [hit_or,has_line,has_line]; simp

theorem has_sep : Has sep w b ↔ far w b = true := by
  have e : sep = separated := by decide +kernel
  rw [e,Has,sep_bits]

/-- The king whose colour is t. -/
def at' (t : Bool) (w b : Sq) : Sq := if t then w else b

end Chess.Few.Four.Grid
