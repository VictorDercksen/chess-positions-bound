import ChessBound.HomePawns.Material

/-! Four ternary digits, least significant first in a1, h1, a8, h8
order. A retained right is distinct from a rook that has returned. -/
namespace Chess.HomePawns

abbrev RookId := Fin 81
abbrev Digit := Fin 3
def right (r : Castling) : Wing → Bool
  | 0 => r.wq | 1 => r.wk | 2 => r.bq | _ => r.bk

def readDigit (p : Position) (i : Wing) : Digit :=
  if right p.castling i then 0
  else if p.board (corner i) = some (rook i) then 1 else 2

def pack (a b c d : Digit) : RookId :=
  Fin.ofNat 81 (a.val + 3 * b.val + 9 * c.val + 27 * d.val)

def rookId (p : Position) : RookId :=
  pack (readDigit p 0) (readDigit p 1) (readDigit p 2) (readDigit p 3)

def digit (r : RookId) (i : Wing) : Digit := Fin.ofNat 3 (r.val / 3^i.val)

def place (r : RookId) (i : Wing) : Sq :=
  if digit r i = 2 then inner i else corner i

def rights (r : RookId) : Castling :=
  ⟨digit r 1 == 0, digit r 0 == 0, digit r 3 == 0, digit r 2 == 0⟩

theorem digit_pack (p : Position) (i : Wing) : digit (rookId p) i = readDigit p i := by
  have test : ∀ a b c d : Digit,
      digit (pack a b c d) 0 = a ∧ digit (pack a b c d) 1 = b ∧
      digit (pack a b c d) 2 = c ∧ digit (pack a b c d) 3 = d := by decide +kernel
  have t := test (readDigit p 0) (readDigit p 1) (readDigit p 2) (readDigit p 3)
  have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases all with rfl|rfl|rfl|rfl
  · exact t.1
  · exact t.2.1
  · exact t.2.2.1
  · exact t.2.2.2

theorem pack_digit : ∀ r : RookId, pack (digit r 0) (digit r 1) (digit r 2) (digit r 3) = r :=
  by decide +kernel

theorem rights_read (p : Position) : rights (rookId p) = p.castling := by
  have bit (i : Wing) : (digit (rookId p) i == 0) = right p.castling i := by
    rw [digit_pack, readDigit]
    split <;> rename_i h
    · rw [h]; rfl
    · rw [Bool.eq_false_iff.mpr h]; split <;> rfl
  unfold rights
  rw [bit,bit,bit,bit]
  rfl

theorem retained {p : Position} (hp : Reachable p) (i : Wing)
    (h : right p.castling i) : p.board (corner i) = some (rook i) := by
  have inv := (reachable_inv hp).castling
  have all : ∀ j : Wing, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases all i with rfl|rfl|rfl|rfl
  · exact (inv.wq h).2
  · exact (inv.wk h).2
  · exact (inv.bq h).2
  · exact (inv.bk h).2

theorem place_read {p : Position} (hp : Reachable p) (i : Wing) :
    place (rookId p) i = rookSquare p.board i := by
  rw [place, digit_pack, readDigit, rookSquare]
  by_cases e : right p.castling i = true
  · simp [e, retained hp _ e]
  · simp [e]

theorem slot_wing : ∀ c : Color, ∀ s : Sq, slot c s →
    (s = corner (wing s) ∨ s = inner (wing s)) ∧ owner (wing s) = c := by
  intro c; cases c <;> decide +kernel

theorem at_rook {p : Position} (hp : Reachable p) (h : Dense p) (i : Wing) :
    p.board (place (rookId p) i) = some (rook i) := by
  have found := (rook_square hp h i _).mpr (place_read hp i)
  simp only [onWing, Bool.and_eq_true, beq_iff_eq] at found
  exact found.2

end Chess.HomePawns
