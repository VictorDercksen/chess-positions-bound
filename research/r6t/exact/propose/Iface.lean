import ChessBound.R6Iface
/-! Proposal: S1 with exact constants for machine `E` (types 0 to 2 of the square of D's king). `TableS2` keeps its form. -/
namespace Chess.R6
open Count R5 T

/-- As `Col6`; new: diagonal lines of `M`'s king have the color `c'` of its square, knight squares the other one. -/
structure Col6c (c : Bool) (l : List Of) : Prop where
  m : ∃ c', ∀ x ∈ l, (x.m = .g → x.dark = c') ∧ (x.m = .h → x.dark = !c')
  d : ∀ x ∈ l, (x.d = .g → x.dark = c) ∧ (x.d = .h → x.dark = !c)

theorem Col6c.col6 {c : Bool} {l : List Of} (h : Col6c c l) : Col6 c l :=
  ⟨let ⟨c', hc⟩ := h.m; ⟨!c', fun x hx hh => (hc x hx).2 hh⟩, h.d⟩

/-- Correction for color `X`: 0, or `4 ^ e` if color `X` has `e ≥ 1` more doubly classified officers than free ones. -/
def badX (X : Bool) (l : List Of) : Nat := let k := l.filter (·.dark == X); if dbl6 k ≤ fre6 k then 0 else 4 ^ (dbl6 k - fre6 k)

/-- S1 for the types 0 to 2 of D's king; for the types 3 to 5 the statement stays as it is. -/
def TableS1E : Prop := ∀ tm < 6, ∀ td < 3, ∀ (l : List Of) (c : Bool) (a b f : Nat), Few6 tm td l → Col6c c l →
  l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 64 * 2 ^ 20 * 8000 ^ l.length ≤ fac6 tm td l.length * c6 td l.length a b f * wt6 td l * (64 + 3 * (badX true l + badX false l))
end Chess.R6
