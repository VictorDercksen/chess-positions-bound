import ChessBound.R6Iface
import ChessBound.R6ConstE
/-!
# Interface with exact constants for D's king on the edge

Two machines, two pairs of statements:

* `D`'s king of type 3 to 5 (machine `I`): `TableS1I`, `TableS2I`, that is `TableS1`, `TableS2` of `R6Iface` for these types, same constants.
* `D`'s king of type 0 to 2 (machine `E`): `TableS1E`, `TableS2E` with the constants of `R6ConstE`.

What is new for `E`, only in S1:
* hypothesis `Col6E`: also the diagonal first men at `M`'s king have the color of its square (knight squares have the other one, as in `Col6`);
* the term for bad shapes: one term for each COLOR of the squares, `4 ^ e` if this color has `e ≥ 1` more doubly classified officers than free ones.

`TableS2E` has the hypotheses and the term for bad shapes of `TableS2`; only the constants and the factors change.
-/

namespace Chess.R6
open Count R5 T

/-! ## Constants of machine `E` -/

def c6E (n a b f : Nat) : Nat := (((cXE.getD n []).getD a []).getD b []).getD f 0
def fac6E (tm td n : Nat) : Nat := ((fXE.getD (grp6 tm) []).getD td []).getD n 0
def mfac6E (tm td n : Nat) : Nat := ((mXE.getD (grp6 tm) []).getD td []).getD n 0

/-! ## Colors and bad shapes -/

/-- Colors: `c'` is the color of the square of `M`'s king, `c` that of `D`'s king. Nothing is said about orthogonal lines. -/
structure Col6E (c : Bool) (l : List Of) : Prop where
  m : ∃ c', ∀ x ∈ l, (x.m = .g → x.dark = c') ∧ (x.m = .h → x.dark = !c')
  d : ∀ x ∈ l, (x.d = .g → x.dark = c) ∧ (x.d = .h → x.dark = !c)

theorem Col6E.col6 {c : Bool} {l : List Of} (h : Col6E c l) : Col6 c l :=
  ⟨let ⟨c', hc⟩ := h.m; ⟨!c', fun x hx hh => (hc x hx).2 hh⟩, h.d⟩

/-- Officers on squares of color `X` with a class at both kings, and those without a class. -/
def dblX (X : Bool) (l : List Of) : Nat := l.countP fun x => (x.dark == X) && (decide (x.m ≠ .n) && decide (x.d ≠ .n))
def freX (X : Bool) (l : List Of) : Nat := l.countP fun x => (x.dark == X) && (decide (x.m = .n) && decide (x.d = .n))

/-- Correction for the color `X`: 0, or `4 ^ e` if there are `e ≥ 1` more doubly classified officers than free ones on `X`. -/
def badX (X : Bool) (l : List Of) : Nat := if dblX X l ≤ freX X l then 0 else 4 ^ (dblX X l - freX X l)

/-! ## Statements -/

/-- S1, `D`'s king on the edge. -/
def TableS1E : Prop := ∀ tm < 6, ∀ td < 3, ∀ (l : List Of) (c : Bool) (a b f : Nat), Few6 tm td l → Col6E c l →
  l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 64 * 2 ^ 20 * 8000 ^ l.length ≤
    fac6E tm td l.length * c6E l.length a b f * wt6 td l * (64 + 3 * (badX true l + badX false l))

/-- S2, `D`'s king on the edge. -/
def TableS2E : Prop := ∀ tm < 6, ∀ td < 3, ∀ (ty : DC.PTy) (l : List Of) (mk : List Mark) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6 c l → MkOK ty c mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l mk * 16 * 100 * 2 ^ 20 * 512 ^ l.length ≤
    mfac6E tm td (l.length + mk.length) * c6E (l.length + mk.length) a b f * rT ty * wt62 l * (16 + 3 * bad6 l)

/-- S1, `D`'s king not on the edge: as before. -/
def TableS1I : Prop := ∀ tm < 6, ∀ td < 6, 3 ≤ td → ∀ (l : List Of) (c : Bool) (a b f : Nat), Few6 tm td l → Col6 c l →
  l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 32 * 2 ^ 20 * 8000 ^ l.length ≤ fac6 tm td l.length * c6 td l.length a b f * wt6 td l * (32 + 3 * bad6 l)

/-- S2, `D`'s king not on the edge: as before. -/
def TableS2I : Prop := ∀ tm < 6, ∀ td < 6, 3 ≤ td → ∀ (ty : DC.PTy) (l : List Of) (mk : List Mark) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6 c l → MkOK ty c mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l mk * 16 * 100 * 2 ^ 20 * 512 ^ l.length ≤
    mfac6 tm td (l.length + mk.length) * c6 td (l.length + mk.length) a b f * rT ty * wt62 l * (16 + 3 * bad6 l)

theorem TableS1.toI (h : TableS1) : TableS1I := fun tm htm td htd _ => h tm htm td htd
theorem TableS2.toI (h : TableS2) : TableS2I := fun tm htm td htd _ => h tm htm td htd

end Chess.R6
