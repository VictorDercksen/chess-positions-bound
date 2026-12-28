import ChessBound.R6TabKer
/-!
# Exact constants, part 1: definitions for the kernel

The number of letterings of a list of officers is computed by a recursion over the officers with a class at `M`'s king. An officer of color
`c` with class `x` is a free officer of this color, minus the cases in which a man of `D` stands there and attacks along `x`. What
remains are officers with a class at `D`'s king only and free ones; for these the numbers are in a table (`R6ExBase`).

One number has a digit of 80 bits for every pair (class vector `i` at `D`'s king, number `F0` of free officers on squares of color 0):
position `150 * F0 + index of i`. Color 0 is the color of `D`'s king. A state `(q, r, n, d, l)` is the start of the count of promoted men of `D`.
-/

namespace Chess.R5.T.Ex
open Count

set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-- Class vectors at `D`'s king on the edge: orthogonal of color 0 and 1, diagonal (color 0), knight (color 1). -/
structure Iv where
  o0 : Nat
  o1 : Nat
  g : Nat
  h : Nat
  deriving DecidableEq, Repr, Inhabited

def Iv.s (i : Iv) : Nat := i.o0 + i.o1 + i.g + i.h

/-- All 150 vectors, by size. -/
def Is : List Iv :=
  (List.range 10).flatMap fun s => ((List.range 4).flatMap fun a => (List.range (4 - a)).flatMap fun b => (List.range 3).flatMap fun g =>
    (List.range 5).map fun h => (⟨a, b, g, h⟩ : Iv)).filter fun i => Nat.beq i.s s

/-- Base of the digits. -/
abbrev Bx : Nat := 1208925819614629174706176

/-- Key of a number: officers in all, state of `D`, limits `A` of `M`, `M` of `D`, `C` of both. -/
structure Ky where
  t : Nat
  q : Nat
  r : Nat
  n : Nat
  d : Nat
  l : Nat
  A : Nat
  M : Nat
  C : Nat

/-! ## The recursion

`Kt` is a number of the table together with the entries for one more man of `D` (rook, queen, knight, bishop of color 0, of color 1). Every
entry is a constant, so the cache of the kernel compares only names. `Mc` is the list of the masks: digits with `|i| + F0 ≤ m`, `m` growing. -/

inductive Kt where
  | dead : Kt
  | node (u : Nat) (r q n b0 b1 : Kt) : Kt

inductive Mc where
  | nil : Mc
  | cons (m : Nat) (next : Mc) : Mc

noncomputable def Kt.u (k : Kt) : Nat := Kt.rec 0 (fun u _ _ _ _ _ _ _ _ _ _ => u) k
noncomputable def Kt.r (k : Kt) : Kt := Kt.rec .dead (fun _ r _ _ _ _ _ _ _ _ _ => r) k
noncomputable def Kt.q (k : Kt) : Kt := Kt.rec .dead (fun _ _ q _ _ _ _ _ _ _ _ => q) k
noncomputable def Kt.n (k : Kt) : Kt := Kt.rec .dead (fun _ _ _ n _ _ _ _ _ _ _ => n) k
noncomputable def Kt.b0 (k : Kt) : Kt := Kt.rec .dead (fun _ _ _ _ b _ _ _ _ _ _ => b) k
noncomputable def Kt.b1 (k : Kt) : Kt := Kt.rec .dead (fun _ _ _ _ _ b _ _ _ _ _ => b) k

/-- 150 digits of 80 bits. -/
abbrev sh : Nat := 12000

/-- Officers with a class at `M`'s king: class and color (`true`: color 0). -/
noncomputable def RR (js : List (Fl × Bool)) : Kt → Mc → Nat :=
  List.rec (fun k _ => k.u)
    (fun x _ ih k m => Kt.rec (motive := fun _ => Nat) 0 (fun _ r q n b0 b1 _ _ _ _ _ =>
      Mc.rec (motive := fun _ => Nat) 0 (fun mk nx _ =>
        Nat.sub (Bool.rec (Nat.land (ih k nx) mk) (Nat.shiftRight (ih k nx) sh) x.2)
          (Fl.rec (motive := fun _ => Nat) 0 (Nat.add (ih r m) (ih q m)) (Nat.add (ih (Bool.rec b1 b0 x.2) m) (ih q m)) (ih n m) x.1)) m) k) js

end Chess.R5.T.Ex
