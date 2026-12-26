import ChessBound.KInv
/-!
# The finite checks behind condition K

The table `X` does not grow when a pawn promotes, leaves, or arrives, and it grows by at most one
when a piece captures a pawn. All columns have at most six pawns.
-/

namespace Chess

/-- All columns with at most `n` pawns. -/
def cwords : Nat → List (List Color)
  | 0 => [[]]
  | n + 1 => [] :: (cwords n).flatMap fun w => [.white :: w, .black :: w]

theorem mem_cwords {n : Nat} {w : List Color} (h : w.length ≤ n) : w ∈ cwords n := by
  induction n generalizing w with
  | zero => cases w <;> simp_all [cwords]
  | succ n ih =>
    cases w with
    | nil => simp [cwords]
    | cons c w =>
      simp only [cwords, List.mem_cons, List.mem_flatMap]
      right
      refine ⟨w, ih (by simpa using h), ?_⟩
      cases c <;> simp

/-- Checks for one pawn of color `c` between `l1` and `l2`. -/
def locChk (l1 l2 : List Color) (c : Color) (l r : Edge) : Bool :=
  let v := l1 ++ l2
  let w := l1 ++ c :: l2
  let w' := l1 ++ c.opp :: l2
  -- captured by a piece
  Nat.ble (X v l r) (X w l r + 1) &&
  -- leaves to the right, to the left
  Nat.ble (X v l (r.add c true)) (X w l r) &&
  Nat.ble (X v (l.add c false) r) (X w l r) &&
  -- arrives from the left, from the right, on an enemy pawn
  Nat.ble (X w (l.add c true) r) (X w' l r) &&
  Nat.ble (X w l (r.add c false)) (X w' l r) &&
  -- the same without a pawn on the square
  Nat.ble (X w (l.add c true) r) (X v l r) &&
  Nat.ble (X w l (r.add c false)) (X v l r)

/-- A pawn arrives and promotes at once. -/
def locPass (w : List Color) (c : Color) (l r : Edge) : Bool :=
  Nat.ble (X w (l.add c true) r) (X w l r) && Nat.ble (X w l (r.add c false)) (X w l r)

/-- The last white or the first black pawn promotes. -/
def locPromo (w : List Color) (l r : Edge) : Bool :=
  Nat.ble (X w l r) (X (w ++ [.white]) l r) && Nat.ble (X w l r) (X (.black :: w) l r)

set_option maxRecDepth 100000 in
theorem loc_all : ((cwords 5).all fun l1 => (cwords (5 - l1.length)).all fun l2 =>
    [Color.white, .black].all fun c => Edge.all.all fun l => Edge.all.all fun r =>
      locChk l1 l2 c l r) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pass_all : ((cwords 6).all fun w => [Color.white, .black].all fun c =>
    Edge.all.all fun l => Edge.all.all fun r => locPass w c l r) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem promo_all : ((cwords 5).all fun w => Edge.all.all fun l => Edge.all.all fun r =>
    locPromo w l r) = true := by decide +kernel

end Chess
