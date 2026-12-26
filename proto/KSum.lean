import ChessBound.KAuto
import ChessBound.CountCC
/-!
# Prototype: geometry sum for one king square with condition K (cost measurement only)

NOT PROVED. This file computes the number that a verified count would have to compute, so that the
kernel evaluation can be timed. It is not part of the library build.

Own king: black, on file `f`, rank `r`. Differences to `CountGeo`:
* The board is cut at the king's file. The left part has the files a to king, the right part the
  others. Each part is summed from the edge of the board towards the king, with the state
  (automaton state, open rays, enemy king placed). The automaton is symmetric under reflection, so
  the same tables serve both directions. The parts are joined by products of packed polynomials.
* "Empty or other man" is summed out: such a cell contributes `Y = 1 + X`. A polynomial is stored in
  the variable `D`: the total power of `Y` is `62 - a - b - D`. Only cells on rays and cells a
  knight's move away raise `D`. The number of men is recovered in the table `ccY`.
* Rays use the basis `S`, `O` ("3 times closed", "still open"): a pawn or enemy king on the ray
  gives `S := S + O, O := 0`, any other cell gives `O := O * Y^-1`. All weights are nonnegative.
-/

namespace Chess.KP

structure Lay where
  /-- bits per digit, digits for `D` -/
  (B R : Nat)

/-- Digit position of white pawns, black pawns, matched pairs. -/
def Lay.pos (L : Lay) (a b m : Nat) : Nat := L.B * (L.R * ((a * 9 + b) * 9 + m))

def sumL {α : Type} (l : List α) (f : α → Nat) : Nat := l.foldl (fun s a => Nat.add s (f a)) 0

/-- Mask of the digits that stay valid when `da` white and `db` black pawns are added. -/
def Lay.mask (L : Lay) (da db : Nat) : Nat :=
  let blk := 2 ^ (L.B * (L.R * 9)) - 1
  let row := sumL (List.range (9 - db)) fun b => blk <<< L.pos 0 b 0
  sumL (List.range (9 - da)) fun a => row <<< L.pos a 0 0

/-! ## Pawn words of one file: class, white, black, matched -/

structure Combo where
  (k a b m : Nat)
  deriving DecidableEq, Repr

/-- State while reading a file: code, unmatched white pawns, statistics. -/
structure Rd where
  (n u a b m : Nat)

def Rd.w (s : Rd) : Rd := ⟨2 * s.n + 1, s.u + 1, s.a + 1, s.b, s.m⟩
def Rd.bl (s : Rd) : Rd :=
  if s.u = 0 then ⟨2 * s.n, 0, s.a, s.b + 1, s.m⟩ else ⟨2 * s.n, s.u - 1, s.a, s.b + 1, s.m + 1⟩

def words : Nat → List Rd
  | 0 => [⟨1, 0, 0, 0, 0⟩]
  | n + 1 => ⟨1, 0, 0, 0, 0⟩ :: (words n).flatMap fun s => [s.w, s.bl]

def Rd.combo (s : Rd) : Combo := ⟨ccls s.n, s.a, s.b, s.m⟩

def combos : List Combo := (words 6).foldl (fun l s => if l.contains s.combo then l else l ++ [s.combo]) []

/-! ## File polynomials -/

/-- Partial filling: reader, enemy king, open rays (up, horizontal, down), `D`, weight. -/
structure Pt where
  (s : Rd) (x : Nat) (u h d : Bool) (D w : Nat)

inductive Ty | norm | kn | up | hor | down
  deriving DecidableEq

def ty (r i y : Nat) : Ty :=
  if y == r + i then .up else if y == r then .hor else if y + i == r then .down
  else if (i == 1 && (y == r + 2 || y + 2 == r)) || (i == 2 && (y == r + 1 || y + 1 == r)) then .kn
  else .norm

def Pt.close (t : Ty) (p : Pt) : Pt :=
  match t with
  | .up => { p with u := false } | .hor => { p with h := false } | .down => { p with d := false }
  | .kn => { p with w := p.w * 8 } | .norm => p

/-- Read cell `y` of the file at distance `i`. -/
def cell (r i y : Nat) (p : Pt) : List Pt :=
  let t := ty r i y
  let free : List Pt := match t with
    | .norm => [p]
    | .kn => [{ p with w := p.w * 7 }, { p with D := p.D + 1 }]
    | .up => [if p.u then { p with D := p.D + 1 } else p]
    | .hor => [if p.h then { p with D := p.D + 1 } else p]
    | .down => [if p.d then { p with D := p.D + 1 } else p]
  let q := p.close t
  let pawns := if 1 ≤ y ∧ y ≤ 6 then
      (if i == 1 && y + 1 == r then [] else [{ q with s := q.s.w }]) ++ [{ q with s := q.s.bl }]
    else []
  let king := if p.x == 0 && !(i == 1 && y ≤ r + 1 && r ≤ y + 1) then [{ q with x := 1 }] else []
  free ++ pawns ++ king

/-- Ray sets that can be open before the file at distance `i` (`n` files on this side). -/
def rays (r n i : Nat) : List (Bool × Bool × Bool) :=
  if n < i then [(false, false, false)] else
  (if r + i ≤ 7 then [false, true] else [false]).flatMap fun u =>
    [false, true].flatMap fun h => (if i ≤ r then [false, true] else [false]).map fun d => (u, h, d)

def idx [BEq α] (l : List α) (a : α) : Nat := (l.idxOf? a).getD 99

/-- Entry of a file table: open rays after the file, enemy king, polynomial in `D`. -/
structure Ent where
  (rho dx q : Nat)
  deriving DecidableEq

/-- Collect fillings by combination and entry; result: per combination the list of entries. -/
def collect (B : Nat) (l : List (Combo × Nat × Nat × Nat × Nat)) : List (List Ent) :=
  let t : Array (List Ent) := l.foldl (fun t (c, rho, dx, D, w) =>
    t.modify (idx combos c) fun es =>
      let v := w <<< (B * D)
      if es.any (fun e => e.rho == rho && e.dx == dx) then
        es.map fun e => if e.rho == rho && e.dx == dx then { e with q := e.q + v } else e
      else ⟨rho, dx, v⟩ :: es) (Array.replicate combos.length [])
  t.toList

/-- Table of the file at distance `i` for the open rays `ρ` in front of it. -/
def fileRaw (r n i : Nat) (ρ : Bool × Bool × Bool) : List (Combo × Nat × Nat × Nat × Nat) :=
  let ps := (List.range 8).foldl (fun l y => l.flatMap (cell r i y))
    [⟨⟨1, 0, 0, 0, 0⟩, 0, ρ.1, ρ.2.1, ρ.2.2, 0, 1⟩]
  ps.map fun p =>
    let last := i == n
    let k := (p.u && decide (r + i + 1 ≤ 7) && !last, p.h && !last, p.d && decide (i + 1 ≤ r) && !last)
    (p.s.combo, idx (rays r n (i + 1)) k, p.x, p.D, p.w)

def knT (r n : Nat) : Nat :=
  ((List.range 8).filter fun y => n ≥ 1 && ty r 1 y = .kn).length +
  ((List.range 8).filter fun y => n ≥ 2 && ty r 2 y = .kn).length

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- `fileT r n i`: for each set of open rays the table; for `i = 1` summed with the start weights. -/
def fileT (B r n i : Nat) : List (List (List Ent)) :=
  if i = 1 then
    let on := b2n (decide (r + 1 ≤ 7)) + 1 + b2n (decide (1 ≤ r))
    [collect B ((rays r n 1).flatMap fun ρ =>
      let c := 3 ^ (on - (b2n ρ.1 + b2n ρ.2.1 + b2n ρ.2.2)) * 4 ^ (3 - on) * 8 ^ (4 - knT r n)
      (fileRaw r n 1 ρ).map fun (a, b, x, D, w) => (a, b, x, D, w * c))]
  else (rays r n i).map fun ρ => collect B (fileRaw r n i ρ)

/-- King's file: `u`, `d` are the distances of the first pawns or enemy king, 0 if none so far. -/
def kingT (B r : Nat) : List (List (List Ent)) :=
  let step := fun (l : List (Rd × Nat × Nat × Nat)) (y : Nat) => l.flatMap fun (s, x, dn, up) =>
    if y == r then [(s, x, dn, up)] else
    let dn' := if y < r then r - y else dn
    let up' := if y > r && up == 0 then y - r else up
    [(s, x, dn, up)] ++
    (if 1 ≤ y ∧ y ≤ 6 then [(s.w, x, dn', up'), (s.bl, x, dn', up')] else []) ++
    (if x == 0 && !(y ≤ r + 1 && r ≤ y + 1) then [(s, 1, dn', up')] else [])
  let ps := (List.range 8).foldl step [(⟨1, 0, 0, 0, 0⟩, 0, 0, 0)]
  [collect B (ps.flatMap fun (s, x, dn, up) =>
    let p := if dn == 0 then r else dn - 1
    let q := if up == 0 then 7 - r else up - 1
    [(0, 9), (p, 3), (q, 3), (p + q, 1)].map fun (D, w) => (s.combo, 0, x, D, w))]

/-! ## Plan of the automaton -/

/-- For a target state: sources, and the pawn combinations (index and statistics) that lead there. -/
abbrev Plan := List (List (List Nat × List (Nat × Nat × Nat × Nat)))

def plan (A : KAut) (d : Nat) : Plan :=
  let cs := combos
  (List.range (A.size.getD (d + 1) 0)).map fun s' => (List.range 15).filterMap fun k =>
    let src := (List.range (A.size.getD d 0)).filter fun s => A.step d s k = s'
    if src.isEmpty then none else
    some (src, (List.range cs.length).filterMap fun j =>
      let c := cs.getD j ⟨0, 0, 0, 0⟩
      if c.k = k then some (j, c.a, c.b, c.m) else none)

/-! ## One file -/

/-- Polynomials by automaton state, open rays, enemy king. -/
abbrev Vec := List (List (List Nat))

def get3 (V : Vec) (s ρ x : Nat) : Nat := ((V.getD s []).getD ρ []).getD x 0

/-- One entry of the next vector. -/
def entry (L : Lay) (masks : List (List Nat)) (T : List (List Ent)) (V : Vec)
    (pl : List (List Nat × List (Nat × Nat × Nat × Nat))) (x : Nat) : Nat :=
  sumL pl fun (src, cs) =>
    let rows := src.map fun s => V.getD s []
    sumL cs fun (j, a, b, m) =>
      let M := (masks.getD a []).getD b 0
      Nat.shiftLeft (sumL (T.getD j []) fun e =>
        if Nat.ble e.dx x then
          Nat.mul e.q (Nat.land M (sumL rows fun R => (R.getD e.rho []).getD (Nat.sub x e.dx) 0))
        else 0) (L.pos a b m)

def masksOf (L : Lay) : List (List Nat) :=
  (List.range 7).map fun a => (List.range (7 - a)).map fun b => L.mask a b

def stepV (L : Lay) (masks : List (List Nat)) (T : List (List (List Ent))) (P : Plan) (V : Vec) : Vec :=
  P.map fun pl => T.map fun t => [entry L masks t V pl 0, entry L masks t V pl 1]

/-! ## Joining both parts -/

/-- Layout of the products: white pawns on top, 17 values for black pawns. -/
def Lay.pos2 (L : Lay) (a b m : Nat) : Nat := L.B * (L.R * ((a * 17 + b) * 9 + m))

/-- Change of the layout. -/
def conv (L L2 : Lay) (p : Nat) : Nat :=
  let ones := 2 ^ L.B - 1
  sumL (List.range 9) fun a => Nat.shiftLeft (
    let pa := Nat.land (Nat.shiftRight p (L.pos a 0 0)) (2 ^ L.pos 1 0 0 - 1)
    sumL (List.range 9) fun b => Nat.shiftLeft (
      let pb := Nat.land (Nat.shiftRight pa (L.pos 0 b 0)) (2 ^ L.pos 0 1 0 - 1)
      sumL (List.range (min a b + 1)) fun m => Nat.shiftLeft (
        let pm := Nat.land (Nat.shiftRight pb (L.pos 0 0 m)) (2 ^ L.pos 0 0 1 - 1)
        sumL (List.range L.R) fun D =>
          Nat.shiftLeft (Nat.land (Nat.shiftRight pm (L.B * D)) ones) (L2.B * D))
        (L2.pos2 0 0 m)) (L2.pos2 0 b 0)) (L2.pos2 a 0 0)

/-- Least number of captures for a state of the left and one of the right part. -/
def join (A : KAut) (dl s t : Nat) : Nat :=
  let flip := [0, 2, 1, 4, 3, 5]
  let cost := [0, 1, 1, 1, 1, 2]
  (List.range 6).foldl (fun v e => min v
    (A.V dl s e + A.V (8 - dl) t (flip.getD e 0) - cost.getD e 0)) (A.cap + 1)

/-- Products for the value `v`: pairs (left state, right states). -/
def pairs (A : KAut) (dl v : Nat) : List (Nat × List Nat) :=
  (List.range (A.size.getD dl 0)).filterMap fun s =>
    let l := (List.range (A.size.getD (8 - dl) 0)).filter fun t => join A dl s t = v
    if l.isEmpty then none else some (s, l)

/-- Both parts with one enemy king: `U`, `W` in the product layout, indexed by state and king. -/
def joinV (U W : List (List Nat)) (ps : List (Nat × List Nat)) : Nat :=
  sumL ps fun (s, ts) =>
    let u := U.getD s []
    let rows := ts.map fun t => W.getD t []
    Nat.add (Nat.mul (u.getD 0 0) (sumL rows fun R => R.getD 1 0))
      (Nat.mul (u.getD 1 0) (sumL rows fun R => R.getD 0 0))

/-- Table for the last step: `Σ_k C(62 - a - b - D, k) c(k, a, b, m)` over `k ≤ 30 - a - b - v`, for
all `D < R`. Computed as a digit of a product with a packed row of binomial coefficients. -/
def ccRow (R v a b m : Nat) : List Nat :=
  if 30 < a + b + v then List.replicate R 0 else
  let c := sumL (List.range (31 - (a + b + v))) fun k =>
    Nat.shiftLeft (Count.ccOf Count.ccT .black k a b m) (160 * (30 - k))
  (List.range R).map fun D =>
    Nat.land (Nat.shiftRight (Nat.mul c (Nat.pow (2 ^ 160 + 1) (62 - (a + b + D)))) 4800) (2 ^ 160 - 1)

def ccTab (R v : Nat) : List (List (List (List Nat))) :=
  (List.range 9).map fun a => (List.range 9).map fun b => (List.range (min a b + 1)).map fun m =>
    ccRow R v a b m

def inner (B : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | p, c :: cs => Nat.add (Nat.mul (Nat.land p (2 ^ B - 1)) c) (inner B (Nat.shiftRight p B) cs)

/-- Weighted sum of the digits. -/
def value (L : Lay) (T : Nat) (c : List (List (List (List Nat)))) : Nat :=
  sumL (List.range 9) fun a =>
    let ta := Nat.land (Nat.shiftRight T (L.pos2 a 0 0)) (2 ^ L.pos2 1 0 0 - 1)
    sumL (List.range 9) fun b =>
      let tb := Nat.land (Nat.shiftRight ta (L.pos2 0 b 0)) (2 ^ L.pos2 0 1 0 - 1)
      sumL (List.range (min a b + 1)) fun m =>
        inner L.B (Nat.land (Nat.shiftRight tb (L.pos2 0 0 m)) (2 ^ L.pos2 0 0 1 - 1))
          (((c.getD a []).getD b []).getD m [])

end Chess.KP
