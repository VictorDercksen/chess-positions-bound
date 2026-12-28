import Std.Data.HashMap
/-!
# Numbers for the generated modules

Only the programs use this module: the numbers that they write down are checked by the kernel. The module needs nothing of the project, so it can
be compiled to a library (`research/r6/native.sh`) that `lean` loads with `--load-dynlib`; without the library the interpreter runs the same code.
-/

namespace Chess.R7.Nv

/-- A term: kind (0 empty, 1 officer, 2 pawn, 3 white pawn, 4 the other king, 5 `M`'s king), factors, next state. -/
structure Te where
  (k e w j : Nat)
  deriving Inhabited
/-- A cell: position at `M`'s king (0 no line, 1 right, 2 left), line, terms for each state. -/
structure Ce where
  (p t : Nat)
  l : Array (List Te)
  deriving Inhabited
structure Fi where
  kg : Bool
  sp : Bool
  cs : Array Ce
  inn : Array (List Nat)
  out : Array (Option Nat)
  deriving Inhabited

/-- Digits of 200 bits, all equal to `c`. -/
def rep (n c : Nat) : Nat := c * ((2 ^ (200 * n) - 1) / (2 ^ 200 - 1))
def rp (s : Nat) : Nat := rep 224 (2 ^ s - 1)
def rh (s : Nat) : Nat := rep 320 (2 ^ (200 - s) - 1)
/-- Masks of the closed lines, and of the digits `8 n`. -/
def msk (t : Nat) : Nat := Id.run do
  let mut r := 0
  for i in List.range 8 do
    if (if t < 3 then (i >>> t) % 2 == 0 else i == 0) then r := r + (2 ^ 200 - 1) <<< (200 * i)
  let mut x := 0
  for n in List.range 40 do x := x + r <<< (1600 * n)
  return x

abbrev Me := Std.HashMap Nat Nat

partial def go (mk : Array Nat) (f : Fi) (A : Array (Array Nat)) (r p k j : Nat) (me : Me) : Nat × Me :=
  let key := j + 64 * (r + 16 * (p + 16 * k))
  match me[key]? with
  | some v => (v, me)
  | none => Id.run do
    let mut T := me
    let mut v := 0
    if r == f.cs.size then
      let τ := if k == 0 then (if p < 7 then p else 99) else if f.sp && k - 1 + p ≤ 5 then (match k - 1, p with | 0, 0 => 7 | 0, 1 => 8 | 1, 0 => 9 | a, b => a + b + 1) else 99
      if τ != 99 then
        if let some j' := f.out.getD j none then v := (A.getD j' #[]).getD τ 0
      if f.kg then v := ((v >>> 1400) &&& mk[3]!) * (1 + 2 ^ 200)
    else
      let c := f.cs[r]!
      let h := 200 * 2 ^ c.t
      let M := mk[c.t]!
      for tm in c.l.getD j [] do
        let (a, T') := go mk f A (r + 1) (if tm.k == 2 then p + 1 else if tm.k == 3 then 0 else p) (if tm.k == 3 then p + 1 else k) tm.j T
        T := T'
        if a != 0 then
          v := v + (match tm.k with
            | 0 => tm.e * a
            | 1 => if c.p == 0 then (a * tm.e) >>> 1600 else if c.p == 1 then ((a &&& M) * (tm.e + tm.w * 2 ^ h)) >>> 1600
                else ((a * (tm.w + tm.e * 2 ^ h)) >>> (h + 1600)) &&& M
            | 4 => if c.p == 0 then a else if c.p == 1 then (a &&& M) * (1 + 2 ^ h) else (a &&& M) + ((a >>> h) &&& M)
            | 5 => ((a >>> 200) &&& mk[3]!) <<< 200
            | _ => if c.p == 0 then tm.e * a else if c.p == 1 then (a &&& M) * (tm.e * (1 + 2 ^ h)) else ((a * (tm.e * (1 + 2 ^ h))) >>> h) &&& M)
    return (v, T.insert key v)

/-- One step for all states `L` of a file, `V[t][j]` are the values behind it; entry `j < N` of the result, not rounded. -/
def step (mk : Array Nat) (sb : Nat) (fn : Array (Array (List (Nat × Nat)))) (f : Fi) (L : List Nat) (V : Array (Array Nat)) (N : Nat) : Array (Array Nat) :=
  let rb := rp sb; let hb := rh sb
  let nj := (V.getD 0 #[]).size
  fn.map fun fn => Id.run do
    let A := (Array.range nj).map fun j => fn.map fun l => ((l.foldl (fun s y => s + y.1 * V[y.2]![j]!) 0 + rb) >>> sb) &&& hb
    let mut T : Me := {}
    let mut out := Array.replicate N 0
    for j in L do
      let mut v := 0
      for s in f.inn.getD j [] do
        let (a, T') := go mk f A 0 0 0 s T
        T := T'
        v := v + if f.kg then ((a &&& mk[3]!) + ((a >>> 200) &&& mk[3]!)) <<< 1400 else a
      out := out.set! j v
    return out

def mix (s : Nat) (mx : List (List (Nat × Nat))) (V : Array (Array Nat)) : Array (Array Nat) :=
  let ps := rp s; let hs := rh s
  V.map fun v => (mx.map fun l => ((l.foldl (fun a y => a + y.1 * v[y.2]!) 0 + ps) >>> s) &&& hs).toArray

def rnd (s : Nat) (V : Array (Array Nat)) : Array (Array Nat) :=
  let ps := rp s; let hs := rh s
  V.map fun v => v.map fun x => if x == 0 then 0 else ((x + ps) >>> s) &&& hs

/-- Bits of the largest digit. -/
def bits (x : Nat) : Nat :=
  let y := [7, 6, 5, 4, 3, 2, 1, 0].foldl (fun x k => x ||| (x >>> (200 * 2 ^ k))) x % 2 ^ 200
  if y == 0 then 0 else Nat.log2 y + 1
def maxBits (V : Array (Array Nat)) : Nat := bits (V.foldl (fun a v => v.foldl (· ||| ·) a) 0)

/-- Several entries in the digits of one number: the numbers, and for each entry its number, offset and length (0: the number itself). -/
def pack (v : Array Nat) : Array Nat × Array (Nat × Nat × Nat) := Id.run do
  let len := v.map fun x => max 10 ((bits x + 9) / 10 * 10)
  let mut seen : Std.HashMap UInt64 (List Nat) := {}
  let mut idx : Array Nat := #[]
  let mut same : Array Nat := Array.range v.size
  for i in List.range v.size do
    let h := hash v[i]!
    let l := seen.getD h []
    match l.find? fun j => v[j]! == v[i]! with
    | some j => same := same.set! i j
    | none => seen := seen.insert h (i :: l); idx := idx.push i
  let ord := idx.qsort fun a b => len[a]! > len[b]!
  let mut bins : Array (Nat × Array (Nat × Nat)) := #[]
  let mut start := 0
  for i in ord do
    let l := len[i]!
    let mut done := false
    -- full numbers at the beginning
    while start < bins.size && bins[start]!.1 ≥ 190 do start := start + 1
    for b in [start:bins.size] do
      if bins[b]!.1 + l ≤ 200 then
        bins := bins.modify b fun x => (x.1 + l, x.2.push (i, x.1))
        done := true
        break
    unless done do bins := bins.push (l, #[(i, 0)])
  let mut out : Array (Nat × Nat × Nat) := Array.replicate v.size (0, 0, 0)
  let mut C : Array Nat := #[]
  for b in bins do
    let c := b.2.foldl (fun s y => s + v[y.1]! <<< y.2) 0
    for (i, o) in b.2 do out := out.set! i (C.size, o, if b.2.size == 1 then 0 else len[i]!)
    C := C.push c
  return (C, same.map fun i => out[i]!)

end Chess.R7.Nv
