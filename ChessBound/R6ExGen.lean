import Lean
import ChessBound.R6ExDef
import ChessBound.R6ConstE
/-!
# Exact constants: programs that write the tables (not trusted, everything is checked by the kernel)
-/

namespace Chess.R5.T.Ex
open Lean Elab Command

/-! ## Letters of one side; 9 digits of 32 bits for the number of promoted men -/

def sti (c q r n d l : Nat) : Nat := ((((c * 2 + q) * 3 + r) * 3 + n) * 2 + d) * 2 + l

def stepM (S : Array Nat) (f : Fl) (c0 : Bool) : Array Nat := Id.run do
  let mut W := Array.replicate 144 0
  let hit := fun k => hits f k
  for c in [0:2] do for q in [0:2] do for r in [0:3] do for n in [0:3] do for d in [0:2] do for l in [0:2] do
    let mut x := 0
    let a := if hit .knight then 1 else 0
    if a ≤ c then x := x + (if n < 2 then S[sti (c-a) q r (n+1) d l]! else S[sti (c-a) q r n d l]! <<< 32)
    let a := if hit .bishop then 1 else 0
    if a ≤ c then
      x := x + (if c0 then (if d < 1 then S[sti (c-a) q r n 1 l]! else S[sti (c-a) q r n d l]! <<< 32)
        else (if l < 1 then S[sti (c-a) q r n d 1]! else S[sti (c-a) q r n d l]! <<< 32))
    let a := if hit .rook then 1 else 0
    if a ≤ c then x := x + (if r < 2 then S[sti (c-a) q (r+1) n d l]! else S[sti (c-a) q r n d l]! <<< 32)
    let a := if hit .queen then 1 else 0
    if a ≤ c then x := x + (if q < 1 then S[sti (c-a) 1 r n d l]! else S[sti (c-a) q r n d l]! <<< 32)
    W := W.set! (sti c q r n d l) x
  return W

def iterM (S : Array Nat) (k : Nat) (f : Fl) (c0 : Bool) : Array Nat := Id.run do
  let mut S := S
  for _ in [0:k] do S := stepM S f c0
  return S

/-- Free men of both colors on top of `S`: arrays for `x0, x1` with `x0 + x1 ≤ m`. -/
def frees (S : Array Nat) (m : Nat) : Array (Array (Array Nat)) := Id.run do
  let mut o := #[]
  let mut A := S
  for x0 in [0:m+1] do
    let mut B := A
    let mut p := #[]
    for x1 in [0:m-x0+1] do
      p := p.push B
      if x1 < m - x0 then B := stepM B .n false
    o := o.push p
    if x0 < m then A := stepM A .n true
  return o

def dg32 (x e : Nat) : Nat := (x >>> (32 * e)) % 2 ^ 32
def cum32 (x E : Nat) : Nat := (List.range (E + 1)).foldl (fun s e => s + dg32 x e) 0

/-- Join numbers with `w` bits. -/
def joinB (a : Array Nat) (w : Nat) : Nat := Id.run do
  let mut l := a
  let mut s := w
  while l.size > 1 do
    let mut r := #[]
    for i in [0:(l.size + 1) / 2] do
      r := r.push (l[2*i]! + (if 2*i+1 < l.size then l[2*i+1]! <<< s else 0))
    l := r; s := s * 2
  return l.getD 0 0

structure Tabs where
  /-- `wm[i][x0][x1][E]`: letters of `M`, at most one attacker, at most `E` promoted. -/
  wm : Array (Array (Array (Array Nat)))
  /-- `bl[x0][x1][state]`, digits `e`. -/
  bl : Array (Array (Array Nat))
  sub : Array (Array (Nat × Nat × Nat × Nat))

def Isa : Array Iv := Is.toArray
def chA (n k : Nat) : Nat := Count.chF n k

def mkTabs : Tabs := Id.run do
  let one := Array.replicate 144 1
  let mut wm := #[]
  let mut sub := #[]
  let idx := fun (i : Iv) => (Isa.findIdx? (· == i)).getD 0
  for i in Isa do
    let S := iterM (iterM (iterM (iterM one i.o0 .o true) i.o1 .o false) i.g .g true) i.h .h false
    wm := wm.push ((frees S (15 - i.s)).map fun p => p.map fun B => (Array.range 9).map fun E => cum32 B[sti 1 0 0 0 0 0]! E)
    let mut r := #[]
    for a in [0:i.o0+1] do for b in [0:i.o1+1] do for g in [0:i.g+1] do for h in [0:i.h+1] do
      r := r.push (chA i.o0 a * chA i.o1 b * chA i.g g * chA i.h h, idx ⟨a, b, g, h⟩, i.o0 - a + i.g - g, i.o1 - b + i.h - h)
    sub := sub.push r
  return ⟨wm, frees one 15, sub⟩

/-- Digit `(i, F0)` of the table for `t` officers, `d0, d1` of them of `D`, at most `E` promoted men of `M`. -/
def t0dig (T : Tabs) (iq t F0 d0 d1 E : Nat) : Nat := Id.run do
  let s := (Isa[iq]!).s
  if t < s + F0 then return 0
  let F1 := t - s - F0
  let mut x := 0
  for (w, i1, b0, b1) in T.sub[iq]! do
    if b0 ≤ d0 && b1 ≤ d1 && d0 - b0 ≤ F0 && d1 - b1 ≤ F1 then
      match (T.wm[i1]!)[F0 - (d0 - b0)]? with
      | some p => match p[F1 - (d1 - b1)]? with
        | some z => x := x + w * chA F0 (d0 - b0) * chA F1 (d1 - b1) * z[E]!
        | none => pure ()
      | none => pure ()
  return x

def mkT0 (T : Tabs) (t d0 d1 E : Nat) : Nat :=
  joinB ((Array.range (t + 1)).map fun F0 => joinB ((Array.range 150).map fun iq => t0dig T iq t F0 d0 d1 E) 80) 12000

/-! ## Keys -/

structure Key where
  t : Nat
  st : List Nat
  A : Nat
  M : Nat
  C : Nat
  deriving BEq, Hashable, Inhabited

/-- Normal form, `none` if there are too many men. -/
def Key.nrm (k : Key) : Option Key :=
  let A := min k.A k.C
  let M := min k.M k.C
  let C := min k.C (A + M)
  if k.t + k.st.sum ≤ 14 + C then some ⟨k.t, k.st, A, M, C⟩ else none

/-- One more man of `D`: rook, queen, knight, bishop 0, bishop 1. -/
def Key.add (k : Key) (j : Nat) : Option Key :=
  let p := [1, 0, 2, 3, 4].getD j 0
  if k.t = 0 then none
  else if k.st.getD p 0 < [1, 2, 2, 1, 1].getD p 0 then Key.nrm ⟨k.t - 1, k.st.set p (k.st.getD p 0 + 1), k.A, k.M, k.C⟩
  else if k.M = 0 || k.C = 0 then none else Key.nrm ⟨k.t - 1, k.st, k.A, k.M - 1, k.C - 1⟩

def Key.name (k : Key) : Name :=
  .str `Chess.R5.T.Ex ("k" ++ String.intercalate "_" ((k.t :: k.st ++ [k.A, k.M, k.C]).map toString))

def constN (n : Name) (e : Expr) (ty : Expr) : CommandElabM Unit :=
  liftCoreM do addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := e, hints := .abbrev, safety := .safe })

def ktT : Expr := mkConst ``Kt
def ktE (k : Option Key) : Expr := match k with | none => mkConst ``Kt.dead | some k => mkConst k.name



abbrev T0c := IO.Ref (Std.HashMap (Nat × Nat × Nat × Nat) Nat)

def getT0 (ref : T0c) (T : Tabs) (t d0 d1 E : Nat) : IO Nat := do
  match (← ref.get)[(t, d0, d1, E)]? with
  | some x => return x
  | none =>
    let x := mkT0 T t d0 d1 E
    ref.modify (·.insert (t, d0, d1, E) x)
    return x

/-- Number of the table for a key. -/
def mkU (ref : T0c) (T : Tabs) (k : Key) : IO Nat := do
  let s := k.st.sum
  let si := match k.st with | [q, r, n, d, l] => sti 0 q r n d l | _ => 0
  let mut x := 0
  for D in [k.t - 15 : min 15 k.t + 1] do
    for e in [D + s - 7 : min k.M k.C + 1] do
      let E := min k.A (k.C - e)
      if k.t - D ≤ E + 7 then
        for d0 in [0 : D + 1] do
          let b := dg32 ((T.bl[d0]!)[D - d0]!)[si]! e
          if b ≠ 0 then x := x + b * (← getT0 ref T k.t d0 (D - d0) E)
  return x

partial def mkKey (ref : T0c) (T : Tabs) (k : Option Key) : CommandElabM Unit := do
  let some k := k | return
  if (← getEnv).contains k.name then return
  let ch := (List.range 5).map k.add
  for c in ch do mkKey ref T c
  let u ← mkU ref T k
  constN k.name (mkAppN (mkConst ``Kt.node) (#[mkRawNatLit u] ++ (ch.map ktE).toArray)) ktT

/-- Conditions with exact constants for `n` officers: `A, M, C` and the constant. -/
def tups (n : Nat) : List (Nat × Nat × Nat × Nat) := Id.run do
  let mut r := []
  for a in [0:9] do for b in [0:9] do for f in [0:min a b + 1] do
    if n + a + b ≤ 30 && 2 * a + 2 * b + n ≤ 38 + f then
      let C := min (38 + f - 2 * a - 2 * b - n) (16 - a - b)
      if n ≤ 14 + C && C ≤ n - 12 then
        let c := (((R6.cXE.getD n []).getD a []).getD b []).getD f 0
        if !r.any (fun y => y.1 == 8 - a && y.2.1 == 8 - b && y.2.2.1 == C) then r := r ++ [(8 - a, 8 - b, C, c)]
  return r

def rootK (n : Nat) (x : Nat × Nat × Nat × Nat) : Option Key := Key.nrm ⟨n, [0, 0, 0, 0, 0], x.1, x.2.1, x.2.2.1⟩

elab "mkKeys " n:num : command => do
  let T := mkTabs
  let ref ← IO.mkRef {}
  for x in tups n.getNat do mkKey ref T (rootK n.getNat x)

/-- Masks `mk0 .. mk26`, lists of the classes `J..`. -/
elab "mkMc" : command => do
  let ms := (Array.range 27).map fun m => joinB ((Array.range (m + 1)).map fun F0 => joinB (Isa.map fun i => if i.s + F0 ≤ m then 2 ^ 80 - 1 else 0) 80) 12000
  for m in (List.range 27).reverse do
    constN (.str `Chess.R5.T.Ex s!"mk{m}") (mkApp2 (mkConst ``Mc.cons) (mkRawNatLit ms[m]!) (if m = 26 then mkConst ``Mc.nil else mkConst (.str `Chess.R5.T.Ex s!"mk{m+1}"))) (mkConst ``Mc)

end Chess.R5.T.Ex
