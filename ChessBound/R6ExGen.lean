import Lean
import ChessBound.R6ExSide
import ChessBound.R6IfaceE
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

def Isa : Array Iv := Is.toArray
def chA (n k : Nat) : Nat := Count.chF n k

/-! ## Expressions -/

def natE : Expr := mkConst ``Nat
def lT (e : Expr) : Expr := mkApp (mkConst ``List [0]) e
def lE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) ty a b) (mkApp (mkConst ``List.nil [0]) ty)
/-- A list; empty lists at the end are left out. -/
def lEt (ty : Expr) (l : List Expr) : Expr :=
  lE ty (l.reverse.dropWhile (fun e => e.isAppOfArity ``List.nil 1 || e == mkRawNatLit 0)).reverse

partial def ents (e : Expr) (a : Array Expr := #[]) : Array Expr :=
  match e with
  | .app (.app (.app _ _) x) l => ents l (a.push x)
  | _ => a
def natOf' (e : Expr) : Nat := match e with | .lit (.natVal n) => n | _ => 0

def constN (n : Name) (e : Expr) (ty : Expr) : CommandElabM Unit :=
  liftCoreM do addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := e, hints := .abbrev, safety := .safe })
def thmN (n : Name) (ty pf : Expr) : CommandElabM Unit :=
  liftCoreM do addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := pf })
def bT : Expr := mkConst ``Bool
def rflT : Expr := mkApp2 (mkConst ``Eq.refl [1]) bT (mkConst ``true)
def eqT (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) bT e (mkConst ``true)
def valOf (n : Name) : CommandElabM Expr := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "no constant {n}"
  return d.value

/-! ## The three sets: `S` at most one attacker, `A` two marked men, `Q` a pawn and one marked man -/

structure SetD where
  μ : Nat
  K : Nat
  sc : Nat
  tys : List (List (List Kind) × Nat)

abbrev tyA1 : List (List (List Kind) × Nat) := ([Typ.kRQ, [.bishop]], 122) :: Typ.tyA

def setD (s : String) : SetD :=
  if s = "S" then ⟨0, 1, 1, []⟩ else if s = "A" then ⟨2, 88, 4000, tyA1⟩ else ⟨1, 2, 1, Typ.tyQ⟩

def nmS (s : String) (x : String) : Name := .str (.str `Chess.R5.T.Ex s) x

/-- State after marked men of the kinds `κ`, with a shift by the number of promoted ones. -/
def evM (S : Array Nat) : List Kind → Nat → Nat → Nat → Nat → Nat
  | [], q, r, n, d => S[sti 0 q r n d 0]!
  | k :: κ, q, r, n, d => match k with
    | .knight => if n < 2 then evM S κ q r (n+1) d else evM S κ q r n d <<< 32
    | .bishop => if d < 1 then evM S κ q r n (d+1) else evM S κ q r n d <<< 32
    | .rook => if r < 2 then evM S κ q (r+1) n d else evM S κ q r n d <<< 32
    | .queen => if q < 1 then evM S κ (q+1) r n d else evM S κ q r n d <<< 32
    | _ => 0

/-- The number of `WL` for one class vector. -/
def mkW (D : SetD) (i : Iv) : Nat := Id.run do
  if i.s > 15 then return 0
  let one := Array.replicate 144 1
  let S := iterM (iterM (iterM (iterM one i.o0 .o true) i.o1 .o false) i.g .g true) i.h .h false
  let fr := frees S (15 - i.s)
  let mut x := 0
  for x0 in [0:fr.size] do for x1 in [0:fr[x0]!.size] do
    let B := fr[x0]![x1]!
    let mut y := 0
    for E in [0:9] do
      if i.s + x0 + x1 + D.μ ≤ E + 7 then
        let mut v := 0
        if D.μ = 0 then v := cum32 B[sti 1 0 0 0 0 0]! E
        for (K, r) in D.tys do
          let c := (Count.pi K).foldl (fun a κ => a + cum32 (evM B κ 0 0 0 0) E) 0
          v := max v ((c * D.sc + r - 1) / r)
        y := y + v <<< (40 * E)
    x := x + y <<< (360 * (16 * x0 + x1))
  return x

elab "mkWL " s:str : command => do
  let D := setD s.getString
  let e := lE (lT (lT (lT natE))) ((List.range 5).map fun a => lE (lT (lT natE)) ((List.range (5 - a)).map fun b => lE (lT natE) ((List.range 5).map fun g =>
    lEt natE ((List.range 9).map fun h => mkRawNatLit (mkW D ⟨a, b, g, h⟩)))))
  constN (nmS s.getString "WL") e (mkConst ``L4)
  constN (nmS s.getString "tb") (mkApp3 (mkConst ``tbW) (mkConst (nmS s.getString "WL")) (mkRawNatLit D.K) (mkRawNatLit D.μ))
    (← liftTermElabM <| Meta.inferType (mkApp3 (mkConst ``tbW) (mkConst (nmS s.getString "WL")) (mkRawNatLit D.K) (mkRawNatLit D.μ)))

/-- Values of `WL`. -/
def getWL (s : String) : CommandElabM (Array (Array (Array (Array Nat)))) := do
  return (ents (← valOf (nmS s "WL"))).map fun a => (ents a).map fun b => (ents b).map fun c => (ents c).map natOf'

/-- `tbW` in the program. -/
def tbM (W : Array (Array (Array (Array Nat)))) (D : SetD) (a b g h x0 x1 E : Nat) : Nat :=
  if a + b + g + h + x0 + x1 + D.μ ≤ E + 7 then
    min ((((W[a]!)[b]!)[g]!.getD h 0 >>> (360 * (16 * x0 + x1) + 40 * E)) % 2 ^ 40) (D.K * 4 ^ (a + b + g + h + x0 + x1)) else 0

/-! ## Packed letters -/

/-- Coefficients: `[u][b0][b1]`, one number for each class vector with `u - b0 - b1` officers. -/
def mkCFa : Array (Array (Array (Array Nat))) := Id.run do
  let mut ix : Std.HashMap (Nat × Nat × Nat × Nat) Nat := {}
  for k in [0:675] do
    let i := Isa[k]!
    ix := ix.insert (i.o0, i.o1, i.g, i.h) (k - psL.getD i.s 0)
  let mut r : Array (Array (Array (Array Nat))) := (Array.range 17).map fun u => (Array.range (min 9 (u + 1))).map fun b0 =>
    (Array.range (min 13 (u - b0 + 1))).map fun b1 => Array.replicate (cnL.getD (u - b0 - b1) 0) 0
  for k in [0:675] do
    let i := Isa[k]!
    let j := k - psL.getD i.s 0
    for a in [0:i.o0+1] do for b in [0:i.o1+1] do for g in [0:i.g+1] do for h in [0:i.h+1] do
      let v := (chA i.o0 a * chA i.o1 b * chA i.g g * chA i.h h) <<< (80 * j)
      r := r.modify i.s fun q => q.modify (i.o0 - a + i.g - g) fun z => z.modify (i.o1 - b + i.h - h) fun y => y.modify (ix.getD (a, b, g, h) 0) (· + v)
  return r

/-- `CF` for one `u`. -/
elab "mkCF " u:num : command => do
  let r := (mkCFa)[u.getNat]!
  constN (.str `Chess.R5.T.Ex s!"CF{u.getNat}") (lE (lT (lT natE)) (r.toList.map fun a => lE (lT natE) (a.toList.map fun b => lE natE (b.toList.map mkRawNatLit)))) (lT (lT (lT natE)))

elab "mkCFl" : command =>
  constN `Chess.R5.T.Ex.CF (lE (lT (lT (lT natE))) ((List.range 17).map fun u => mkConst (.str `Chess.R5.T.Ex s!"CF{u}"))) (lT (lT (lT (lT natE))))

/-- Number of `PL` for `x0, x1`: scalar products with `CF`. -/
def mkP (C : Array (Array (Array (Array Nat)))) (W : Array (Array (Array (Array Nat)))) (D : SetD) (x0 x1 : Nat) : Array (Array (Array Nat)) := Id.run do
  let ws := (Array.range 17).map fun v => (Array.range (cnL.getD v 0)).map fun j =>
    let i := Isa[psL.getD v 0 + j]!
    (List.range 9).foldl (fun y E => y + tbM W D i.o0 i.o1 i.g i.h x0 x1 E <<< (6000 * E)) 0
  let mut r : Array (Array (Array Nat)) := #[]
  for u in [0:17] do
    let mut p : Array (Array Nat) := #[]
    for b0 in [0:C[u]!.size] do
      let mut q : Array Nat := #[]
      for b1 in [0:C[u]![b0]!.size] do
        let c := C[u]![b0]![b1]!
        let w := ws[u - b0 - b1]!
        let mut x := 0
        for j in [0:c.size] do if c[j]! ≠ 0 && w[j]! ≠ 0 then x := x + c[j]! * w[j]!
        q := q.push x
      p := p.push q
    r := r.push p
  return r

def pN (s : String) (x0 x1 : Nat) : Name := nmS s s!"p{x0}_{x1}"
def l3T : Expr := lT (lT (lT natE))

/-- Packed letters for all `x0, x1` with `16 x0 + x1` in a residue class, with the check. -/
elab "mkPs " s:str r:num m:num : command => do
  let D := setD s.getString
  let W ← getWL s.getString
  let C := mkCFa
  for x0 in [0:16] do for x1 in [0:16 - x0] do
    if (16 * x0 + x1) % m.getNat = r.getNat then
      let P := mkP C W D x0 x1
      constN (pN s.getString x0 x1) (lEt (lT (lT natE)) (P.toList.map fun a => lEt (lT natE) (a.toList.map fun b => lEt natE (b.toList.map mkRawNatLit)))) l3T
      thmN (pN s.getString x0 x1 ++ `ok) (eqT (mkAppN (mkConst `Chess.R5.T.Ex.chkPV) #[mkConst (nmS s.getString "WL"), mkRawNatLit D.K, mkRawNatLit D.μ, mkConst `Chess.R5.T.Ex.CF,
        mkConst (pN s.getString x0 x1), mkRawNatLit x0, mkRawNatLit x1])) rflT

elab "mkPL " s:str : command => do
  let e := lE (lT l3T) ((List.range 16).map fun x0 => lE l3T ((List.range (16 - x0)).map fun x1 => mkConst (pN s.getString x0 x1)))
  constN (nmS s.getString "PL") e (lT (lT l3T))

def getPL (s : String) : CommandElabM (Array (Array (Array (Array (Array Nat))))) :=
  (Array.range 16).mapM fun x0 => (Array.range (16 - x0)).mapM fun x1 => do
    return (ents (← valOf (pN s x0 x1))).map fun a => (ents a).map fun b => (ents b).map natOf'

/-! ## Keys -/

structure Key where
  t : Nat
  st : List Nat
  A : Nat
  M : Nat
  C : Nat
  deriving BEq, Hashable, Inhabited

/-- Normal form, `none` if there are too many men. -/
def Key.nrm (μ : Nat) (k : Key) : Option Key :=
  let C := min k.C (k.A + k.M)
  if k.t + μ + k.st.sum ≤ 14 + C then some ⟨k.t, k.st, min k.A k.C, k.M, C⟩ else none

/-- One more man of `D`: rook, queen, knight, bishop 0, bishop 1. Before the normal form. -/
def Key.add (μ : Nat) (k : Key) (j : Nat) : Option Key :=
  let p := [1, 0, 2, 3, 4].getD j 0
  if k.st.getD p 0 < [1, 2, 2, 1, 1].getD p 0 then Key.nrm μ ⟨k.t - 1, k.st.set p (k.st.getD p 0 + 1), k.A, k.M, k.C⟩
  else if k.M = 0 then none else Key.nrm μ ⟨k.t - 1, k.st, k.A, k.M - 1, k.C - 1⟩

def Key.name (s : String) (k : Key) : Name :=
  nmS s ("k" ++ String.intercalate "_" ((k.t :: k.st ++ [k.A, k.M, k.C]).map toString))

/-- Conditions with exact constants for `n` men: `a, b, cap` and the constants of the machines `E`, `I`. -/
def tups (n : Nat) : List (Nat × Nat × Nat × Nat × Nat) := Id.run do
  let mut r := []
  for a in [0:9] do for b in [0:9] do for f in [0:min a b + 1] do
    if n + a + b ≤ 30 && 2 * a + 2 * b + n ≤ 38 + f then
      let C := min (38 + f - 2 * a - 2 * b - n) (16 - a - b)
      if n ≤ 14 + C && C + 12 ≤ n then
        if !r.any (fun y => y.1 == a && y.2.1 == b && y.2.2.1 == C) then r := r ++ [(a, b, C, R6.c6N 0 n a b f, R6.c6N 3 n a b f)]
  return r

def rootK (μ n : Nat) (x : Nat × Nat × Nat × Nat × Nat) : Option Key :=
  Key.nrm μ ⟨n - μ, [0, 0, 0, 0, 0], 8 - x.1, min (8 - x.2.1) x.2.2.1, x.2.2.1⟩

/-- All keys that are needed, by `t`. -/
def allKeys (μ : Nat) : Array (Array Key) := Id.run do
  let mut L : Array (Array Key) := Array.replicate 27 #[]
  let mut seen : Std.HashSet Key := {}
  for n in [19:27] do for x in tups n do
    if let some k := rootK μ n x then
      if !seen.contains k then seen := seen.insert k; L := L.modify k.t (·.push k)
  for i in [0:26] do
    let t := 26 - i
    for k in L[t]! do for j in [0:5] do
      if let some k' := k.add μ j then
        if !seen.contains k' then seen := seen.insert k'; L := L.modify k'.t (·.push k')
  return L

/-! ## The table without classes at `M`'s king -/

def mkT0 (P : Array (Array (Array (Array (Array Nat))))) (t d0 d1 E : Nat) : Nat := Id.run do
  let mut r := 0
  for F0 in [0:t+1] do
    let mut a := 0
    for b0 in [d0 - F0:min (d0 + 1) 9] do for b1 in [0:min (d1 + 1) 13] do for u in [0:min 17 (t + 1 - (F0 + (d1 - b1)))] do
      let x0 := F0 - (d0 - b0)
      let x1 := t - u - F0 - (d1 - b1)
      if x0 + x1 < 16 then
        match P[x0]![x1]![u]? with
        | none => pure ()
        | some q => match q[b0]? with
          | none => pure ()
          | some q => let v := (q.getD b1 0 >>> (6000 * E)) % 2 ^ 6000
                      if v ≠ 0 then a := a + (chA F0 (d0 - b0) * chA (t - u - F0) (d1 - b1) * v) <<< (80 * psL.getD u 0)
    r := r + a <<< (54000 * F0)
  return r

def mkBV : Array (Array (Array Nat)) := frees (Array.replicate 144 1) 15

/-- Terms of the number of a key: factor, `d0, d1, E`. -/
def uTerms (B : Array (Array (Array Nat))) (k : Key) : Array (Nat × Nat × Nat × Nat) := Id.run do
  let si := match k.st with | [q, r, n, d, l] => sti 0 q r n d l | _ => 0
  let mut o := #[]
  for D in [0:16] do for d0 in [0:D+1] do for e in [0:k.M+1] do
    let b := dg32 B[d0]![D - d0]![si]! e
    if b ≠ 0 then o := o.push (b, d0, D - d0, min k.A (k.C - e))
  return o

def zN (s : String) (t d0 d1 E : Nat) : Name := nmS s s!"z{t}_{d0}_{d1}_{E}"

end Chess.R5.T.Ex
