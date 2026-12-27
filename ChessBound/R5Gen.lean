import Lean
import ChessBound.R5Eval
import ChessBound.R5Quick
import ChessBound.R5Scale
/-!
# Programs that write the tables and the evaluation theorems

Nothing here is trusted: every declaration is checked by the kernel.
-/

namespace Chess.R5.Gen
open Lean Elab Command Meta Chess Chess.R5

deriving instance Inhabited for PS
deriving instance Inhabited for Row

/-! ## The pawn machine -/

def key (π : PS) : Nat := π.a + 9 * (π.b + 9 * (π.f + 9 * π.q))

structure Mach where
  /-- states before file `d` with their numbers -/
  st : Array (Array (PS × Nat))
  /-- number of different numbers -/
  cnt : Array Nat
  /-- for each number a state -/
  rep : Array (Array PS)
  num : Array (Std.HashMap Nat Nat)
  /-- packed values at the end -/
  top : Array Nat
  rr : Array (Array Nat)

def groups : List Gp := (GN.map fun l => l.map (·.2)).flatten

def packTop (π : PS) : Nat := Id.run do
  let mut s := 0
  for n in List.range 31 do
    let v := Hv hX π (8 * n)
    if v != 0 then
      for j in List.range 8 do s := s + v <<< (176 * (8 * n + j))
  return s

def build : Mach := Id.run do
  let mut raw : Array (Array PS) := #[#[⟨0, 0, 0, 0⟩]]
  let mut succ : Array (Array (Array Nat)) := #[]   -- successor number + 1, 0 = dead
  for d in List.range 8 do
    let mut ids : Std.HashMap Nat Nat := {}
    let mut nx : Array PS := #[]
    let mut tr : Array (Array Nat) := #[]
    for π in raw[d]! do
      let mut row : Array Nat := #[]
      for g in groups do
        let ρ := actG d π g
        if ρ.a > 8 || ρ.b > 8 then row := row.push 0
        else match ids[key ρ]? with
          | some i => row := row.push (i + 1)
          | none => ids := ids.insert (key ρ) nx.size; row := row.push (nx.size + 1); nx := nx.push ρ
      tr := tr.push row
    raw := raw.push nx; succ := succ.push tr
  let mut num : Array (Array Nat) := Array.replicate 9 #[]
  let mut reps : Array (Array PS) := Array.replicate 9 #[]
  let mut top : Array Nat := #[]
  let mut ht : Std.HashMap Nat Nat := {}
  let mut nn : Array Nat := #[]
  for π in raw[8]! do
    let v := packTop π
    match ht[v]? with
    | some i => nn := nn.push i
    | none => ht := ht.insert v top.size; nn := nn.push top.size; top := top.push v; reps := reps.modify 8 (·.push π)
  num := num.set! 8 nn
  let mut rr : Array (Array Nat) := Array.replicate 9 #[]
  rr := rr.set! 8 (top.map fun v => if v == 0 then 0 else Nat.log2 v / 1408 + 1)
  for k in List.range 8 do
    let d := 7 - k
    let nx := num[d + 1]!
    let mut h : Std.HashMap (Array Nat) Nat := {}
    let mut nu : Array Nat := #[]
    let mut r : Array Nat := #[]
    for i in List.range raw[d]!.size do
      let row := succ[d]![i]!.map fun t => if t == 0 then 0 else nx[t - 1]! + 1
      match h[row]? with
      | some j => nu := nu.push j
      | none =>
        h := h.insert row r.size; nu := nu.push r.size
        r := r.push (row.foldl (fun m t => if t == 0 then m else max m rr[d + 1]![t - 1]!) 0)
        reps := reps.modify d (·.push raw[d]![i]!)
    num := num.set! d nu; rr := rr.set! d r
  let st := (Array.range 9).map fun d => raw[d]!.zip num[d]!
  return { st, cnt := reps.map (·.size), rep := reps, top, rr,
           num := st.map fun l => l.foldl (fun h x => h.insert (key x.1) x.2) {} }

initialize machRef : IO.Ref (Option Mach) ← IO.mkRef none
def mach : IO Mach := do
  match ← machRef.get with
  | some m => return m
  | none => let m := build; machRef.set (some m); return m

/-- Depth of the tree for `n` entries. -/
def depth (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def tab (m : Mach) (d : Nat) : Array Nat := Id.run do
  let mut t : Array Nat := Array.replicate 64 0
  for (π, i) in m.st[d]! do
    t := t.modify π.q (· + (i + 1) <<< (13 * (π.a + 9 * (π.b + 9 * π.f))))
  return t

def rowOf (m : Mach) (d t : Nat) : Row :=
  let π := m.rep[d]![t]!
  let f := fun (l : List (Nat × Gp)) => l.filterMap fun y =>
    let ρ := actG d π y.2
    if ρ.a > 8 || ρ.b > 8 then none else some (y.1, m.num[d + 1]![key ρ]!)
  ⟨m.rr[d]![t]!, GN.map f, GX.map fun l => l.map f⟩

/-! ## Expressions -/

def lit (n : Nat) : Expr := .lit (.natVal n)
def c0 (n : Name) : Expr := mkConst n
def natT : Expr := c0 ``Nat
def nt (n : Nat) : Expr := mkRawNatLit n
def boolE (b : Bool) : Expr := c0 (if b then ``true else ``false)
def pT (α : Expr) (n : Nat) : Expr := mkApp2 (c0 ``P) α (lit n)

/-- The tree of the entries `f 0, f 1, ...`. The components have type `P α k`. -/
def treeE (α : Expr) (f : Nat → Expr) (dflt : Expr) (size : Nat) : Nat → Nat → Nat → Expr
  | 0, o, _ => if o < size then f o else dflt
  | k + 1, o, s => if o < size then
      mkApp4 (mkConst ``Prod.mk [0, 0]) (pT α k) (pT α k) (treeE α f dflt size k o (2 * s)) (treeE α f dflt size k (o + s) (2 * s))
    else mkApp4 (mkConst ``Prod.mk [0, 0]) (pT α k) (pT α k) (treeE α f dflt size k o (2 * s)) (treeE α f dflt size k o (2 * s))

def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) ty a b) (mkApp (mkConst ``List.nil [0]) ty)
def pairT : Expr := mkApp2 (mkConst ``Prod [0, 0]) natT natT
def pairE (x : Nat × Nat) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) natT natT (lit x.1) (lit x.2)
def lT (e : Expr) : Expr := mkApp (mkConst ``List [0]) e
def rowE (r : Row) : Expr :=
  mkApp3 (c0 ``Row.mk) (lit r.r) (listE (lT pairT) (r.N.map fun l => listE pairT (l.map pairE)))
    (listE (lT (lT pairT)) (r.X.map fun a => listE (lT pairT) (a.map fun l => listE pairT (l.map pairE))))

def addE (n : Name) (ty e : Expr) (abbr := true) : CommandElabM Unit := liftCoreM do
  let h : ReducibilityHints := if abbr then .abbrev else .regular 1
  let v := ShareCommon.shareCommon' e
  Lean.addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := h, safety := .safe })
def addT (n : Name) (ty e : Expr) : CommandElabM Unit := liftCoreM do
  Lean.addDecl (.thmDecl { name := n, levelParams := [], type := ShareCommon.shareCommon' ty, value := ShareCommon.shareCommon' e })
def isTrue (b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (c0 ``Bool) b (c0 ``true)
def rflB : Expr := mkApp2 (mkConst ``Eq.refl [1]) (c0 ``Bool) (c0 ``true)

def nm (s : String) : Name := `Chess.R5 ++ Name.mkSimple s
def nmE (s : String) : Expr := c0 (nm s)

def add (a b : Expr) := mkApp2 (c0 ``Nat.add) a b
def mul (a b : Expr) := mkApp2 (c0 ``Nat.mul) a b
def shr (a b : Expr) := mkApp2 (c0 ``Nat.shiftRight) a b
def shl (a b : Expr) := mkApp2 (c0 ``Nat.shiftLeft) a b
def land (a b : Expr) := mkApp2 (c0 ``Nat.land) a b

def dig8 (n : Nat) (q : Nat → Bool) (v : Nat) : Nat :=
  (List.range n).foldl (fun s i => if q i then s + v <<< (176 * i) else s) 0
def mask (t : Nat) : Nat :=
  dig8 320 (fun i => if t < 3 then cl t i else i % 8 == 0) (2 ^ 176 - 1)
def repN (n : Nat) : Nat := dig8 n (fun _ => true) 1

/-- `pOp` with evaluated constants, for expressions. -/
def opE (M : Nat → Expr) (c : Cell) (a b x : Expr) : Expr :=
  let R := 1408
  let h := fun (i : Nat) => 176 * 2 ^ i
  let me := fun (e : Nat) (y : Expr) => if e == 1 then y else mul (lit e) y
  let rO := fun t e o w => R5.Gen.add (me e a) (shr (mul (land a (M t)) (lit (o + w * 2 ^ (h t)))) (lit R))
  let rP := fun t e y => mul (land y (M t)) (lit (e * (1 + 2 ^ (h t))))
  let lO := fun t e o w => R5.Gen.add (me e a)
    (shr (R5.Gen.add (mul (land a (M t)) (lit o)) (mul (land (shr a (lit (h t))) (M t)) (lit w))) (lit R))
  let lP := fun t y => R5.Gen.add (land y (M t)) (land (shr y (lit (h t))) (M t))
  match c with
  | .fr e o pw =>
    let y := if e == 1 && o == 8 then R5.Gen.add a (shr a (lit 1405)) else shr (mul a (lit (e * 2 ^ R + o))) (lit R)
    if pw then R5.Gen.add y (me e b) else y
  | .rr t e o w pw => if pw then R5.Gen.add (rO t e o w) (rP t e b) else rO t e o w
  | .rs t e o w => R5.Gen.add (rO t e o w) (rP t e x)
  | .ll t e o w pw => if pw then R5.Gen.add (lO t e o w) (me e (lP t b)) else lO t e o w
  | .ls t e o w => R5.Gen.add (lO t e o w) (me e (lP t x))
  | .dk => a
  | .dr t => rP t 1 a
  | .dl t => lP t a
  | .mk => shl (land (shr a (lit 176)) (M 3)) (lit 176)

def inE (M : Nat → Expr) (a : Expr) : Expr :=
  mul (land (shr a (lit 1232)) (M 3)) (lit (1 + 2 ^ 176))
def outE (M : Nat → Expr) (a : Expr) : Expr :=
  shl (R5.Gen.add (land a (M 3)) (land (shr a (lit 176)) (M 3))) (lit 1232)

/-- Values for all numbers of pawns below; `X j` for the special cell. -/
def runC {α : Type} [Inhabited α] (op : Cell → α → α → α → α) (X : Nat → Array α) : List Cell → Array α → Array α
  | [], S => S
  | c :: cs, S =>
    let v := runC op X cs S
    let n := if usesB c || usesX c then v.size - 1 else v.size
    (Array.range n).map fun j =>
      let x := if usesX c then (runC op (fun _ => #[]) cs (X j))[0]! else v[0]!
      op c v[j]! (if j + 1 < v.size then v[j + 1]! else v[0]!) x

/-- Number of arguments of the function of a file. -/
def arity (sp : Bool) (J u : Nat) : Nat := 7 + if sp then (J + 1) * (u + 1) else 0

def fileE (M : Nat → Expr) (kg sp : Bool) (cs : List Cell) (J u : Nat) : Expr :=
  let a := arity sp J u
  let bv := fun (j : Nat) => Expr.bvar (a - 1 - j)
  let S := (Array.range 7).map fun j => if kg then inE M (bv j) else bv j
  let r := (runC (opE M) (fun j => (Array.range (u + 1)).map fun t => bv (7 + j * (u + 1) + t)) cs S)[0]!
  let r := if kg then outE M r else r
  (List.range a).foldl (fun e _ => .lam `s natT e .default) r

/-- The same with numbers. -/
def fileN (M : Nat → Nat) (kg : Bool) (cs : List Cell) (u : Nat) (l : Array Nat) : Nat :=
  let S := (l.extract 0 7).map fun a => if kg then pIn M a else a
  let r := (runC (pOp M) (fun j => l.extract (7 + j * (u + 1)) (7 + j * (u + 1) + (u + 1))) cs S)[0]!
  if kg then pOut M r else r

/-- Special cell: number of pawns below and above. -/
def spJ (mf mr f : Nat) : Option (Nat × Nat) :=
  if (f == mf + 1 || f + 1 == mf) && mr + 1 ≤ 6 then some (mr, 5 - mr) else none

def pth : Nat → Nat → Expr → Expr
  | 0, _, e => e
  | d + 1, i, e => pth d (i / 2) (.proj ``Prod (i % 2) e)

/-- `St F s V` written out. -/
def stE (m : Mach) (d : Nat) (rows : Array Row) (sp : Bool) (J u : Nat) : Expr :=
  let a := arity sp J u
  let n' := depth m.cnt[d + 1]!
  let n := depth m.cnt[d]!
  let V := Expr.bvar 0; let s := Expr.bvar 1; let F := Expr.bvar 2
  let g := (Array.range m.cnt[d + 1]!).map fun t => pth n' t V
  let tm := fun (y : Nat × Nat) => if y.1 == 1 then g[y.2]! else mul (lit y.1) g[y.2]!
  let sm := fun (l : List (Nat × Nat)) => match l with | [] => lit 0 | y :: l => l.foldl (fun s y => R5.Gen.add s (tm y)) (tm y)
  let p2 := mkApp2 (c0 ``Nat.sub) (mkApp2 (c0 ``Nat.pow) (lit 2) s) (lit 1)
  let hi := mul (lit (repN 320)) (mkApp2 (c0 ``Nat.sub) (mkApp2 (c0 ``Nat.pow) (lit 2) (mkApp2 (c0 ``Nat.sub) (lit 176) s)) (lit 1))
  let rp := (Array.range 40).map fun r => mul (lit (repN (8 * r))) p2
  let leaf := fun (i : Nat) =>
    let r := rows[i]!
    let l := r.N ++ if sp then (posX J u).map fun x => (r.X.getD x.1 []).getD x.2 [] else []
    land (shr (R5.Gen.add (mkAppN F (l.map sm).toArray) rp[r.r]!) s) hi
  let body := treeE natT leaf (leaf 0) m.cnt[d]! n 0 1
  let fT := (List.range a).foldl (fun e _ => Expr.forallE `s natT e .default) natT
  .lam `F fT (.lam `s natT (.lam `V (pT natT n') body .default) .default) .default

/-! ## Tables of one file -/

def natLam (n : Name) (b : Expr) : Expr := .lam n natT b .default

/-- Proof of `∀ t < n, p t = true` in portions of length `len`; the parts are theorems. -/
def belowE (name : String) (p : Expr) (n len : Nat) : CommandElabM Expr := do
  let mut pf := mkApp (c0 ``below_zero) p
  let mut a := 0
  while a < n do
    let l := min len (n - a)
    let t := s!"{name}_{a}"
    addT (nm t) (isTrue (mkApp3 (c0 ``allR) p (lit a) (lit l))) rflB
    pf := mkApp5 (c0 ``below_add) p (lit a) (lit l) pf (nmE t)
    a := a + l
  return pf

def logT (s : String) (t0 : Nat) : CommandElabM Unit := do
  if (← IO.getEnv "R5LOG").isSome then
    let h ← IO.FS.Handle.mk ((← IO.getEnv "R5LOG").getD "") .append
    h.putStrLn s!"{s}: {(← IO.monoMsNow) - t0} ms"

/-- Numbering of the states before file `d` (`d = 8`: at the end) and the rows they use. -/
def addNum (d : Nat) : CommandElabM Unit := do
  let m ← mach
  addE (nm s!"Tb{d}") (c0 ``Tab) (let t := tab m d; treeE natT (fun i => lit t[i]!) (lit 0) 64 6 0 1)
  let n := depth m.cnt[d]!
  addE (nm s!"Rr{d}") (pT natT n) (treeE natT (fun i => lit m.rr[d]![i]!) (lit 0) m.cnt[d]! n 0 1)

def curT (a : Nat) : Expr := mkApp (c0 ``Cur) (lit a)

/-- The table of file `d`. `Tb d`, `Rr d`, `Tb (d + 1)`, `Rr (d + 1)` must exist. -/
partial def addTab (d : Nat) : CommandElabM Unit := do
  let m ← mach
  let t0 ← IO.monoMsNow
  let cnt := m.cnt[d]!
  let n := depth cnt; let n' := depth m.cnt[d + 1]!
  let rows := (Array.range cnt).map (rowOf m d)
  let T := nmE s!"Tb{d}"; let T' := nmE s!"Tb{d+1}"; let rr := nmE s!"Rr{d}"; let rr' := nmE s!"Rr{d+1}"
  let R := nmE s!"Rows{d}"
  addE (nm s!"Rows{d}") (pT (c0 ``Row) n) (treeE (c0 ``Row) (fun i => rowE rows[i]!) (rowE rows[0]!) cnt n 0 1)
  let len := 64
  let p1 := natLam `q (mkApp2 (c0 ``alQ) (lit 9)
    (natLam `f (mkAppN (c0 ``chkQQ) #[lit n, lit d, lit cnt, T, T', R, .bvar 1, .bvar 0])))
  let h1 ← belowE s!"tabF{d}" p1 len 1
  logT s!"table {d}, targets" t0
  let p2 := natLam `t (mkApp4 (c0 ``szRQ) (lit n') rr' (mkApp3 (c0 ``getQ) (lit n) rr (.bvar 0))
    (mkApp4 (c0 ``gtQ) (c0 ``Row) (lit n) R (.bvar 0)))
  let h2 ← belowE s!"tabS{d}" p2 cnt 512
  logT s!"table {d}, sizes" t0
  let ty := mkAppN (c0 ``TabOK) #[lit n, lit n', lit d, lit cnt, T, T', R, rr, rr']
  addT (nm s!"tabOK{d}") ty (mkAppN (c0 ``TabOK.ofQ) #[lit n, lit n', lit d, lit cnt, T, T', R, rr, rr', h1, h2])
  for J in List.range 7 do
    -- J = 6: files without special cell
    let sp := J < 6
    let (J, u) := if sp then (J, 5 - J) else (0, 0)
    let a := arity sp J u
    let nam := if sp then s!"St{d}_{J}" else s!"St{d}"
    let sT := mkForall `F .default (curT a) (mkForall `s .default natT (mkForall `V .default (pT natT n') (pT natT n)))
    addE (nm nam) sT (stE m d rows sp J u)
    logT s!"{nam} defined" t0
    let St := nmE nam
    let F := Expr.bvar 2; let s := Expr.bvar 1; let V := Expr.bvar 0
    let f := mkAppN (c0 ``leafQ) #[lit a, F, s, boolE sp, lit J, lit u, lit n', V]
    let f' := mkAppN (c0 ``leafF) #[lit a, F, s, boolE sp, lit J, lit u, lit n', V]
    let all := fun (e : Expr) => mkForall `F .default (curT a) (mkForall `s .default natT (mkForall `V .default (pT natT n') e))
    let lam := fun (e : Expr) => Expr.lam `F (curT a) (.lam `s natT (.lam `V (pT natT n') e .default) .default) .default
    -- the subtree with `k` levels left
    let rec go (k o st : Nat) (x p : Expr) : CommandElabM Expr := do
      if cnt / st ≤ 600 || k == 0 then
        let t := s!"{nam}_eq_{st}_{o}"
        let rhs := mkAppN (c0 ``P.map) #[c0 ``Row, natT, f, lit k, p]
        addT (nm t) (all (mkApp3 (mkConst ``Eq [1]) (pT natT k) x rhs))
          (lam (mkApp2 (mkConst ``Eq.refl [1]) (pT natT k) rhs))
        return mkApp3 (nmE t) F s V
      else
        let h1 ← go (k - 1) o (2 * st) (.proj ``Prod 0 x) (.proj ``Prod 0 p)
        let h2 ← go (k - 1) (o + st) (2 * st) (.proj ``Prod 1 x) (.proj ``Prod 1 p)
        return mkAppN (c0 ``P.map_join) #[c0 ``Row, natT, f, lit (k - 1), x, p, h1, h2]
    let pf ← go n 0 1 (mkApp3 St F s V) R
    addT (nm (nam ++ "_eq")) (all (mkApp3 (mkConst ``Eq [1]) (pT natT n) (mkApp3 St F s V)
      (mkAppN (c0 ``P.map) #[c0 ``Row, natT, f', lit n, R])))
      (lam (mkAppN (c0 ``P.map_Q) #[lit a, F, s, boolE sp, lit J, lit u, lit n', lit n, V, R, mkApp3 St F s V, pf]))
    logT s!"{nam} equality" t0
    let sty := mkAppN (c0 ``StepT) #[lit n, lit n', lit d, lit a, boolE sp, lit J, lit u, T, T', rr, rr', St]
    addT (nm (nam ++ "_ok")) sty (mkAppN (c0 ``StepT.of) #[lit n, lit n', lit d, lit a, boolE sp, lit J, lit u, lit cnt,
      T, T', rr, rr', St, R, nmE s!"tabOK{d}", nmE (nam ++ "_eq")])

/-- The vector at the end. -/
def addTop : CommandElabM Unit := do
  let m ← mach
  let t0 ← IO.monoMsNow
  let cnt := m.cnt[8]!; let n := depth cnt
  let T := nmE "Tb8"; let rr := nmE "Rr8"; let V := nmE "V8"
  addE (nm "V8") (pT natT n) (treeE natT (fun i => lit m.top[i]!) (lit m.top[0]!) cnt n 0 1)
  let len := 64
  let p := natLam `q (mkApp3 (mkConst ``List.all [0]) natT (mkApp (c0 ``List.range) (lit 9))
    (natLam `f (mkAppN (c0 ``chkTop) #[lit n, c0 ``hX, T, rr, V, .bvar 1, .bvar 0])))
  let h ← belowE "topC" p len 1
  logT "top" t0
  addT (nm "V8_ok") (mkAppN (c0 ``VecOK) #[lit n, T, rr, V, mkApp (c0 ``Hv) (c0 ``hX), lit 1])
    (mkAppN (c0 ``VecOK.top') #[lit n, c0 ``hX, T, rr, V, h])

elab "r5_num " d:num : command => addNum d.getNat
elab "r5_tab " d:num : command => addTab d.getNat
elab "r5_top" : command => addTop

end Chess.R5.Gen
