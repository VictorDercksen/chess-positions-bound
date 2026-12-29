import ChessBound.R5SqGen
import ChessBound.R6Fin
/-!
# Programs that write the compressed machine, its certificate and its tables

The machine is read from `research/r6/mach.txt` (made by the programs in `research/r6`). Nothing here is trusted: every
declaration is checked by the kernel.
-/

namespace Chess.R6.Gen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R5.Gen

abbrev Lt2 := List (Nat × Nat)

/-- The machine with its certificate. -/
structure MD where
  (sb sa mb ua f1 : Nat)
  sig : Array Nat
  /-- values at the end, 31 numbers each -/
  top : Array (Array Nat)
  /-- functions before file `d`, ten lists each -/
  fn : Array (Array (Array Lt2))
  /-- combinations for the states before file 2 -/
  A : Array Lt2
  /-- rows used -/
  rr : Array (Array Nat)
  /-- exact values, 31 numbers each -/
  u : Array (Array Nat)

def nums (s : String) : Array Nat := Id.run do
  let mut out := #[]; let mut x := 0; let mut inn := false
  for c in s.toList do
    if c.isDigit then x := 10 * x + (c.toNat - 48); inn := true
    else
      if inn then out := out.push x
      x := 0; inn := false
  if inn then out := out.push x
  return out

def prs (a : Array Nat) : Lt2 := (List.range ((a.size - 1) / 2)).map fun i => (a[2*i+1]!, a[2*i+2]!)

initialize mdRef : IO.Ref (Option MD) ← IO.mkRef none
def md : IO MD := do
  if let some m ← mdRef.get then return m
  let ls := (← IO.FS.lines "research/r6/mach.txt").map nums
  let h := ls[0]!; let sig := ls[1]!
  let nt := ls[2]![0]!
  let top := ls.extract 3 (3 + nt)
  let mut p := 3 + nt
  let mut fn : Array (Array (Array Lt2)) := Array.replicate 8 #[]
  for d in [7, 6, 5, 4, 3, 2] do
    let c := ls[p]![0]!; p := p + 1
    fn := fn.set! d ((Array.range c).map fun i => (ls.extract (p + 10 * i) (p + 10 * i + 10)).map prs)
    p := p + 10 * c
  let c := ls[p]![0]!; p := p + 1
  let A := (ls.extract p (p + c)).map prs; p := p + c
  let f1 := ls[p]![1]!
  for d in [1, 0] do
    let c := ls[p]![0]!; p := p + 1
    fn := fn.set! d ((Array.range c).map fun i => (ls.extract (p + 10 * i) (p + 10 * i + 10)).map prs)
    p := p + 10 * c
  let mut rr : Array (Array Nat) := Array.replicate 9 #[]
  rr := rr.set! 8 (top.map fun v => (List.range 31).foldl (fun r n => if v[n]! != 0 then n + 1 else r) 0)
  for k in List.range 8 do
    let d := 7 - k
    rr := rr.set! d (fn[d]!.map fun f => f.foldl (fun r l => l.foldl (fun r y => max r rr[d+1]![y.2]!) r) 0)
  let m ← mach
  let u := m.top.map fun x => (Array.range 31).map fun n =>
    ((x >>> (1408 * n)) % 2 ^ 176 + 2 ^ sig[n]! - 1) >>> sig[n]!
  let r : MD := { sb := h[0]!, sa := h[1]!, mb := h[2]!, ua := h[3]!, f1, sig, top, fn, A, rr, u }
  mdRef.set (some r); return r

/-- Width of the digits of the certificate. -/
def w : Nat := 80
def pk31 (v : Array Nat) : Nat := (List.range 31).foldl (fun s n => s + v[n]! <<< (w * n)) 0

/-! ## Helpers -/

def c6 (s : String) : Name := `Chess.R6 ++ Name.mkSimple s
def e6 (s : String) : Expr := c0 (c6 s)
def lt2T : Expr := lT pairT
def brT : Expr := c0 ``BR
def lpE (l : Lt2) : Expr := listE pairT (l.map pairE)
def brE (r : Nat) (l : Array Lt2) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) natT (lT lt2T) (lit r) (listE lt2T (l.toList.map lpE))
def llE (l : List (List Nat)) : Expr := listE (lT natT) (l.map fun x => listE natT (x.map lit))
def lnE (l : List Nat) : Expr := listE natT (l.map lit)

/-- Application of a theorem: named arguments, the others in order. -/
def apN (n : Name) (named : List (Name × Expr)) (ex : List Expr) : CommandElabM Expr := do
  let some ci := (← getEnv).find? n | throwError "no {n}"
  let mut t := ci.type
  let mut e := mkConst n (ci.levelParams.map fun _ => .zero)
  let mut ex := ex
  while t.isForall do
    let .forallE x _ b _ := t | break
    -- without further arguments the application stays partial
    let some (a, r) := (match named.find? (fun y => y.1 == x.eraseMacroScopes) with
      | some y => some (y.2, ex)
      | none => match ex with
        | a :: l => some (a, l)
        | [] => none) | break
    ex := r
    e := .app e a; t := b
  unless ex.isEmpty do throwError "{n}: too many arguments"
  return e

/-- Adds a theorem whose type is the inferred one. -/
def addI (n : Name) (e : Expr) : CommandElabM Unit := do
  let ty ← liftTermElabM (do let t ← inferType e; instantiateMVars t.headBeta)
  addT n ty e

def rfN (a : Expr) : Expr := rfE natT a
def foralls (bs : List (Name × Expr)) (e : Expr) : Expr := bs.foldr (fun b e => .forallE b.1 b.2 e .default) e
def lams (bs : List (Name × Expr)) (e : Expr) : Expr := bs.foldr (fun b e => .lam b.1 b.2 e .default) e

/-- `name : ∀ bs, lhs = P.map f rows` in portions of at most `mx` entries. `lhs`, `f` under the binders. -/
partial def mapEq (name : String) (bs : List (Name × Expr)) (α : Expr) (cnt n : Nat) (lhs f rows : Expr) (mx := 600) :
    CommandElabM Unit := do
  let vs := (Array.range bs.length).map fun i => Expr.bvar (bs.length - 1 - i)
  let rec go (k o st : Nat) (x p : Expr) : CommandElabM Expr := do
    let rhs := mkAppN (c0 ``P.map) #[α, natT, f, lit k, p]
    if cnt / st ≤ mx || k == 0 then
      let t := s!"{name}_{st}_{o}"
      addT (c6 t) (foralls bs (eqE (pT natT k) x rhs)) (lams bs (rfE (pT natT k) rhs))
      return mkAppN (e6 t) vs
    else
      let h1 ← go (k - 1) o (2 * st) (.proj ``Prod 0 x) (.proj ``Prod 0 p)
      let h2 ← go (k - 1) (o + st) (2 * st) (.proj ``Prod 1 x) (.proj ``Prod 1 p)
      return mkAppN (c0 ``P.map_join) #[α, natT, f, lit (k - 1), x, p, h1, h2]
  let pf ← go n 0 1 lhs rows
  addT (c6 name) (foralls bs (eqE (pT natT n) lhs (mkAppN (c0 ``P.map) #[α, natT, f, lit n, rows]))) (lams bs pf)

/-- Proof of `∀ t < n, p t = true` in portions. -/
def belowE6 (name : String) (p : Expr) (n len : Nat) : CommandElabM Unit := do
  let mut pf := mkApp (c0 ``below_zero) p
  let mut a := 0
  while a < n do
    let l := min len (n - a)
    let t := s!"{name}_{a}"
    addT (c6 t) (isTrue (mkApp3 (c0 ``allR) p (lit a) (lit l))) rflB
    pf := mkApp5 (c0 ``below_add) p (lit a) (lit l) pf (e6 t)
    a := a + l
  addT (c6 name) (.forallE `t natT (.forallE `h (mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) (.bvar 0) (lit n))
    (isTrue (.app p (.bvar 1))) .default) .default) pf

def cntU (m : Mach) (d : Nat) : Nat := m.cnt[d]!
def cntL (m : MD) (d : Nat) : Nat := if d == 8 then m.top.size else m.fn[d]!.size

/-- `2 ^ (w * 31 * N) - 1` and so on. -/
def maskN (N : Nat) : Nat := 2 ^ (w * (31 * N)) - 1
def repW (L c : Nat) : Nat := c * ((2 ^ (w * L) - 1) / (2 ^ w - 1))

def bigM (m : MD) : Expr := lit (2 ^ m.mb)
def Uv : Expr := mkApp3 (c0 ``dgT) (lit w) (lit 10) (e6 "U8")
def Lv (m : MD) : Expr := mkApp3 (c0 ``dgT) (lit w) (lit (depth m.top.size)) (e6 "L8")

/-! ## Base: tables, values at the end, sizes -/

def addBase : CommandElabM Unit := do
  let m ← md; let mc ← mach
  let t0 ← IO.monoMsNow
  for d in List.range 8 do
    let c := cntL m d; let n := depth c
    addE (c6 s!"Bt{d}") (pT brT n) (treeE brT (fun i => brE m.rr[d]![i]! m.fn[d]![i]!) (brE m.rr[d]![0]! m.fn[d]![0]!) c n 0 1)
  for d in List.range 9 do
    let c := cntL m d; let n := depth c
    addE (c6 s!"Br{d}") (pT natT n) (treeE natT (fun i => lit m.rr[d]![i]!) (lit m.rr[d]![0]!) c n 0 1)
  let nn := fun (d : Nat) => lit (depth (cntL m d))
  addE (c6 "BM") (c0 ``Mch) (mkAppN (c0 ``mkB) ((Array.range 8).map nn ++ (Array.range 8).map fun d => e6 s!"Bt{d}"))
  addE (c6 "UM") (c0 ``Mch) (mkAppN (c0 ``mkU) (#[2,3,4,5,6,7].map (fun d => lit (depth mc.cnt[d]!)) ++
    #[2,3,4,5,6,7].map fun d => nmE s!"Rows{d}"))
  let n8 := depth m.top.size
  addE (c6 "U8") (pT natT 10) (treeE natT (fun i => lit (pk31 m.u[i]!)) (lit (pk31 m.u[0]!)) mc.top.size 10 0 1)
  addE (c6 "L8") (pT natT n8) (treeE natT (fun i => lit (pk31 m.top[i]!)) (lit (pk31 m.top[0]!)) m.top.size n8 0 1)
  let pkV := fun (v : Array Nat) => (List.range 31).foldl (fun s n =>
    if v[n]! == 0 then s else s + (v[n]! <<< m.sig[n]! * repN 8) <<< (1408 * n)) 0
  addE (c6 "V8C") (pT natT n8) (treeE natT (fun i => lit (pkV m.top[i]!)) (lit (pkV m.top[0]!)) m.top.size n8 0 1)
  addE (c6 "sg") (.forallE `n natT natT .default) (.app (c0 ``sgL) (lnE m.sig.toList))
  logT "tables" t0
  -- values at the end
  let sg := e6 "sg"
  belowE6 "u8a" (natLam `t (mkApp3 (c0 ``topB) (lit w) (bigM m) (mkApp4 (c0 ``P.get) natT (lit 10) (e6 "U8") (.bvar 0))))
    mc.top.size 256
  belowE6 "l8a" (natLam `t (mkApp3 (c0 ``topB) (lit w) (bigM m) (mkApp4 (c0 ``P.get) natT (lit n8) (e6 "L8") (.bvar 0))))
    m.top.size 256
  let get := fun (n : Nat) (V : Expr) => mkApp4 (c0 ``P.get) natT (lit n) V (.bvar 0)
  belowE6 "v8a" (natLam `t (mkAppN (c0 ``packB) #[sg, lit w, get n8 (e6 "L8"), get n8 (e6 "Br8"), get n8 (e6 "V8C")]))
    m.top.size 128
  let tp ← apN ``VecF.top [(`m, lit m.top.size), (`n, lit n8), (`rr, e6 "Br8"), (`V, e6 "V8C"), (`C, e6 "L8"), (`sg, sg), (`w, lit w)]
    [e6 "v8a"]
  addE (c6 "topF") (.forallE `t natT (.forallE `i natT natT .default) .default)
    (.lam `t natT (.lam `i natT (mul (.app sg (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)))
      (mkApp5 (c0 ``dgT) (lit w) (lit n8) (e6 "L8") (.bvar 1) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)))) .default) .default)
  addT (c6 "V8C_ok") (mkAppN (c0 ``VecF) #[lit n8, lit m.top.size, e6 "Br8", e6 "V8C", e6 "topF", lit 1]) tp
  logT "values at the end" t0

/-- Sizes of the tables, for the certificate. -/
def addSizes : CommandElabM Unit := do
  let m ← md; let mc ← mach
  let t0 ← IO.monoMsNow
  let ks := (List.range 7).map fun k => 8 - k
  let gN := fun (l : Expr) => natLam `k (mkApp4 (mkConst ``List.getD [0]) natT l (.bvar 0) (lit 0))
  let fT := Expr.forallE `k natT natT .default
  addE (c6 "NU") fT (gN (lnE (ks.map (cntU mc))))
  addE (c6 "NL") fT (gN (lnE (ks.map (cntL m))))
  for d in [7, 6, 5, 4, 3, 2] do
    let n := depth mc.cnt[d]!
    let p := natLam `t (mkApp3 (c0 ``szQ10) (lit 0) (lit mc.cnt[d+1]!) (.app (c0 ``selQ) (mkApp4 (c0 ``gtQ) (c0 ``Row) (lit n)
      (nmE s!"Rows{d}") (.bvar 0))))
    belowE6 s!"szU{d}" p mc.cnt[d]! 512
    let hf := natLam `t (rfE (.forallE `τ natT lt2T .default) (mkApp2 (e6 "UM") (lit d) (.bvar 0)))
    let pf ← apN ``MOK.ofU [(`B, e6 "UM"), (`d, lit d), (`m, lit mc.cnt[d]!), (`m', lit mc.cnt[d+1]!), (`n, lit n),
      (`rows, nmE s!"Rows{d}")] [hf, e6 s!"szU{d}"]
    addT (c6 s!"mokU{d}") (mkAppN (c0 ``MOK) #[e6 "UM", lit 0, lit d, lit mc.cnt[d]!, lit mc.cnt[d+1]!]) pf
    let n := depth (cntL m d)
    let p := natLam `t (mkApp3 (c0 ``szQ10) (lit m.sb) (lit (cntL m (d+1))) (mkApp2 (c0 ``ntQ) pairT (.proj ``Prod 1
      (mkApp4 (c0 ``gtQ) brT (lit n) (e6 s!"Bt{d}") (.bvar 0)))))
    belowE6 s!"szL{d}" p (cntL m d) 512
    let hf := natLam `t (natLam `τ (rfE lt2T (mkApp3 (e6 "BM") (lit d) (.bvar 1) (.bvar 0))))
    let pf ← apN ``MOK.ofL [(`B, e6 "BM"), (`s, lit m.sb), (`d, lit d), (`m, lit (cntL m d)), (`m', lit (cntL m (d+1))), (`n, lit n),
      (`rows, e6 s!"Bt{d}")] [hf, e6 s!"szL{d}"]
    addT (c6 s!"mokL{d}") (mkAppN (c0 ``MOK) #[e6 "BM", lit m.sb, lit d, lit (cntL m d), lit (cntL m (d+1))]) pf
  let hs := fun s => [7, 6, 5, 4, 3, 2].map fun d => e6 s!"{s}{d}"
  addI (c6 "mallU") (← apN ``MAll.of [(`B, e6 "UM"), (`s, lit 0), (`N, e6 "NU")] (hs "mokU"))
  addI (c6 "mallL") (← apN ``MAll.of [(`B, e6 "BM"), (`s, lit m.sb), (`N, e6 "NL")] (hs "mokL"))
  let n8 := depth m.top.size
  addI (c6 "topU") (← apN ``Pk.top [(`w, lit w), (`M, bigM m), (`m, lit mc.top.size), (`n, lit 10), (`s, lit 0), (`V, e6 "U8"),
    (`B, e6 "UM")] [e6 "u8a"])
  addI (c6 "topL") (← apN ``Pk.top [(`w, lit w), (`M, bigM m), (`m, lit m.top.size), (`n, lit n8), (`s, lit m.sb), (`V, e6 "L8"),
    (`B, e6 "BM")] [e6 "l8a"])
  -- combinations, masks, lists of types
  let n2 := depth m.A.size
  addE (c6 "At") (pT lt2T n2) (treeE lt2T (fun i => lpE m.A[i]!) (lpE m.A[0]!) m.A.size n2 0 1)
  let p := natLam `t (mkApp4 (c0 ``szQ) (mkApp2 (c0 ``Nat.pow) (lit 2) (lit m.sa)) (lit (cntL m 2)) (mkApp4 (c0 ``gtQ) lt2T (lit n2) (e6 "At") (.bvar 0)) (lit 0))
  belowE6 "szA" p m.A.size 512
  addI (c6 "aok") (← apN ``AOK.of [(`n, lit n2), (`sa, lit m.sa), (`m, lit m.A.size), (`p, lit (cntL m 2)), (`At, e6 "At")] [e6 "szA"])
  addE (c6 "msk") natT (lit (repW 1519 (2 ^ (w - m.sb) - 1)))
  addI (c6 "mskT") (← apN ``msk_ok [(`w, lit w), (`L, lit 1519), (`c, lit (2 ^ (w - m.sb) - 1)), (`x, e6 "msk")] [rflB, rflB])
  let mut Ns : List Nat := []
  for cl in List.range 3 do
    for c in List.range 17 do
      let K := Kc cl c; let N := K.length
      unless N == 0 do
        unless Ns.contains N do
          Ns := N :: Ns
          addE (c6 s!"mkN{N}") natT (lit (maskN N))
          addE (c6 s!"hg{N}") natT (lit (repW (31 * N) (2 ^ (w - 1))))
          addI (c6 s!"hg{N}_ok") (← apN ``hg_ok [(`w, lit w), (`L, mul (lit 31) (lit N)), (`x, e6 s!"hg{N}")] [rflB, rflB])
        let Kx := mkApp2 (c0 ``Kc) (lit cl) (lit c)
        addT (c6 s!"kf{cl}_{c}") (mkApp4 (c0 ``KF) (lit 2) Kx (lit c) (lit N))
          (mkAppN (c0 ``KF.mk) #[lit 2, Kx, lit c, lit N, rflB, rfN (lit N), rflB])
  logT "sizes" t0

/-! ## Steps written out -/

/-- `Σ m * V[t]` for a list. -/
def smE (g : Array Expr) (l : Lt2) : Expr :=
  let tm := fun (y : Nat × Nat) => if y.1 == 1 then g[y.2]! else mul (lit y.1) g[y.2]!
  match l with | [] => lit 0 | y :: l => l.foldl (fun s y => R5.Gen.add s (tm y)) (tm y)

def selN (r : Row) (τ : Nat) : Lt2 := selR r τ

/-- Exact states: `StU{d}_{τ}` with `StU{d}_{τ}_ok`. -/
def addStU (d : Nat) : CommandElabM Unit := do
  let mc ← mach; let m ← md
  let t0 ← IO.monoMsNow
  let c := mc.cnt[d]!; let n := depth c; let n' := depth mc.cnt[d+1]!
  let rows := (Array.range c).map (rowOf mc d)
  let g := (Array.range mc.cnt[d+1]!).map fun t => pth n' t (.bvar 0)
  for τ in List.range 10 do
    let nam := s!"StU{d}_{τ}"
    let ls := rows.map (selN · τ)
    let bs := [(`V, pT natT n')]
    addE (c6 nam) (.forallE `V (pT natT n') (pT natT n) .default)
      (lams bs (treeE natT (fun i => smE g ls[i]!) (smE g ls[0]!) c n 0 1))
    let f := Expr.lam `R (c0 ``Row) (mkApp3 (c0 ``smQ) (lit n') (.bvar 1) (mkApp2 (c0 ``selQ) (.bvar 0) (lit τ))) .default
    mapEq (nam ++ "_eq") bs (c0 ``Row) c n (.app (e6 nam) (.bvar 0)) f (nmE s!"Rows{d}")
    let k := 7 - d
    let pf ← apN ``UStep.of [(`w, lit w), (`M, bigM m), (`k, lit k), (`m, lit c), (`m', lit mc.cnt[d+1]!), (`n, lit n), (`n', lit n'),
      (`τ, lit τ), (`UB, e6 "UM"), (`N, e6 "NU"), (`u, Uv), (`St, e6 nam), (`rows, nmE s!"Rows{d}"),
      (`f, lams bs f)] [rflB, e6 "mallU", .proj ``And 1 (e6 "topU"), rflB, rfN (lit c), rfN (lit mc.cnt[d+1]!),
        lams bs (.lam `R (c0 ``Row) (mkApp4 (c0 ``fU) (lit n') (.bvar 1) (lit τ) (.bvar 0)) .default),
        natLam `t (rfE (.forallE `τ natT lt2T .default) (mkApp2 (e6 "UM") (lit d) (.bvar 0))), e6 (nam ++ "_eq")]
    addT (c6 (nam ++ "_ok")) (mkAppN (c0 ``UStep) #[lit w, bigM m, e6 "UM", Uv, lit k, lit c, lit mc.cnt[d+1]!, lit n, lit n', lit τ, e6 nam]) pf
  logT s!"exact step {d}" t0

/-- Machine, rounded down: `StL{d}_{τ}`. -/
def addStL (d : Nat) : CommandElabM Unit := do
  let m ← md
  let t0 ← IO.monoMsNow
  let c := cntL m d; let c' := cntL m (d+1); let n := depth c; let n' := depth c'
  let g := (Array.range c').map fun t => pth n' t (.bvar 0)
  for τ in List.range 10 do
    let nam := s!"StL{d}_{τ}"
    let lf := fun (l : Lt2) => land (shr (smE g l) (lit m.sb)) (e6 "msk")
    let bs := [(`V, pT natT n')]
    addE (c6 nam) (.forallE `V (pT natT n') (pT natT n) .default)
      (lams bs (treeE natT (fun i => lf m.fn[d]![i]![τ]!) (lf m.fn[d]![0]![τ]!) c n 0 1))
    let f := Expr.lam `R brT (land (shr (mkApp3 (c0 ``smQ) (lit n') (.bvar 1) (mkApp3 (c0 ``ntQ) pairT (.proj ``Prod 1 (.bvar 0)) (lit τ)))
      (lit m.sb)) (e6 "msk")) .default
    mapEq (nam ++ "_eq") bs brT c n (.app (e6 nam) (.bvar 0)) f (e6 s!"Bt{d}")
    let k := 7 - d
    let pf ← apN ``LStep.of [(`w, lit w), (`M, bigM m), (`s, lit m.sb), (`k, lit k), (`m, lit c), (`m', lit c'), (`n, lit n), (`n', lit n'),
      (`τ, lit τ), (`msk, e6 "msk"), (`B, e6 "BM"), (`N, e6 "NL"), (`v, Lv m), (`St, e6 nam), (`rows, e6 s!"Bt{d}"),
      (`f, lams bs f)] [rflB, rflB, e6 "mallL", .proj ``And 1 (e6 "topL"), rflB, rfN (lit c), rfN (lit c'), e6 "mskT",
        lams bs (.lam `R brT (mkAppN (c0 ``fL) #[lit n', .bvar 1, lit τ, lit m.sb, e6 "msk", .bvar 0]) .default),
        natLam `t (rfE lt2T (mkApp3 (e6 "BM") (lit d) (.bvar 0) (lit τ))), e6 (nam ++ "_eq")]
    addT (c6 (nam ++ "_ok")) (mkAppN (c0 ``LStep) #[lit w, bigM m, lit m.sb, e6 "BM", Lv m, lit k, lit c, lit c', lit n, lit n', lit τ, e6 nam]) pf
  logT s!"machine step {d}" t0

/-- The comparison of all states before file 2. -/
def addCk : CommandElabM Unit := do
  let m ← md
  let t0 ← IO.monoMsNow
  let c := m.A.size; let n := depth c; let c' := cntL m 2; let n' := depth c'
  let bs := [(`VC, pT natT n'), (`Hg, natT), (`VU, pT natT n)]
  let g := (Array.range c').map fun t => pth n' t (.bvar 2)
  let H := Expr.bvar 1
  let leaf := fun (i : Nat) => mkApp2 (c0 ``Nat.beq) (land (mkApp2 (c0 ``Nat.sub) (R5.Gen.add (smE g m.A[if i < c then i else 0]!) H)
    (mul (lit (2 ^ m.ua)) (pth n i (.bvar 0)))) H) H
  let bT := c0 ``Bool
  let ty := foralls bs (pT bT n)
  addE (c6 "Ck") ty (lams bs (treeE bT leaf (leaf 0) (2 ^ n) n 0 1))
  logT "comparison defined" t0
  addT (c6 "Ck_ok") (mkAppN (c0 ``CmpOK) #[lit m.ua, lit n, lit n', e6 "At", e6 "Ck"])
    (lams bs (rfE (pT bT n) (mkApp3 (e6 "Ck") (.bvar 2) (.bvar 1) (.bvar 0))))
  logT "comparison" t0

elab "r6_base" : command => addBase
elab "r6_sizes" : command => addSizes
elab "r6_stu " d:num : command => addStU d.getNat
elab "r6_stl " d:num : command => addStL d.getNat
elab "r6_ck" : command => addCk

end Chess.R6.Gen
