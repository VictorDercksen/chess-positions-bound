import ChessBound.R9TabGen
import ChessBound.R9Run
import ChessBound.E7CGen
/-!
# Programs that write the certificate of a machine with 13 types

The programs of `E7CGen` for the types of `R9Cert`: tag `X`, files `research/r6/m13_X.txt` (the machine, 13 lists for each function) and `research/r6/u8_X.txt`.
The tables are those of `R7BtX` (types 0 to 9) and `R7BtXf` (types 10 to 12 in the places 7 to 9), from `mach_X.txt` and `mach_Xf.txt`. The result is
`Chess.C7.X.mach : C.Mach7 ...`. Nothing here is trusted.
-/

namespace Chess.R7.W.C.CGen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen Chess.R7.W.C.TabGen
open Chess.R7.Ep.CGen (cst KK)

/-! ## The machine and the names -/

initialize tagRef : IO.Ref String ← IO.mkRef ""

initialize mdRef : IO.Ref (Option MD) ← IO.mkRef none
def md : IO MD := do
  if let some m ← mdRef.get then return m
  let X ← tagRef.get
  let ls := (← IO.FS.lines s!"research/r6/m13_{X}.txt").map nums
  let h := ls[0]!; let sig := ls[1]!
  let nt := ls[2]![0]!
  let top := ls.extract 3 (3 + nt)
  let mut p := 3 + nt
  let mut fn : Array (Array (Array Lt2)) := Array.replicate 8 #[]
  for d in [7, 6, 5, 4, 3, 2] do
    let c := ls[p]![0]!; p := p + 1
    fn := fn.set! d ((Array.range c).map fun i => (ls.extract (p + 13 * i) (p + 13 * i + 13)).map prs)
    p := p + 13 * c
  let c := ls[p]![0]!; p := p + 1
  let A := (ls.extract p (p + c)).map prs; p := p + c
  let f1 := ls[p]![1]!
  for d in [1, 0] do
    let c := ls[p]![0]!; p := p + 1
    fn := fn.set! d ((Array.range c).map fun i => (ls.extract (p + 13 * i) (p + 13 * i + 13)).map prs)
    p := p + 13 * c
  let u := (← IO.FS.lines s!"research/r6/u8_{X}.txt").map nums |>.filter (·.size == 31)
  let r : MD := { sb := h[0]!, sa := h[1]!, mb := h[2]!, ua := h[3]!, f1, sig, top, fn, A, rr := #[], u }
  mdRef.set (some r); return r

/-- Names of the machine; `T` stands for the tag. -/
def c6 (s : String) : Name := `Chess.C7.T ++ Name.mkSimple s
def e6 (s : String) : Expr := c0 (c6 s)
def ren (X : String) : Name → Name
  | n@(.str (.str (.str (.str .anonymous "Chess") "C7") "T") s) =>
    if s.startsWith "Bt" then `Chess.R7 ++ Name.mkSimple s!"{X}_{s}" else if s.startsWith "fBt" then `Chess.R7 ++ Name.mkSimple s!"{X}f_{s.drop 1}" else if s.isEmpty then n else `Chess.C7 ++ Name.mkSimple X ++ Name.mkSimple s
  | n => n
def renE (X : String) (e : Expr) : Expr := e.replace fun
  | .const n l => some (.const (ren X n) l)
  | _ => none
def addE (n : Name) (ty e : Expr) : CommandElabM Unit := do
  let X ← tagRef.get
  R5.Gen.addE (ren X n) (renE X ty) (renE X e)
def addT (n : Name) (ty e : Expr) : CommandElabM Unit := do
  let X ← tagRef.get
  R5.Gen.addT (ren X n) (renE X ty) (renE X e)

/-- `Hv (hC c K)`, and dead states. -/
def HV7 : CommandElabM Expr := return mkApp (c0 ``Hv) (mkApp2 (c0 ``hC) (cst (← tagRef.get)) (lit KK))
def HVd7 : CommandElabM Expr := return mkApp (c0 ``Hv_dead) (mkApp2 (c0 ``hC) (cst (← tagRef.get)) (lit KK))

/-! ## Helpers -/

/-- Adds a theorem whose type is the inferred one. -/
def addI (n : Name) (e : Expr) : CommandElabM Unit := do
  let e := renE (← tagRef.get) e
  let ty ← liftTermElabM (do let t ← inferType e; instantiateMVars t.headBeta)
  addT n ty e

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

/-! ## Sizes -/

def Uv : Expr := mkApp3 (c0 ``dgT) (lit w) (lit 10) (e6 "U8")
def Lv (m : MD) : Expr := mkApp3 (c0 ``dgT) (lit w) (lit (depth m.top.size)) (e6 "L8")

/-! ## Values at the end, sizes -/

/-- The lists of type `τ`: table and place in its rows. -/
def tyT (d τ : Nat) : Expr × Nat := if τ < 10 then (e6 s!"Bt{d}", τ) else (e6 s!"fBt{d}", τ - 3)
def rwT (d τ : Nat) : Expr × Nat := if τ < 10 then (rowsA d, τ) else (rowsB d, τ - 3)

/-- Tables of a machine for the evaluation: `X_Bt{d}`, `X_BM`. -/
def addTabs (X : String) (fn : Array (Array (Array Lt2))) : CommandElabM Unit := do
  let dp := fun d => depth fn[d]!.size
  for d in List.range 8 do
    let c := fn[d]!.size; let n := depth c
    R5.Gen.addE (`Chess.R7 ++ Name.mkSimple s!"{X}_Bt{d}") (pT brT n) (treeE brT (fun i => brE 28 fn[d]![i]!) (brE 28 fn[d]![0]!) c n 0 1)
  R5.Gen.addE (`Chess.R7 ++ Name.mkSimple s!"{X}_BM") (c0 ``Mch) (mkAppN (c0 ``mkB) ((Array.range 8).map (fun d => lit (dp d)) ++
    (Array.range 8).map fun d => c0 (`Chess.R7 ++ Name.mkSimple s!"{X}_Bt{d}")))

/-- Tables of the machine, for the certificate and for the evaluation. -/
def addMach : CommandElabM Unit := do
  let m ← md; let X ← tagRef.get
  let bm := fun (Y : String) => c0 (`Chess.R7 ++ Name.mkSimple s!"{Y}_BM")
  addTabs X (m.fn.map fun f => f.map fun r => r.extract 0 10)
  addTabs (X ++ "f") (m.fn.map fun f => f.map fun r => r.extract 0 7 ++ r.extract 10 13)
  addE (c6 "BM") (c0 ``Mch) (mkApp2 (c0 ``mrg) (bm X) (bm (X ++ "f")))
  -- both tables agree for the types without a mark
  let ns := (Array.range 8).map fun d => lit (depth (cntL m d))
  let q := fun d => mkApp4 (c0 ``W.eq7B) ns[d]! ns[d]! (e6 s!"Bt{d}") (e6 s!"fBt{d}")
  for d in List.range 8 do addT (c6 s!"eq7_{d}") (isTrue (q d)) rflB
  addT (c6 "eq7") (mkApp2 (c0 ``W.Eq7) (bm X) (bm (X ++ "f"))) (mkAppN (c0 ``W.Eq7.of) (ns ++ ns ++ (Array.range 8).map (fun d => e6 s!"Bt{d}") ++
    (Array.range 8).map (fun d => e6 s!"fBt{d}") ++ (Array.range 8).map fun d => e6 s!"eq7_{d}"))
  let n8 := depth m.top.size
  addE (c6 "L8") (pT natT n8) (treeE natT (fun i => lit (pk31 m.top[i]!)) (lit (pk31 m.top[0]!)) m.top.size n8 0 1)
  addE (c6 "sg") (.forallE `n natT natT .default) (.app (c0 ``sgL) (lnE m.sig.toList))
  addE (c6 "OK") (.sort .zero) (mkAppN (c0 ``Mach7) #[cst (← tagRef.get), lit KK, e6 "sg", lit w, lit n8, e6 "L8", e6 "BM",
    lit (2 ^ (7 * m.sb + m.ua)), lit (2 ^ m.f1)])

def addBase : CommandElabM Unit := do
  let m ← md; let mc ← mach
  let t0 ← IO.monoMsNow
  unless m.u.size == mc.cnt[8]! do throwError "values at the end: {m.u.size}, {mc.cnt[8]!}"
  addE (c6 "UM") (c0 ``Mch) (mkAppN (c0 ``mkU) (#[2,3,4,5,6,7].map (fun d => lit (depth mc.cnt[d]!)) ++
    #[2,3,4,5,6,7].map (fun d => lit (depth mc.cnt[d]!)) ++ #[2,3,4,5,6,7].map rowsA ++ #[2,3,4,5,6,7].map rowsB))
  let n8 := depth m.top.size
  addE (c6 "U8") (pT natT 10) (treeE natT (fun i => lit (pk31 m.u[i]!)) (lit (pk31 m.u[0]!)) mc.top.size 10 0 1)
  logT "tables" t0
  belowE6 "u8a" (natLam `t (mkApp3 (c0 ``topB) (lit w) (bigM m) (mkApp4 (c0 ``P.get) natT (lit 10) (e6 "U8") (.bvar 0))))
    mc.top.size 256
  belowE6 "l8a" (natLam `t (mkApp3 (c0 ``topB) (lit w) (bigM m) (mkApp4 (c0 ``P.get) natT (lit n8) (e6 "L8") (.bvar 0))))
    m.top.size 256
  addE (c6 "topF") (.forallE `t natT (.forallE `i natT natT .default) .default)
    (.lam `t natT (.lam `i natT (mul (.app (e6 "sg") (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)))
      (mkApp5 (c0 ``dgT) (lit w) (lit n8) (e6 "L8") (.bvar 1) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)))) .default) .default)
  logT "values at the end" t0

/-- The constants are bounded by the values at the end. -/
def addU8b : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let p := natLam `q (mkApp3 (mkConst ``List.all [0]) natT (mkApp (c0 ``List.range) (lit 9)) (natLam `f
    (mkAppN (c0 ``chkB) #[cst (← tagRef.get), lit KK, e6 "sg", lit w, nmE "Tb8", lit 10, e6 "U8", .bvar 1, .bvar 0])))
  belowE6 "u8b" p 64 1
  logT "constants" t0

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
    for (z, R) in [("", rowsA d), ("B", rowsB d)] do
      let p := natLam `t (mkApp3 (c0 ``szQ10) (lit 0) (lit mc.cnt[d+1]!) (.app (c0 ``selQ) (mkApp4 (c0 ``gtQ) (c0 ``Row) (lit n) R (.bvar 0))))
      belowE6 s!"szU{z}{d}" p mc.cnt[d]! 512
    let hf := natLam `t (rfE (.forallE `τ natT lt2T .default) (mkApp2 (e6 "UM") (lit d) (.bvar 0)))
    let pf ← apN ``MOK.ofU [(`B, e6 "UM"), (`d, lit d), (`m, lit mc.cnt[d]!), (`m', lit mc.cnt[d+1]!), (`n, lit n), (`n', lit n),
      (`rows, rowsA d), (`rows', rowsB d)] [hf, e6 s!"szU{d}", e6 s!"szUB{d}"]
    addT (c6 s!"mokU{d}") (mkAppN (c0 ``MOK) #[e6 "UM", lit 0, lit d, lit mc.cnt[d]!, lit mc.cnt[d+1]!]) pf
    let n := depth (cntL m d)
    let X ← tagRef.get
    let mut hL : List Expr := []
    for (z, Y) in [("", X), ("f", X ++ "f")] do
      let p := natLam `t (mkApp3 (c0 ``szQ10) (lit m.sb) (lit (cntL m (d+1))) (mkApp2 (c0 ``ntQ) pairT (.proj ``Prod 1
        (mkApp4 (c0 ``gtQ) brT (lit n) (e6 s!"{z}Bt{d}") (.bvar 0)))))
      belowE6 s!"szL{z}{d}" p (cntL m d) 512
      let BY := c0 (`Chess.R7 ++ Name.mkSimple s!"{Y}_BM")
      let hf := natLam `t (natLam `τ (rfE lt2T (mkApp3 BY (lit d) (.bvar 1) (.bvar 0))))
      let pf ← apN ``R6.MOK.ofL [(`B, BY), (`s, lit m.sb), (`d, lit d), (`m, lit (cntL m d)), (`m', lit (cntL m (d+1))), (`n, lit n),
        (`rows, e6 s!"{z}Bt{d}")] [hf, e6 s!"szL{z}{d}"]
      let nam := s!"mokL{z}{d}_1"
      addT (c6 nam) (mkAppN (c0 ``R6.MOK) #[BY, lit m.sb, lit d, lit (cntL m d), lit (cntL m (d+1))]) pf
      hL := hL ++ [e6 nam]
    addT (c6 s!"mokL{d}") (mkAppN (c0 ``MOK) #[e6 "BM", lit m.sb, lit d, lit (cntL m d), lit (cntL m (d+1))]) (← apN ``MOK.ofM [(`B, c0 (`Chess.R7 ++ Name.mkSimple s!"{X}_BM")), (`B', c0 (`Chess.R7 ++ Name.mkSimple s!"{X}f_BM")), (`s, lit m.sb), (`d, lit d), (`m, lit (cntL m d)), (`m', lit (cntL m (d+1)))] hL)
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
  addI (c6 "aok") (← apN ``_root_.Chess.R6.AOK.of [(`n, lit n2), (`sa, lit m.sa), (`m, lit m.A.size), (`p, lit (cntL m 2)), (`At, e6 "At")] [e6 "szA"])
  addE (c6 "msk") natT (lit (repW 1519 (2 ^ (w - m.sb) - 1)))
  addI (c6 "mskT") (← apN ``msk_ok [(`w, lit w), (`L, lit 1519), (`c, lit (2 ^ (w - m.sb) - 1)), (`x, e6 "msk")] [rflB, rflB])
  let mut Ns : List Nat := []
  for cl in List.range 7 do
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

/-- Exact states: `StU{d}_{τ}` with `StU{d}_{τ}_ok`. -/
def addStU (d : Nat) : CommandElabM Unit := do
  let mc ← mach; let m ← md
  let t0 ← IO.monoMsNow
  let c := mc.cnt[d]!; let n := depth c; let n' := depth mc.cnt[d+1]!
  let rowsRA := (Array.range c).map (rowOf mc d); let rowsRB := (Array.range c).map (rowOfB mc d)
  let g := (Array.range mc.cnt[d+1]!).map fun t => pth n' t (.bvar 0)
  for τ in List.range 13 do
    let nam := s!"StU{d}_{τ}"
    let (R, τ') := rwT d τ
    let ls := (if τ < 10 then rowsRA else rowsRB).map (selN · τ')
    let bs := [(`V, pT natT n')]
    addE (c6 nam) (.forallE `V (pT natT n') (pT natT n) .default)
      (lams bs (treeE natT (fun i => smE g ls[i]!) (smE g ls[0]!) c n 0 1))
    let f := Expr.lam `R (c0 ``Row) (mkApp3 (c0 ``smQ) (lit n') (.bvar 1) (mkApp2 (c0 ``selQ) (.bvar 0) (lit τ'))) .default
    mapEq (nam ++ "_eq") bs (c0 ``Row) c n (.app (e6 nam) (.bvar 0)) f R
    let k := 7 - d
    let pf ← apN ``UStep.of [(`w, lit w), (`M, bigM m), (`k, lit k), (`m, lit c), (`m', lit mc.cnt[d+1]!), (`n, lit n), (`n', lit n'),
      (`τ, lit τ), (`τ', lit τ'), (`UB, e6 "UM"), (`N, e6 "NU"), (`u, Uv), (`St, e6 nam), (`rows, R),
      (`f, lams bs f)] [rflB, e6 "mallU", .proj ``And 1 (e6 "topU"), rflB, rfN (lit c), rfN (lit mc.cnt[d+1]!),
        lams bs (.lam `R (c0 ``Row) (mkApp4 (c0 ``fU) (lit n') (.bvar 1) (lit τ') (.bvar 0)) .default),
        natLam `t (rfE lt2T (mkApp3 (e6 "UM") (lit d) (.bvar 0) (lit τ))), e6 (nam ++ "_eq")]
    addT (c6 (nam ++ "_ok")) (mkAppN (c0 ``UStep) #[lit w, bigM m, e6 "UM", Uv, lit k, lit c, lit mc.cnt[d+1]!, lit n, lit n', lit τ, e6 nam]) pf
  logT s!"exact step {d}" t0

/-- Machine, rounded down: `StL{d}_{τ}`. -/
def addStL (d : Nat) : CommandElabM Unit := do
  let m ← md
  let t0 ← IO.monoMsNow
  let c := cntL m d; let c' := cntL m (d+1); let n := depth c; let n' := depth c'
  let g := (Array.range c').map fun t => pth n' t (.bvar 0)
  for τ in List.range 13 do
    let nam := s!"StL{d}_{τ}"
    let (Bt, τ') := tyT d τ
    let lf := fun (l : Lt2) => land (shr (smE g l) (lit m.sb)) (e6 "msk")
    let bs := [(`V, pT natT n')]
    addE (c6 nam) (.forallE `V (pT natT n') (pT natT n) .default)
      (lams bs (treeE natT (fun i => lf m.fn[d]![i]![τ]!) (lf m.fn[d]![0]![τ]!) c n 0 1))
    let f := Expr.lam `R brT (land (shr (mkApp3 (c0 ``smQ) (lit n') (.bvar 1) (mkApp3 (c0 ``ntQ) pairT (.proj ``Prod 1 (.bvar 0)) (lit τ')))
      (lit m.sb)) (e6 "msk")) .default
    mapEq (nam ++ "_eq") bs brT c n (.app (e6 nam) (.bvar 0)) f Bt
    let k := 7 - d
    let pf ← apN ``LStep.of [(`w, lit w), (`M, bigM m), (`s, lit m.sb), (`k, lit k), (`m, lit c), (`m', lit c'), (`n, lit n), (`n', lit n'),
      (`τ, lit τ), (`τ', lit τ'), (`msk, e6 "msk"), (`B, e6 "BM"), (`N, e6 "NL"), (`v, Lv m), (`St, e6 nam), (`rows, Bt),
      (`f, lams bs f)] [rflB, rflB, e6 "mallL", .proj ``And 1 (e6 "topL"), rflB, rfN (lit c), rfN (lit c'), e6 "mskT",
        lams bs (.lam `R brT (mkAppN (c0 ``fL) #[lit n', .bvar 1, lit τ', lit m.sb, e6 "msk", .bvar 0]) .default),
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

/-! ## Blocks -/

/-- A packed vector: expression, proof of `Pk`, number of lists of types. -/
structure PV where
  V : Expr
  h : Expr
  N : Nat
  c : Nat
deriving Inhabited

def llU (k : Nat) : Expr := mkAppN (c0 ``LL) #[lit 0, e6 "UM", Uv, lit k]
def llL (m : MD) (k : Nat) : Expr := mkAppN (c0 ``LL) #[lit m.sb, e6 "BM", Lv m, lit k]
def KcE (cl c : Nat) : Expr := mkApp2 (c0 ``Kc) (lit cl) (lit c)
def KcN (cl c : Nat) : Nat := (Kc cl c).length

/-- One step: `U` chooses the exact states. -/
def stepP (U : Bool) (d τ : Nat) (pre : List Nat) (q : Nat) (K kf : Expr) (cK : Nat) (x : PV) : PV :=
  let nam := (if U then "StU" else "StL") ++ s!"{d}_{τ}"
  { x with
    V := .app (e6 nam) x.V
    h := mkAppN (e6 (nam ++ "_ok")) #[x.V, lnE pre, K, lit q, lit cK, lit x.N, kf, x.h, rflB] }

/-- Packed values of the files 6 and 7 for class `cl`. -/
partial def addTop6 (cl : Nat) : CommandElabM Unit := do
  let m ← md; let mc ← mach
  let all := (Array.range 8).map fun d => (Array.range mc.cnt[d]!).map fun t => (rowOf mc d t, rowOfB mc d t)
  let sel := all.map fun rs => rs.map fun r => (Array.range 13).map fun τ => if τ < 10 then selN r.1 τ else selN r.2 (τ - 3)
  let t0 ← IO.monoMsNow
  let Ks := Kc cl 16
  let K0 := llE [[]]
  addT (c6 s!"kfN{cl}") (mkApp4 (c0 ``KF) (lit 0) K0 (lit 0) (lit 1)) (mkAppN (c0 ``KF.mk) #[lit 0, K0, lit 0, lit 1, rflB, rfN (lit 1), rflB])
  for U in [true, false] do
    let cnt := fun d => if U then cntU mc d else cntL m d
    let f := if U then llU 2 else llL m 2
    let n := depth (cnt 6)
    let mm := lit (cnt 6)
    -- numbers
    let v8 := if U then mc.top.mapIdx (fun i _ => pk31 m.u[i]!) else m.top.map pk31
    let msk := repW 1519 (2 ^ (w - m.sb) - 1)
    let stp := fun (d τ : Nat) (V : Array Nat) => (Array.range (cnt d)).map fun i =>
      let l := if U then sel[d]![i]![τ]! else m.fn[d]![i]![τ]!
      let s := l.foldl (fun s y => s + y.1 * V[y.2]!) 0
      if U then s else (s >>> m.sb) &&& msk
    let mut v7 : Array (Array Nat) := Array.replicate 13 #[]
    for b in List.range 13 do if Ks.any (fun κ => κ.getD 1 0 == b) then v7 := v7.set! b (stp 7 b v8)
    let vs := Ks.map fun κ => stp 6 (κ.getD 0 0) v7[κ.getD 1 0]!
    let V := (Array.range (cnt 6)).map fun i => (vs.foldl (fun (s : Nat × Nat) v => (s.1 + v[i]! <<< s.2, s.2 + w * 31)) (0, 0)).1
    let nam := (if U then "U" else "L") ++ s!"6_{cl}"
    addE (c6 nam) (pT natT n) (treeE natT (fun i => lit V[i]!) (lit V[0]!) (cnt 6) n 0 1)
    logT s!"{nam} defined" t0
    -- expression with proof
    let base : PV := { V := e6 (if U then "U8" else "L8"), h := .proj ``And 0 (e6 (if U then "topU" else "topL")), N := 1, c := 0 }
    let leaf := fun (κ : List Nat) =>
      let a := κ.getD 0 0; let b := κ.getD 1 0
      let x := stepP U 7 b [] 0 K0 (e6 s!"kfN{cl}") 0 base
      stepP U 6 a [b] 0 K0 (e6 s!"kfN{cl}") 0 x
    let rec go (l : List (List Nat)) : CommandElabM PV := do
      if l.length ≤ 1 then
        let x := leaf l.head!
        return { x with h := ← apN ``Pk.assoc [(`w, lit w), (`m, mm), (`n, lit n), (`V, x.V), (`f, f), (`κ, lnE l.head!)] [x.h] }
      let a := l.take ((l.length + 1) / 2); let b := l.drop ((l.length + 1) / 2)
      let x ← go a; let y ← go b
      let sh := lit (w * (31 * a.length))
      let g := Expr.lam `x natT (.lam `y natT (R5.Gen.add (.bvar 1) (shl (.bvar 0) sh)) .default) .default
      return { V := mkAppN (c0 ``map2Q) #[natT, natT, natT, g, lit n, x.V, y.V], N := l.length, c := 0,
               h := ← apN ``Pk.catQ [(`w, lit w), (`m, mm), (`n, lit n), (`N, sh), (`V1, x.V), (`V2, y.V), (`f, f), (`K1, llE a), (`K2, llE b), (`K, llE l)]
                 [rflB, x.h, y.h, rflB, rfE (lT (lT natT)) (llE l)] }
    let x ← go Ks
    -- comparison with the literal
    let rec cmp (j o : Nat) (x y : Expr) : CommandElabM Expr := do
      if n - j < 6 || j ≥ (if U then 2 else 0) then
        let t := s!"{nam}_c{j}_{o}"
        addT (c6 t) (isTrue (mkApp3 (c0 ``eqP) (lit (n - j)) x y)) rflB
        return mkApp4 (c0 ``eqP_eq) (lit (n - j)) x y (e6 t)
      else
        let h1 ← cmp (j + 1) o (.proj ``Prod 0 x) (.proj ``Prod 0 y)
        let h2 ← cmp (j + 1) (o + 2 ^ j) (.proj ``Prod 1 x) (.proj ``Prod 1 y)
        return mkAppN (c0 ``eqP_join) #[lit (n - j - 1), x, y, h1, h2]
    let pf ← cmp 0 0 x.V (e6 nam)
    let pk := fun (V : Expr) => mkAppN (c0 ``Pk) #[lit w, mm, lit n, V, f, lnE [], KcE cl 16]
    addT (c6 (nam ++ "_ok")) (pk (e6 nam))
      (← apN ``Pk.eqV [(`w, lit w), (`m, mm), (`n, lit n), (`V, x.V), (`V', e6 nam), (`f, f), (`pre, lnE []), (`K, KcE cl 16)] [x.h, pf])
    logT s!"{nam} checked" t0

initialize opsRef : IO.Ref (Array (Array Nat)) ← IO.mkRef #[]
/-- Restriction to at most `c` pawns on files 6 and 7. -/
def cutP (cl : Nat) (U : Bool) (d : Nat) (pre : List Nat) (c : Nat) (x : PV) : CommandElabM PV := do
  let m ← md; let mc ← mach
  let N := KcN cl c
  if N == x.N then
    if c == x.c then return x
    -- the same list: only the name changes
    return { x with c }
  let cnt := if U then cntU mc d else cntL m d
  let n := lit (depth cnt)
  let g := Expr.lam `x natT (land (.bvar 0) (e6 s!"mkN{N}")) .default
  let V := mkAppN (c0 ``mapQ) #[natT, natT, g, n, x.V]
  let f := if U then llU (8 - d) else llL m (8 - d)
  let h ← apN ``Pk.cutQ [(`w, lit w), (`m, lit cnt), (`n, n), (`V, x.V), (`f, f), (`pre, lnE pre), (`cl, lit cl), (`c, lit x.c), (`c', lit c),
    (`cK, lit c), (`N, lit N), (`mk, e6 s!"mkN{N}")] [x.h, e6 s!"kf{cl}_{c}", rfN (e6 s!"mkN{N}"), rflB]
  return { V, h, N, c }

/-- Operations of a step: one for each summand and factor. -/
def opsOf (l : Lt2) : Nat := l.foldl (fun s y => s + 1 + (if y.1 == 1 then 0 else 1)) 0

/-- All blocks of class `cl` with type `t5` on file 5 and `t4` on file 4. `lim`: bytes per declaration. -/
def addBlk (cl t5 t4 : Nat) (lim : Nat) : CommandElabM Unit := do
  let m ← md; let mc ← mach
  let t0 ← IO.monoMsNow
  let ok := fun (a b : Nat) => admB cl a b t4 t5 && Nat.ble (ln [a, b, t4, t5]) 16 && KcN cl (16 - ln [a, b, t4, t5]) != 0
  let bs := (List.range 13).filter fun b => (List.range 13).any fun a => ok a b
  if bs.isEmpty then return
  if (← opsRef.get).isEmpty then
    let all := (Array.range 8).map fun d => (Array.range mc.cnt[d]!).map fun t => (rowOf mc d t, rowOfB mc d t)
    opsRef.set (all.map fun rs => (Array.range 13).map fun τ => rs.foldl (fun s r => s + opsOf (if τ < 10 then selN r.1 τ else selN r.2 (τ - 3))) 0)
  let opsA ← opsRef.get
  let ops := fun (d τ : Nat) => opsA[d]![τ]!
  let kfe := fun (c : Nat) => e6 s!"kf{cl}_{c}"
  let lt := len3
  -- the vectors for files 5 and 4
  let mk := fun (U : Bool) => do
    let x0 : PV := { V := e6 ((if U then "U" else "L") ++ s!"6_{cl}"), h := e6 ((if U then "U" else "L") ++ s!"6_{cl}_ok"), N := KcN cl 16, c := 16 }
    let c5 := 16 - lt t5; let c4 := c5 - lt t4
    let x ← cutP cl U 6 [] c5 x0
    let x := stepP U 5 t5 [] 2 (KcE cl c5) (kfe c5) c5 x
    let x ← cutP cl U 5 [t5] c4 x
    return stepP U 4 t4 [t5] 2 (KcE cl c4) (kfe c4) c4 x
  let xU ← mk true; let xL ← mk false
  let by1 := 310
  let baseB := (ops 5 t5 * KcN cl (16 - lt t5) + ops 4 t4 * xU.N) * by1
  let c4 := 16 - lt t5 - lt t4
  let cAll := opsOf (m.A.toList.flatten) * 2 + 5 * m.A.size
  -- the checks for one `b`
  let mut group : List (Nat × Nat × Expr × (Expr → CommandElabM Expr)) := []
  let mut size := baseB
  let n := depth m.A.size; let n' := depth (cntL m 2)
  let flush := fun (g : List (Nat × Nat × Expr × (Expr → CommandElabM Expr))) => do
    if g.isEmpty then return
    let nam := s!"ck{cl}_{t5}_{t4}_{g.head!.1}_{g.head!.2.1}"
    let rec conj : List Expr → Expr
      | [] => c0 ``Bool.true | [a] => a | a :: l => mkApp2 (c0 ``anQ) a (conj l)
    let es := g.map (·.2.2.1)
    addT (c6 nam) (isTrue (conj es)) rflB
    let rec split (l : List (Nat × Nat × Expr × (Expr → CommandElabM Expr))) (h : Expr) : CommandElabM Unit := do
      match l with
      | [] => return
      | [(b, a, _, k)] => addI (c6 s!"bl{cl}_{t5}_{t4}_{b}_{a}") (← k h)
      | (b, a, e, k) :: l =>
        let r := conj (l.map (·.2.2.1))
        addI (c6 s!"bl{cl}_{t5}_{t4}_{b}_{a}") (← k (mkApp3 (c0 ``an1) e r h))
        split l (mkApp3 (c0 ``an2) e r h)
    split g (e6 nam)
    logT s!"block {nam}, {g.length} checks" t0
  for b in bs do
    let c3 := c4 - lt b
    let kf3 := kfe c3
    let mk3 := fun (U : Bool) (x : PV) => do
      let x ← cutP cl U 4 [t4, t5] c3 { x with c := c4 }
      return stepP U 3 b [t4, t5] 2 (KcE cl c3) kf3 c3 x
    let yU ← mk3 true xU; let yL ← mk3 false xL
    let sz3 := ops 3 b * yU.N * by1
    let mut first := true
    for a in List.range 13 do
      unless ok a b do continue
      let c2 := c3 - lt a
      let zU ← cutP cl true 3 [b, t4, t5] c2 yU
      let zU := stepP true 2 a [b, t4, t5] 2 (KcE cl c2) (kfe c2) c2 zU
      let zL ← cutP cl false 3 [b, t4, t5] c2 yL
      let zL := stepP false 2 a [b, t4, t5] 2 (KcE cl c2) (kfe c2) c2 zL
      let sz := (ops 2 a + cAll + (if yU.N == zU.N then 0 else mc.cnt[3]!)) * zU.N * by1
      if size + sz + (if first then sz3 else 0) > lim && size > baseB then
        flush group.reverse
        group := []; size := baseB; first := true
      size := size + sz + (if first then sz3 else 0)
      first := false
      let hg := e6 s!"hg{zU.N}"
      let e := mkApp2 (c0 ``andQ) (lit n) (mkApp3 (e6 "Ck") zL.V hg zU.V)
      let pf := fun (h : Expr) => apN ``Blk.ofQ [(`w, lit w), (`m, lit m.A.size), (`p, lit (cntL m 2)), (`n, lit n), (`n', lit n'),
        (`cK, lit c2), (`M, bigM m), (`s, lit m.sb), (`sa, lit m.sa), (`ua, lit m.ua), (`N, lit zU.N), (`UB, e6 "UM"), (`B, e6 "BM"),
        (`u, Uv), (`v, Lv m), (`At, e6 "At"), (`Nu, e6 "NU"), (`Nv, e6 "NL"), (`Ck, e6 "Ck"), (`VU, zU.V), (`VC, zL.V),
        (`pre, lnE [a, b, t4, t5]), (`K, KcE cl c2), (`Hg, hg)]
        [rflB, e6 "mallU", .proj ``And 1 (e6 "topU"), e6 "mallL", .proj ``And 1 (e6 "topL"), rfN (lit m.A.size), rfN (lit (cntL m 2)),
          e6 "aok", rflB, e6 "Ck_ok", kfe c2, zU.h, zL.h, rflB, e6 s!"hg{zU.N}_ok", h]
      group := (b, a, e, pf) :: group
  flush group.reverse
  logT s!"class {cl}, types {t5} {t4} done" t0

/-- All blocks together, and the relation before files 2, 1 and 0. -/
def addAll : CommandElabM Unit := do
  let m ← md; let mc ← mach
  let t0 ← IO.monoMsNow
  let env ← getEnv; let X ← tagRef.get
  let nats := fun (e : Expr) => e
  let _ := nats
  -- statement for one `cl d c b`: `fun a => Blk ...`
  let blkP := fun (cl d c b : Nat) (a : Expr) =>
    let pre := listE natT [a, lit b, lit c, lit d]
    mkAppN (c0 ``Blk) #[e6 "UM", e6 "BM", Uv, Lv m, natLam `t (mkApp4 (c0 ``P.get) lt2T (lit (depth m.A.size)) (e6 "At") (.bvar 0)),
      lit m.sb, lit m.ua, lit 6, lit m.A.size, pre, mkApp2 (c0 ``Kc) (lit cl) (mkApp2 (c0 ``Nat.sub) (lit 16) (mkApp (c0 ``ln) pre))]
  let le := fun (x y : Expr) => mkApp4 (mkConst ``LE.le [0]) natT (c0 ``instLENat) x y
  let lt := fun (x y : Expr) => mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) x y
  let hy := fun (cl d c b : Nat) (a : Expr) =>
    (isTrue (mkApp5 (c0 ``admB) (lit cl) a (lit b) (lit c) (lit d)), le (mkApp (c0 ``ln) (listE natT [a, lit b, lit c, lit d])) (lit 16))
  let imp := fun (cl d c b : Nat) (a : Expr) =>
    let x := (hy cl d c b a).1
    let y := (hy cl d c b (a.liftLooseBVars 0 1)).2
    Expr.forallE `h x (.forallE `h' y (blkP cl d c b (a.liftLooseBVars 0 2)) .default) .default
  -- `al{cl}_{d}_{c}` : all `b`, `a`
  for cl in List.range 7 do
    for d in List.range 13 do
      for c in List.range 13 do
        let ok := fun a b => admB cl a b c d && Nat.ble (ln [a, b, c, d]) 16
        let P2 := fun (b : Expr) (a : Expr) =>
          let pre := listE natT [a, b, lit c, lit d]
          Expr.forallE `h (isTrue (mkApp5 (c0 ``admB) (lit cl) a b (lit c) (lit d))) (.forallE `h' (le (mkApp (c0 ``ln) (pre.liftLooseBVars 0 1)) (lit 16))
            (mkAppN (c0 ``Blk) #[e6 "UM", e6 "BM", Uv, Lv m, natLam `t (mkApp4 (c0 ``P.get) lt2T (lit (depth m.A.size)) (e6 "At") (.bvar 0)),
              lit m.sb, lit m.ua, lit 6, lit m.A.size, pre.liftLooseBVars 0 2, mkApp2 (c0 ``Kc) (lit cl) (mkApp2 (c0 ``Nat.sub) (lit 16) (mkApp (c0 ``ln) (pre.liftLooseBVars 0 2)))]) .default) .default
        let Pb := fun (b : Expr) => Expr.forallE `a natT (.forallE `h (lt (.bvar 0) (lit 13)) (P2 (b.liftLooseBVars 0 2) (.bvar 1)) .default) .default
        let any := (List.range 13).any fun b => (List.range 13).any fun a => ok a b
        let pf ← if !any then pure (mkAppN (c0 ``vac169) #[lit cl, lit c, lit d, .lam `b natT (.lam `a natT
            (mkAppN (c0 ``Blk) #[e6 "UM", e6 "BM", Uv, Lv m, natLam `t (mkApp4 (c0 ``P.get) lt2T (lit (depth m.A.size)) (e6 "At") (.bvar 0)),
              lit m.sb, lit m.ua, lit 6, lit m.A.size, listE natT [.bvar 0, .bvar 1, lit c, lit d], mkApp2 (c0 ``Kc) (lit cl) (mkApp2 (c0 ``Nat.sub) (lit 16)
                (mkApp (c0 ``ln) (listE natT [.bvar 0, .bvar 1, lit c, lit d])))]) .default) .default, rflB])
          else do
            let lb ← (List.range 13).mapM fun b => do
              if (List.range 13).any (ok · b) then
                let l ← (List.range 13).mapM fun a => do
                  let A := lit a
                  if ok a b then
                    let nam := c6 s!"bl{cl}_{d}_{c}_{b}_{a}"
                    let (x, y) := hy cl d c b A
                    let p ← if KcN cl (16 - ln [a, b, c, d]) == 0 then
                        let P := blkP cl d c b A
                        pure (mkAppN (c0 ``Blk.nil) (P.getAppArgs ++ #[rfE (lT (lT natT)) (llE [])]))
                      else if env.contains (ren X nam) then pure (c0 nam) else throwError "block {ren X nam}"
                    pure (Expr.lam `h x (.lam `h' y p .default) .default)
                  else pure (mkAppN (c0 ``vac) #[lit cl, A, lit b, lit c, lit d, blkP cl d c b A, rfE (c0 ``Bool) (c0 ``Bool.false)])
                pure (mkAppN (c0 ``lt13) (#[natLam `a (imp cl d c b (.bvar 0))] ++ l.toArray))
              else pure (mkAppN (c0 ``vac13) #[lit cl, lit b, lit c, lit d, natLam `a (blkP cl d c b (.bvar 0)), rflB])
            pure (mkAppN (c0 ``lt13) (#[natLam `b (Pb (.bvar 0))] ++ lb.toArray))
        addT (c6 s!"al{cl}_{d}_{c}") (.forallE `b natT (.forallE `h (lt (.bvar 0) (lit 13)) (Pb (.bvar 1)) .default) .default) pf
  logT s!"blocks collected" t0
  -- the hypothesis of `blk_all`
  let some ci := env.find? ``blk_all | throwError "blk_all"
  let _ := ci
  let mc2 := mc.cnt[2]!
  let ab ← liftTermElabM do
    let renX := renE X
    -- instantiate `blk_all` and take the type of its hypothesis
    let f := mkAppN (c0 ``blk_all) #[e6 "UM", e6 "BM", Uv, Lv m, natLam `t (mkApp4 (c0 ``P.get) lt2T (lit (depth m.A.size)) (e6 "At") (.bvar 0)),
      lit m.sb, lit m.ua, lit mc2]
    let .forallE _ hT _ _ ← inferType (renX f) | throwError "type"
    -- cl, d, c, b
    let lt3E := fun (P : Expr) (l : Array Expr) => mkAppN (c0 ``lt7) (#[P] ++ l)
    let lt10E := fun (P : Expr) (l : Array Expr) => mkAppN (c0 ``lt13) (#[P] ++ l)
    let step := fun (t : Expr) => match t with | .forallE n a (.forallE _ _ b _) _ => (Expr.lam n a (b.lowerLooseBVars 1 1) .default) | _ => t
    let P3 := step hT
    let t3 ← (Array.range 7).mapM fun cl => do
      let P := step (P3.bindingBody!.instantiate1 (lit cl))
      let l ← (Array.range 13).mapM fun d => do
        let P := step (P.bindingBody!.instantiate1 (lit d))
        let l := (Array.range 13).map fun c => e6 s!"al{cl}_{d}_{c}"
        pure (lt10E P l)
      pure (lt10E P l)
    return (hT, lt3E P3 t3, f)
  addT (c6 "blks_h") ab.1 ab.2.1
  let all := mkApp ab.2.2 (e6 "blks_h")
  addI (c6 "blks") all
  logT "all blocks" t0
  -- exact states by the machine `UM`
  let HV ← HV7; let HD ← HVd7
  addI (c6 "ule0") (← apN ``ULe.baseC [(`c, cst (← tagRef.get)), (`K, lit KK), (`T, nmE "Tb8"), (`n, lit 10), (`U, e6 "U8"), (`sg, e6 "sg"), (`w, lit w),
    (`UB, e6 "UM")] [e6 "u8b"])
  let topU := Expr.lam `t natT (.lam `i natT (mul (.app (e6 "sg") (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)))
      (mkApp2 Uv (.bvar 1) (mkApp2 (c0 ``Nat.div) (.bvar 0) (lit 8)))) .default) .default
  for k in List.range 6 do
    let d := 7 - k
    let n := lit (depth mc.cnt[d]!); let n' := lit (depth mc.cnt[d+1]!)
    let hB := natLam `t (rfE (.forallE `τ natT lt2T .default) (mkApp2 (e6 "UM") (lit d) (.bvar 0)))
    let pf ← apN ``ULe.step [(`H, HV), (`UB, e6 "UM"), (`top, topU), (`k, lit k), (`m, lit mc.cnt[d]!), (`n, n), (`n', n), (`T, nmE s!"Tb{d}"),
      (`T', nmE s!"Tb{d+1}"), (`rows, rowsA d), (`rows', rowsB d)] [HD, e6 s!"ule{k}", tabWP d, hB]
    addT (c6 s!"ule{k+1}") (mkAppN (c0 ``ULe) #[HV, e6 "UM", topU, lit (k + 1), nmE s!"Tb{d}"]) pf
  logT "exact states" t0
  let n2 := lit (depth mc2); let n3 := lit (depth mc.cnt[3]!)
  let hm ← apN ``TabW.lt [(`n, n2), (`n', n2), (`d, lit 2), (`m, lit mc2), (`T, nmE "Tb2"), (`T', nmE "Tb3"), (`rows, rowsA 2), (`rows', rowsB 2)]
    [tabWP 2]
  let hu := Expr.lam `t natT (.lam `n natT (mkAppN (c0 ``dgT_zero) #[lit w, lit 10, e6 "U8", .bvar 1, .bvar 0]) .default) .default
  let AE := natLam `t (mkApp4 (c0 ``P.get) lt2T (lit (depth m.A.size)) (e6 "At") (.bvar 0))
  addI (c6 "rel6") (← apN ``Rel.of_blk [(`H, HV), (`UB, e6 "UM"), (`B, e6 "BM"), (`u, Uv), (`v, Lv m), (`A, AE), (`s, lit m.sb), (`sa, lit m.ua),
    (`k, lit 6), (`m, lit mc2), (`T, nmE "Tb2"), (`sg, e6 "sg")] [HD, e6 "ule6", hm, hu, e6 "blks"])
  -- files 1 and 0
  let one := natLam `t (listE pairT [mkApp4 (mkConst ``Prod.mk [0, 0]) natT natT (lit 1) (.bvar 0)])
  let relE := fun (k : Nat) (T A : Expr) (E E' : Nat) => mkAppN (c0 ``Rel) #[HV, e6 "BM", e6 "topF", lit k, T, A, lit E, lit E']
  let E6 := 2 ^ (6 * m.sb + m.ua)
  addT (c6 "rel6'") (relE 6 (nmE "Tb2") AE E6 1) (e6 "rel6")
  let H7 := mkApp2 (c0 ``hC) (cst (← tagRef.get)) (lit KK)
  let stp := fun (d k p g f E E' : Nat) (A : Expr) (h : String) => do
    let n := lit (depth mc.cnt[d]!); let n' := lit (depth mc.cnt[d+1]!)
    let q := natLam `t (mkApp3 (mkConst ``List.all [0]) natT (mkApp (c0 ``List.range) (lit 13)) (natLam `τ
      (mkAppN (c0 ``cmpL) #[lit p, lit g, lit f, mkApp2 (c0 ``flatA) A (mkAppN (c0 ``sel3) #[n, n, rowsA d, rowsB d, .bvar 1, .bvar 0]), mkApp3 (e6 "BM") (lit d) (.bvar 1) (.bvar 0)])))
    belowE6 s!"rc{d}" q mc.cnt[d]! 4
    let pf ← apN ``Rel.step7 [(`h, H7), (`B, e6 "BM"), (`top, e6 "topF"), (`k, lit k), (`k', lit (k + 1)), (`d, lit d), (`m, lit mc.cnt[d]!), (`n, n), (`n', n),
      (`p, lit p), (`g, lit g), (`f, lit f), (`E, lit E), (`E', lit E'), (`T, nmE s!"Tb{d}"), (`T', nmE s!"Tb{d+1}"), (`rows, rowsA d), (`rows', rowsB d), (`A, A)] [e6 h, rflB, rflB, tabWP d, e6 s!"rc{d}"]
    addT (c6 s!"rel{k+1}") (relE (k + 1) (nmE s!"Tb{d}") one (g * E) (E' * f)) pf
    logT s!"relation before file {d}" t0
  stp 1 6 (cntL m 2) 1 (2 ^ m.f1) E6 1 AE "rel6'"
  stp 0 7 (cntL m 1) (2 ^ m.sb) 1 E6 (2 ^ m.f1) one "rel7"
  let n8 := lit (depth m.top.size)
  addT (c6 "mach") (e6 "OK")
    (← apN ``Mach7.of [(`c, cst X), (`K, lit KK), (`sg, e6 "sg"), (`w, lit w), (`n, n8), (`V, e6 "L8"), (`B, e6 "BM"), (`E, lit (2 ^ m.sb * E6)), (`E', lit (2 ^ m.f1)),
      (`T, nmE "Tb0")] [e6 "rel8", rflB, rflB])
  logT "machine" t0

/-! ## Commands -/

/-- Machine of this module. -/
elab "r9c_tag " x:str : command => do tagRef.set x.getString; mdRef.set none
elab "r9c_mach" : command => addMach
elab "r9c_base" : command => do addBase; addSizes; addU8b
elab "r9c_stu " d:num : command => addStU d.getNat
elab "r9c_stl" : command => do for d in [7, 6, 5, 4, 3, 2] do addStL d
elab "r9c_ck" : command => addCk
elab "r9c_top6 " c:num : command => addTop6 c.getNat
/-- Blocks of one class and one type on file 5; at most `lim` MB for each declaration. -/
elab "r9c_blk " c:num t5:num lim:num : command => do
  for t4 in List.range 13 do addBlk c.getNat t5.getNat t4 (lim.getNat * 1000000)
elab "r9c_all" : command => addAll

end Chess.R7.W.C.CGen
