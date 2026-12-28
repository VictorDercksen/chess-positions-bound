import ChessBound.R6Gen
/-!
# Programs that write the certificate

Files 6 and 7 are packed (`U6_cl`, `L6_cl`); a block has fixed types on files 3 to 5 and all types on file 2.
-/

namespace Chess.R6
open Count R5 in
theorem Pk.eqV {w m n : Nat} {V V' : P Nat n} {f : Nat → List Nat → Nat → Nat} {pre : List Nat} {K : List (List Nat)}
    (h : Pk w m V f pre K) (e : V = V') : Pk w m V' f pre K := e ▸ h
end Chess.R6

namespace Chess.R6.Gen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R5.Gen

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
  let nam := s!"{if U then "StU" else "StL"}{d}_{τ}"
  { x with V := .app (e6 nam) x.V,
    h := mkAppN (e6 (nam ++ "_ok")) #[x.V, lnE pre, K, lit q, lit cK, lit x.N, kf, x.h, rflB] }

/-- Packed values of the files 6 and 7 for class `cl`. -/
partial def addTop6 (cl : Nat) : CommandElabM Unit := do
  let m ← md; let mc ← mach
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
      let l := if U then selN (rowOf mc d i) τ else m.fn[d]![i]![τ]!
      let s := l.foldl (fun s y => s + y.1 * V[y.2]!) 0
      if U then s else (s >>> m.sb) &&& msk
    let mut v7 : Array (Array Nat) := Array.replicate 10 #[]
    for b in List.range 10 do if Ks.any (fun κ => κ.getD 1 0 == b) then v7 := v7.set! b (stp 7 b v8)
    let vs := Ks.map fun κ => stp 6 (κ.getD 0 0) v7[κ.getD 1 0]!
    let V := (Array.range (cnt 6)).map fun i => (vs.foldl (fun (s : Nat × Nat) v => (s.1 + v[i]! <<< s.2, s.2 + w * 31)) (0, 0)).1
    let nam := s!"{if U then "U" else "L"}6_{cl}"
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
  let ok := fun (a b : Nat) => admB cl a b t4 t5 && Nat.ble (ln [a, b, t4, t5]) 16
  let bs := (List.range 10).filter fun b => (List.range 10).any fun a => ok a b
  if bs.isEmpty then return
  let ops := fun (d τ : Nat) => (Array.range mc.cnt[d]!).foldl (fun s i => s + opsOf (selN (rowOf mc d i) τ)) 0
  let kfe := fun (c : Nat) => e6 s!"kf{cl}_{c}"
  let lt := lenT
  -- the vectors for files 5 and 4
  let mk := fun (U : Bool) => do
    let x0 : PV := { V := e6 s!"{if U then "U" else "L"}6_{cl}", h := e6 s!"{if U then "U" else "L"}6_{cl}_ok", N := KcN cl 16, c := 16 }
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
    let nam := s!"ck{cl}{t5}{t4}_{g.head!.1}{g.head!.2.1}"
    let rec conj : List Expr → Expr
      | [] => c0 ``Bool.true | [a] => a | a :: l => mkApp2 (c0 ``anQ) a (conj l)
    let es := g.map (·.2.2.1)
    addT (c6 nam) (isTrue (conj es)) rflB
    let rec split (l : List (Nat × Nat × Expr × (Expr → CommandElabM Expr))) (h : Expr) : CommandElabM Unit := do
      match l with
      | [] => return
      | [(b, a, _, k)] => addI (c6 s!"bl{cl}{t5}{t4}{b}{a}") (← k h)
      | (b, a, e, k) :: l =>
        let r := conj (l.map (·.2.2.1))
        addI (c6 s!"bl{cl}{t5}{t4}{b}{a}") (← k (mkApp3 (c0 ``an1) e r h))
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
    for a in List.range 10 do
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

elab "r6_top6 " c:num : command => addTop6 c.getNat
/-- Blocks of one class and one type on file 5. -/
elab "r6_blk " c:num t5:num lim:num : command => do
  for t4 in List.range 10 do addBlk c.getNat t5.getNat t4 (lim.getNat * 1000000)

end Chess.R6.Gen
