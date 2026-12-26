import KSum
open Chess Chess.KP
def dmax (V : Vec) (L : Lay) : Nat := (V.map fun x => (x.map fun y => (y.map fun p =>
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, m => m | n+1, p, m => go n (p >>> L.B) (max m (Nat.log2 (p % 2^L.B)))
  go (729 * L.R) p 0).foldl max 0).foldl max 0).foldl max 0
def side (A : KAut) (L : Lay) (r n : Nat) : Vec := Id.run do
  let ms := masksOf L
  let mut V : Vec := [[[1, 0]]]
  for j in List.range n do
    let i := n - j
    V := stepV L ms (fileT L.B r n i) (plan A j) V
  return V
def square (A : KAut) (r f : Nat) (cc : List (List (List (List (List Nat))))) (RP : Nat) (B B2 : Nat) : List Nat := Id.run do
  let L : Lay := ⟨B, 26⟩
  let R := side A L r (7 - f)
  let L0 := side A L r f
  -- a side without files has weight 2^18
  let L0 := if f = 0 then [[[2^18, 0]]] else L0
  let Lk := stepV L (masksOf L) (kingT L.B r) (plan A f) L0
  let L2 : Lay := ⟨B2, RP⟩
  let U := Lk.map fun s => (s.getD 0 []).map (conv L L2)
  let W := R.map fun s => (s.getD 0 []).map (conv L L2)
  return (List.range (A.cap + 2)).map fun v => value L2 (joinV U W (pairs A (f + 1) v)) (cc.getD v [])

def rankB : List Nat := [144307124368424037964262230477709427566947807901339615232,
  96555724916053482149743411477361104813164257968956776704,
  72884947307556638422479529466274147334183394676930922658,
  70128650774575476366902772416031892302027317543243596430,
  70431215087807528518292441893135107903249489238394141294,
  73813394590238082511259327960613645789535265808220070306,
  89153037626779467050895316611967961770542206164349676800,
  134044340034566728968053858095683636607688062966050062336]
def main (args : List String) : IO Unit := do
  let rs := (args.getD 0 "0").toNat!
  let A := if args.getD 1 "5" == "4" then kA4 else kA5
  let fs := (args.getD 2 "0123").toList.map fun c => c.toNat - 48
  let RP := 40
  let t0 ← IO.monoMsNow
  let cc := (List.range (A.cap + 2)).map (ccTab RP)
  let mut tot0 := 0; let mut totK := 0
  for f in fs do
    let l := square A rs f cc RP 112 144
    let l0 := if args.getD 3 "" == "nok" then
      square A rs f ((List.range (A.cap + 2)).map fun _ => cc.headD []) RP 112 144 else []
    IO.println s!"r {rs} f {f} K {l.foldl (·+·) 0} noK {l0.foldl (·+·) 0} t {(← IO.monoMsNow) - t0} ms"
    tot0 := tot0 + l0.foldl (·+·) 0; totK := totK + l.foldl (·+·) 0
  IO.println s!"rank {rs} noK {2*tot0} expected {rankB.getD rs 0} equal {2*tot0 == rankB.getD rs 0} K {2*totK}"
