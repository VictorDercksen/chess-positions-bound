import KEval
/-! Timing of one king square; parameters from the environment: `KR` rank, `KF` file, `KCAP`, `KB`
digit width, `KN` states per theorem. -/

namespace Chess.KP
def rayCells (r i : Nat) : Nat := b2n (decide (r + i ≤ 7)) + 1 + b2n (decide (i ≤ r))
def dSide (r n : Nat) : Nat := (List.range n).foldl (fun s i => s + rayCells r (i + 1)) (knT r n)
end Chess.KP

open Lean Elab Command Meta Chess Chess.KP

set_option maxRecDepth 1000000
set_option Elab.async false
set_option exponentiation.threshold 100000000

def envN (s : String) (d : Nat) : IO Nat := do return ((← IO.getEnv s).bind (·.toNat?)).getD d
def nl (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)

def thm (nm : String) (t : CommandElabM Term) : CommandElabM Syntax := do
  let id := mkIdent (.mkSimple nm)
  let t ← t
  `(command| theorem $id : $t = true := by decide +kernel)

run_cmd do
  let r ← envN "KR" 3; let f ← envN "KF" 3; let cap ← envN "KCAP" 5; let B ← envN "KB" 104
  let kn ← envN "KN" 8
  let A := if cap == 4 then kA4 else kA5
  let g := 7 - f
  let RL := dSide r f + 8; let RR := dSide r g + 1; let RP := RL + RR - 1
  IO.println s!"rank {r} file {f} cap {cap} B {B} D-digits left {RL} right {RR} product {RP}"
  let t00 ← IO.monoMsNow
  let mut tot := 0
  -- one part: files from the edge to the king
  let part (nm : String) (R n : Nat) (king : Bool) (V0 : Vec) : CommandElabM (Vec × Nat) := do
    let L : Lay := ⟨B, R⟩
    let mut tot := 0
    let ms := masksOf L
    let mn := Name.mkSimple (nm ++ "M")
    addLit mn ms
    tot := tot + (← timed s!"{nm} masks" (thm (nm ++ "Mok") `(eqNN (masksOf ⟨$(nl B), $(nl R)⟩) $(mkIdent mn))))
    let mut V := V0
    let mut vn := Name.mkSimple (nm ++ "V0")
    addLit vn V
    for j in List.range (n + (if king then 1 else 0)) do
      let i := n - j
      let T := (if j < n then fileT B r n i else kingT B r).map Chess.KP.split
      let tn := Name.mkSimple s!"{nm}T{j}"
      addLit tn T
      let P := plan A j
      let pn := Name.mkSimple s!"{nm}P{j}"
      addLit pn P
      let nρ := if j < n then (rays r n (i + 1)).length else 1
      let t0 ← IO.monoMsNow
      let V' := stepR L ms nρ T P V
      let sz := V'.foldl (fun s x => x.foldl (fun s y => y.foldl (fun s p => s + Nat.log2 p / 8) s) s) 0
      IO.println s!"{nm} step {j}: states {V'.length} x rays {T.length} x 2, compiled {(← IO.monoMsNow) - t0} ms, literals {sz / 1000} kB"
      let vn' := Name.mkSimple s!"{nm}V{j+1}"
      let kn := if T.length ≥ 4 && j ≥ 2 then 1 else kn
      addLit vn' V'
      for c in List.range ((V'.length + kn - 1) / kn) do
        tot := tot + (← timed s!"{nm} step {j} part {c}" (thm s!"{nm}S{j}_{c}"
          `(chkStep ⟨$(nl B), $(nl R)⟩ $(mkIdent mn) $(nl nρ) $(mkIdent tn) $(mkIdent pn)
            $(mkIdent vn) $(mkIdent vn') $(nl (c * kn)) $(nl kn))))
      V := V'; vn := vn'
    return (V, tot)
  let (VL, t1) ← part "L" RL f true (if f = 0 then [[[2 ^ 18, 0]]] else [[[1, 0]]])
  let (VR, t2) ← part "R" RR g false [[[1, 0]]]
  IO.println s!"left {t1} ms, right {t2} ms"
  tot := t1 + t2
  -- joining
  let LL : Lay := ⟨B, RL⟩; let LR : Lay := ⟨B, RR⟩; let L2 : Lay := ⟨B, RP⟩
  let U := convU LL L2 VL
  addLit `U U
  tot := tot + (← timed "left part, product layout" (thm "Uok"
    `(eqNN (convU ⟨$(nl B), $(nl RL)⟩ ⟨$(nl B), $(nl RP)⟩ $(mkIdent (.mkSimple s!"LV{f+1}"))) $(mkIdent `U))))
  let ps := (List.range (A.cap + 2)).map (pairs A (f + 1))
  addLit `PS ps
  let An := mkIdent (if cap == 4 then ``kA4 else ``kA5)
  let tp ← timed "table: pairs (shared)" (thm "PSok"
    `(decide ((List.range $(nl (cap + 2))).map (pairs $An $(nl (f + 1))) = $(mkIdent `PS))))
  let t0 ← IO.monoMsNow
  let cc := (List.range (A.cap + 2)).map (Chess.KP.ccTab RP)
  IO.println s!"cc table compiled {(← IO.monoMsNow) - t0} ms"
  addLit `CC cc
  let dsum (p : Nat) : Nat := Id.run do
    let mut q := p; let mut m := 0
    while q != 0 do
      let mut z := q % 2 ^ (B * 4096); q := q >>> (B * 4096)
      while z != 0 do m := m + z % 2 ^ B; z := z >>> B
    return m
  let sU := U.map fun s => s.map dsum
  let sW := VR.map fun s => (s.getD 0 []).map dsum
  let mut total := 0
  let mut mx := 0
  let kp ← envN "KP" 20
  for v in List.range (A.cap + 2) do
    let pv := ps.getD v []
    mx := max mx (joinV sU sW pv)
    for c in List.range ((pv.length + kp - 1) / kp) do
      let pc := (pv.drop (c * kp)).take kp
      let val := value L2 (joinR LR L2 U VR pc) (cc.getD v [])
      total := total + val
      tot := tot + (← timed s!"join v={v} part {c} ({pc.length} x 2 products)" (thm s!"J{v}_{c}"
        `(Nat.beq (value ⟨$(nl B), $(nl RP)⟩ (joinR ⟨$(nl B), $(nl RR)⟩ ⟨$(nl B), $(nl RP)⟩ $(mkIdent `U)
          $(mkIdent (.mkSimple s!"RV{g}"))
          (List.take $(nl kp) (List.drop $(nl (c * kp)) (List.getD $(mkIdent `PS) $(nl v) []))))
          (List.getD $(mkIdent `CC) $(nl v) [])) $(nl val))))
  IO.println s!"total {total}\nlargest digit sum of a joined polynomial: {Nat.log2 mx + 1} bits, digit width {B}"
  IO.println s!"KERNEL TIME for the square: {tot} ms; shared pair table {tp} ms; wall {(← IO.monoMsNow) - t00} ms; peak {(← rssKB "VmHWM") / 1000} MB"
