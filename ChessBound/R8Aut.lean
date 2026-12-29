import ChessBound.R7RunGen
import ChessBound.R8Wt
/-!
# Programs: the automaton of the patterns with the bit of the rank of `D`'s king, in blocks

As `auto` of `R7PatGen` with blocks of four states, so that the state `2 j + b` stands in the slot `(2 j + b) % 8` of the block `(2 j + b) / 8`.
Only the states that are reached from the first file are evaluated. Nothing here is trusted.
-/

namespace Chess.R7.V.Gen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen Chess.R7.Gen

/-- A file: the automaton of the patterns, its blocks, and with the bits: rows of the mixture, blocks, needed rows. -/
structure AF8 where
  A : Au
  mx : List (List (Nat × Nat)) := []
  rows : List Nat := []
  bs : Array Bk := #[]
  /-- states before the file, inner states -/
  D : List Nat := []
  T : List Nat := []
  deriving Inhabited

/-- The automaton with the cut `c ≥ 1`, blocks of `W` states. -/
def autoW (W : Nat) (P : List (Nat × DC.Pat)) (K : Sq) (c : Nat) : Array Au := Id.run do
  let ps := P.toArray.map fun x => (x.1, (List.range 8).map fun f => (List.range 8).map fun r => codeQ K x.2 f r)
  let R := (Array.range 9).map fun f => uniq (ps.toList.map fun p => p.2.drop f)
  let L := (Array.range 9).map fun f => uniq (ps.toList.map fun p => p.2.take f)
  let mut out : Array Au := Array.replicate 8 default
  for f in List.range 8 do
    if f ≥ c then
      let st := R[f]!
      let nx := st.map fun x => idx R[f+1]! (x.drop 1)
      out := out.set! f { cd := st.toList.map (·.headD []), inn := (List.range st.size).map fun j => [j], out := nx.toList.map some, mx := [] }
  let mut parts : Array (Array (List (Nat × List Nat))) := Array.replicate 9 #[]
  for f in List.range c do
    let ch := L[f]!.map fun x => (List.range L[f+1]!.size).filter fun s => (L[f+1]![s]!).take f == x
    let mut bl : Array (List (Nat × List Nat)) := #[]
    for i in List.range ch.size do
      let mut l := ch[i]!
      while !l.isEmpty do
        let x := l.take W
        l := l.drop W
        match bl.findIdx? fun b => b.length < W && (b.map (·.2.length)).sum + x.length ≤ W with
        | some b => bl := bl.modify b (· ++ [(i, x)])
        | none => bl := bl.push [(i, x)]
    let mut pr : Array (List (Nat × List Nat)) := Array.replicate ch.size []
    for b in List.range bl.size do
      for (y, i) in bl[b]!.zipIdx do
        pr := pr.modify y.1 (· ++ [(W * b + i, y.2)])
    parts := parts.set! f pr
  for f in List.range c do
    let n := L[f+1]!.size
    let all := parts[f]!.toList.flatten
    let N := all.foldl (fun m x => max m (x.1 + 1)) 0
    let inn := (List.range N).map fun j => (all.lookup j).getD []
    let (outs, mx) : Array Nat × List (List (Nat × Nat)) :=
      if f + 1 == c then
        (Array.range n, (List.range n).map fun s =>
          ps.foldl (fun (l : List (Nat × Nat)) p => if p.2.take c == L[c]![s]! then
              let j := idx R[c]! (p.2.drop c)
              if l.any (·.2 == j) then l.map fun y => if y.2 == j then (y.1 + p.1, j) else y else l ++ [(p.1, j)]
            else l) [])
      else
        let q := parts[f+1]!
        if q.all (·.length == 1) then (q.map fun l => (l.headD (0, [])).1, [])
        else (Array.range n, q.toList.map fun l => l.map fun y => (1, y.1))
    out := out.set! f { cd := (L[f+1]!.toList.map fun x => (x.drop f).headD []), inn, out := outs.toList.map some, mx }
  return out

/-- The first states. -/
def firstJ (au : Array Au) : List Nat := (List.range au[0]!.inn.length).filter fun j => !(au[0]!.inn.getD j []).isEmpty

/-- States that are reached, blocks. `fl` are the files with the bits (any weights). -/
def blocks8 (au : Array Au) (fl : Nat → Fr) : Option (Array AF8) := Id.run do
  let mut D : List Nat := (firstJ au).map (2 * ·)
  let mut out : Array AF8 := #[]
  for f in List.range 8 do
    let fr := fl f
    let clo := fun (T0 : List Nat) => fr.cs.foldl (fun T c => (T ++ T.flatMap fun s => (c.tm s).map Tm.j).eraseDups) T0
    let nb := (D.foldl (fun m j => max m (j + 1)) 0 + 7) / 8
    let mut bs : Array Bk := #[]
    let mut rows : List Nat := []
    for b in List.range nb do
      let Lo := (List.range 8).map fun i => if D.contains (8 * b + i) then some (8 * b + i) else none
      let T0 := ((Lo.filterMap id).flatMap fun j => fr.inn.getD j []).eraseDups
      let T := clo (clo T0)
      let src := (T.filterMap fun s => fr.out.getD s none).eraseDups
      if src.length > 8 then return none
      rows := (rows ++ src).eraseDups
      bs := bs.push { Lo, T, src }
    out := out.push { A := au[f]!, mx := fr.mx, rows, bs, D, T := (bs.toList.flatMap (·.T)).eraseDups }
    D := if fr.mx.isEmpty then rows else (rows.flatMap fun s => (fr.mx.getD s []).map (·.2)).eraseDups
    unless fr.mx.isEmpty do
      for b in List.range ((fr.mx.length + 7) / 8) do
        if (((rows.filter (· / 8 == b)).flatMap fun j => (fr.mx.getD j []).map (·.2 / 8)).eraseDups).length > 8 then return none
  return some out

def cost8 (a : Array AF8) : Nat := a.foldl (fun s x => s + (x.bs.toList.map fun b => b.T.length).sum) 0
def nblk8 (a : Array AF8) : Nat := a.foldl (fun s x => s + x.bs.size) 0

/-- `(cut, blocks)` with the least number of inner states; the kings of `M` do not change the states, so `F R` is far away. -/
def best8 (DK df dr : Nat) : Option (Nat × Array AF8) := Id.run do
  let P := patL DK df dr
  let mut best : Option (Nat × Array AF8) := none
  for i in List.range 7 do
    let au := autoW 4 P (sqK df dr) (i + 1)
    if let some b := blocks8 au fun f => fileQV (cE DK df dr) (Vx DK df dr) DK 100 100 df dr f au[f]! then
      match best with
      | none => best := some (i + 1, b)
      | some x => if cost8 b + 2 * nblk8 b < cost8 x.2 + 2 * nblk8 x.2 then best := some (i + 1, b)
  return best

end Chess.R7.V.Gen
