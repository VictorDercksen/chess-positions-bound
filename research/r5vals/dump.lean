import ChessBound.R5Gen
import ChessBound.R5Total
open Chess.R5 Chess.R5.Gen Lean Elab Command
def dir := "/home/claude/r3/tracks/lean5/vals/"
def cS : Cell → String
  | .fr e o p => s!"0 0 {e} {o} 0 {if p then 1 else 0}"
  | .rr t e o w p => s!"1 {t} {e} {o} {w} {if p then 1 else 0}"
  | .rs t e o w => s!"2 {t} {e} {o} {w} 1"
  | .ll t e o w p => s!"3 {t} {e} {o} {w} {if p then 1 else 0}"
  | .ls t e o w => s!"4 {t} {e} {o} {w} 1"
  | .dk => "5 0 0 0 0 0" | .dr t => s!"6 {t} 0 0 0 0" | .dl t => s!"7 {t} 0 0 0 0" | .mk => "8 0 0 0 0 0"
run_cmd do
  let m ← mach
  for d in List.range 8 do
    let rows := (Array.range m.cnt[d]!).map (rowOf m d)
    let ls := rows.map fun r => s!"{r.r};" ++ ";".intercalate ((r.N ++ r.X.flatten).map fun l => " ".intercalate (l.map fun y => s!"{y.1} {y.2}"))
    IO.FS.writeFile (dir ++ s!"rows{d}.txt") ("\n".intercalate ls.toList)
    IO.FS.writeFile (dir ++ s!"xl{d}.txt") (" ".intercalate (rows[0]!.X.map fun l => toString l.length))
  IO.FS.writeFile (dir ++ "top.txt") ("\n".intercalate (m.top.map toString).toList)
  let mut out := #[]
  for F in List.range 8 do for R in List.range 8 do
    for df in [100, 0, 1, 2, 3] do for dr in List.range (if df = 100 then 1 else 8) do
      if adjK F R df dr then continue
      if df < 100 then out := out.push s!"E {F} {R} {df} {dr} {Ew F R df dr}"
      for d in List.range 8 do
        if df < 100 && d > df + 2 then continue
        let (kg, cs) := fileAt F R df dr d
        out := out.push s!"F {F} {R} {df} {dr} {d} {if kg then 1 else 0} {Nat.log2 (fileGr kg cs) + 1};{";".intercalate (cs.map cS)}"
  IO.FS.writeFile (dir ++ "cells.txt") ("\n".intercalate out.toList)
