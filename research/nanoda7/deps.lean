import Lean
/-! `deps OUT IMPORT.. -- ROOT..` : all theorems of the project and of Lean's library that the roots reach (through types and values), in an order in which
every theorem comes after those that it uses, directly or through definitions. A root `M:X`: every theorem of module `X` (a name may end in `*`).
Output, tab separated: module, name, nodes of the proof, bytes of its large numbers. -/
open Lean

structure Ac where
  seen : Std.HashSet USize := {}
  cs : NameHashSet := {}
  nodes : Nat := 0
  bytes : Nat := 0
deriving Inhabited

unsafe def visitImpl (e0 : Expr) (a : Ac) : Ac := Id.run do
  let mut a := a
  let mut st := #[e0]
  while !st.isEmpty do
    let e := st.back!; st := st.pop
    let p := ptrAddrUnsafe e
    if a.seen.contains p then continue
    a := { a with seen := a.seen.insert p, nodes := a.nodes + 1 }
    match e with
    | .const c _ => a := { a with cs := a.cs.insert c }
    | .app f x => st := (st.push f).push x
    | .lam _ t b _ | .forallE _ t b _ => st := (st.push t).push b
    | .letE _ t v b _ => st := ((st.push t).push v).push b
    | .mdata _ b => st := st.push b
    | .proj s _ b => a := { a with cs := a.cs.insert s }; st := st.push b
    | .lit (.natVal n) => if n ≥ 2 ^ 64 then a := { a with bytes := a.bytes + n.log2 / 8 }
    | _ => pure ()
  return a
@[implemented_by visitImpl] opaque visit (e : Expr) (a : Ac) : Ac

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let out := args.head!
  let (imps, roots) := args.tail!.span (· != "--")
  let env ← importModules (imps.toArray.map fun m => { module := m.toName }) {}
  let nm := env.header.moduleNames
  let mut rs : Array Name := #[]
  for r in roots.tail do
    if r.startsWith "M:" then
      let p := (r.drop 2).toString
      let ok := fun (m : Name) => if p.endsWith "*" then m.toString.startsWith (p.dropEnd 1).toString else m.toString == p
      for i in [0:nm.size] do
        if ok nm[i]! then
          for c in env.header.moduleData[i]!.constNames do
            if let some (.thmInfo _) := env.find? c then rs := rs.push c
    else
      unless env.contains r.toName do throw (.userError s!"no {r}")
      rs := rs.push r.toName
  let h ← IO.FS.Handle.mk out .write
  let mut state : Std.HashMap Name Bool := {}   -- false: open, true: done
  let mut nd := 0; let mut nt := 0
  let mut ax : Array Name := #[]
  let mut info : Std.HashMap Name (Nat × Nat) := {}
  let mut st : Array (Name × Bool) := rs.reverse.map (·, false)
  while !st.isEmpty do
    let (c, fin) := st.back!; st := st.pop
    let some ci := env.find? c | throw (.userError s!"unknown {c}")
    if fin then
      state := state.insert c true
      if let .thmInfo _ := ci then
        let m := match env.getModuleIdxFor? c with | some i => nm[i]! | none => .anonymous
        let (a, b) := info.getD c (0, 0)
        info := info.erase c
        nt := nt + 1
        h.putStr s!"{m}\t{c.toString (escape := false)}\t{a}\t{b}\n"
      continue
    if state.contains c then continue
    state := state.insert c false
    nd := nd + 1
    let mut a := visit ci.type {}
    if let some v := ci.value? (allowOpaque := true) then a := visit v a
    let mut l := a.cs.toArray
    match ci with
    | .thmInfo _ => info := info.insert c (a.nodes, a.bytes)
    | .axiomInfo _ => ax := ax.push c
    | .inductInfo i => l := l ++ i.ctors.toArray ++ i.all.toArray
    | .ctorInfo i => l := l.push i.induct
    | .recInfo i =>
      l := l ++ i.all.toArray
      for r in i.rules do l := (visit r.rhs { cs := l.foldl (·.insert ·) {} }).cs.toArray
    | _ => pure ()
    st := st.push (c, true)
    for d in l do unless state.contains d do st := st.push (d, false)
  IO.println s!"constants {nd}, theorems {nt}, axioms {ax}"
