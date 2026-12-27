/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
import Lean
import Std.Data.HashMap.Basic

/-!
ModExport: modular variant of the toolchain's LeanExport/Basic.lean (format 3.1.0). Changes against the original:
1. A theorem that is not selected is written as an axiom with the same name, level parameters and type; its proof is not visited.
2. Expressions are numbered through a table on (constructor, numbers of the parts) plus a table on addresses, large literals
   are hashed modulo 2^61-1. The numbering is the one of the original: binder names and binder infos do not distinguish expressions
   (names of binders can be written once more often or in another order; compare.py checks equality up to numbering).
3. The names of the axioms written go to a file.
Nothing here is trusted: ledger.py reads the written bytes.
-/
open Lean
open Std (HashMap)

def Lean.BinderInfo.toJson : BinderInfo → Json
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def Lean.ReducibilityHints.toJson : ReducibilityHints → Json
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => .mkObj [("regular", n.toNat)]

def Lean.QuotKind.toJson : QuotKind → Json
  | type => "type"
  | ctor => "ctor"
  | lift => "lift"
  | ind => "ind"

def Lean.DefinitionSafety.toJson : DefinitionSafety → Json
  | «unsafe» => "unsafe"
  | safe => "safe"
  | «partial» => "partial"

def Lean.KVMap.toJson (kvs: Lean.KVMap) : Json :=
  .mkObj <| kvs.entries.map (fun (k, v) => (k.toString, reprStr v))

namespace LeanExport

structure Context where
  env : Environment

inductive EKey where
  | bvar (i : Nat) | sort (l : Level) | const (n : Name) (us : List Level) | app (f a : Nat)
  | lam (t b : Nat) | pi (t b : Nat) | letE (t v b : Nat) | proj (s : Name) (i e : Nat) | nat (n : Nat) | str (s : String)
deriving BEq

instance : Hashable EKey where
  hash
    | .bvar i => mixHash 3 (hash i)
    | .sort l => mixHash 5 (hash l)
    | .const n us => mixHash 7 (mixHash (hash n) (hash us))
    | .app f a => mixHash 11 (mixHash (hash f) (hash a))
    | .lam t b => mixHash 13 (mixHash (hash t) (hash b))
    | .pi t b => mixHash 17 (mixHash (hash t) (hash b))
    | .letE t v b => mixHash 19 (mixHash (hash t) (mixHash (hash v) (hash b)))
    | .proj s i e => mixHash 23 (mixHash (hash s) (mixHash (hash i) (hash e)))
    | .nat n => mixHash 29 (UInt64.ofNat (n % 2305843009213693951))
    | .str s => mixHash 31 (hash s)

structure State where
  visitedNames : HashMap Name Nat := HashMap.emptyWithCapacity 200000 |>.insert .anonymous 0
  visitedLevels : HashMap Level Nat := HashMap.emptyWithCapacity 1000 |>.insert .zero 0
  visitedPtrs : HashMap USize Nat := HashMap.emptyWithCapacity 1000000
  visitedExprs : HashMap EKey Nat := HashMap.emptyWithCapacity 1000000
  full : Name → Bool := fun _ => true
  axioms : Array Name := #[]
  thms : Array Name := #[]
  visitedConstants : NameHashSet := {}
  exportUnsafe : Bool := false
  ignoreMissing : Bool := false
  /-- Maps the name of an inductive type to a list of names of corresponding recursors.
  This is used to facilitate exporting of related inductives, constructors, and recursors as a unit. -/
  recursorMap : NameMap NameSet := {}

abbrev M := ReaderT Context <| StateT State IO

def M.run (env : Environment) (act : M α) : IO α :=
  StateT.run' (s := {}) do
    ReaderT.run (r := { env }) do
      act

/--
Initialize the exporter state from an environment and cli options.
The `recursorMap` maps each inductive declaration's name to the list
of relevant recursors, which is used to ensure that for any inductive
declaration, the inductives, constructors, and recursors are exported
together in that order.
-/
def initState (env : Environment) (cliOptions : List String := []) : M Unit := do
  let mut recursorMap : NameMap NameSet := {}
  for (_, constInfo) in env.constants do
    if let .recInfo recVal := constInfo then
      for indName in recVal.all do
        recursorMap := recursorMap.alter indName <|
          fun
          | none => some <| NameSet.empty.insert recVal.name
          | some recNames => some <| recNames.insert recVal.name
  modify fun st => { st with
    exportUnsafe  := cliOptions.any (· == "--export-unsafe")
    ignoreMissing := cliOptions.any (· == "--ignore-missing")
    recursorMap
  }

/--
For a given primitive (name, level, expr) to be exported:
IFF it's been seen before, return its index within the export file
IFF it has not been seen before, add it to the cache, print it into the export, and return its cache index.
-/
@[inline]
def getIdx [Hashable α] [BEq α] (x : α) (namespaced: String) (getM : State → HashMap α Nat) (setM : State → HashMap α Nat → State) (rec : M Json) : M Nat := do
  let m ← getM <$> get
  if let some idx := m[x]? then
    return idx
  let s ← rec
  let m ← getM <$> get
  let idx := m.size
  IO.println (s.setObjVal! namespaced idx).compress
  modify fun st => setM st ((getM st).insert x idx)
  return idx

def dumpName (n : Name) : M Nat := getIdx n "in" (·.visitedNames) ({ · with visitedNames := · }) do
  match n with
  | .anonymous => unreachable!
  | .str n s =>
    return .mkObj [
      ("str", .mkObj [
        ("pre", ← dumpName n),
        ("str", s)
      ])
    ]
  | .num n i =>
    return .mkObj [
      ("num", .mkObj [
        ("pre", ← dumpName n),
        ("i", i)
      ])
    ]

def dumpLevel (l : Level) : M Nat := getIdx l "il" (·.visitedLevels) ({ · with visitedLevels := · }) do
  match l with
  | .zero | .mvar _ => unreachable!
  | .succ l => return .mkObj [("succ", ← dumpLevel l)]
  | .max l1 l2 => return .mkObj [("max", Json.arr #[← dumpLevel l1, ← dumpLevel l2])]
  | .imax l1 l2 => return .mkObj [("imax", Json.arr #[← dumpLevel l1, ← dumpLevel l2])]
  | .param n => return .mkObj [("param", ← dumpName n)]

def dumpUparams (uparams : List Name) : M Json := do
  let nameIdxs ← uparams.mapM dumpName
  let _ ← (uparams.map (Level.param)).mapM dumpLevel
  pure nameIdxs.toJson

def dumpNames (uparams : List Name) : M Json := do
  let nameIdxs ← uparams.mapM dumpName
  return nameIdxs.toJson

unsafe def addrImpl (e : Expr) : USize := ptrAddrUnsafe e
/-- Address of an expression; all expressions here live in the mapped .olean files and do not move. -/
@[implemented_by addrImpl] opaque addr (e : Expr) : USize

/-- The powers `10 ^ (18 * 2 ^ k)` up to the first one above `n`. -/
partial def pows (n : Nat) (p : Nat) (a : Array Nat) : Array Nat := if p > n then a else pows n (p * p) (a.push p)
/-- `n < 10 ^ (18 * 2 ^ k)` with exactly `18 * 2 ^ k` digits, appended to `s`. -/
def digits (ps : Array Nat) : Nat → Nat → String → String
  | 0, n, s => let t := toString n; (18 - t.length).fold (fun _ _ s => s.push '0') s ++ t
  | k + 1, n, s => let p := ps[k]!; digits ps k (n % p) (digits ps k (n / p) s)
/-- Decimal text in subquadratic time (`Nat.repr` divides by 10 once for each digit). -/
def natStr (n : Nat) : String :=
  if n < 10 ^ 18 then toString n else
    let ps := pows n (10 ^ 18) #[]
    let s := digits ps ps.size n ""
    (s.dropWhile (· == '0')).toString

@[inline] def natLine (i : Nat) (idx : Nat) : String := "{\"ie\":" ++ toString idx ++ ",\"natVal\":\"" ++ natStr i ++ "\"}"

mutual

partial def dumpExprAux (e : Expr) : M Nat := do
  let p := addr e
  if let some i := (← get).visitedPtrs[p]? then return i
  let put (k : EKey) (j : Unit → M Json) : M Nat := do
    if let some i := (← get).visitedExprs[k]? then return i
    let s ← j ()
    let idx := (← get).visitedExprs.size
    match k with
    | .nat n => IO.println (natLine n idx)
    | _ => IO.println (s.setObjVal! "ie" idx).compress
    modify fun st => { st with visitedExprs := st.visitedExprs.insert k idx }
    return idx
  let r ← match e with
    | .fvar .. | .mvar .. => panic! "cannot export free variables or metavariables"
    | .mdata _ e' => dumpExprAux e'
    | .bvar i => put (.bvar i) fun _ => return .mkObj [("bvar", i)]
    | .lit (.natVal i) => put (.nat i) fun _ => do dumpNatDeps; return .null
    | .lit (.strVal s) => put (.str s) fun _ => do dumpStrDeps; return .mkObj [("strVal", s)]
    | .sort l => put (.sort l) fun _ => return .mkObj [("sort", ← dumpLevel l)]
    | .const n us => put (.const n us) fun _ => return .mkObj [
        ("const", .mkObj [("name", ← dumpName n), ("us", (← us.mapM dumpLevel).toJson)])]
    | .app f a =>
      let f ← dumpExprAux f
      let a ← dumpExprAux a
      put (.app f a) fun _ => return .mkObj [("app", .mkObj [("fn", f), ("arg", a)])]
    | .lam n d b bi =>
      discard <| dumpName n
      let d ← dumpExprAux d
      let b ← dumpExprAux b
      put (.lam d b) fun _ => return .mkObj [
        ("lam", .mkObj [("name", ← dumpName n), ("type", d), ("body", b), ("binderInfo", bi.toJson)])]
    | .forallE n d b bi =>
      discard <| dumpName n
      let d ← dumpExprAux d
      let b ← dumpExprAux b
      put (.pi d b) fun _ => return .mkObj [
        ("forallE", .mkObj [("name", ← dumpName n), ("type", d), ("body", b), ("binderInfo", bi.toJson)])]
    | .letE n d v b _ =>
      discard <| dumpName n
      let d ← dumpExprAux d
      let v ← dumpExprAux v
      let b ← dumpExprAux b
      put (.letE d v b) fun _ => return .mkObj [
        ("letE", .mkObj [("name", ← dumpName n), ("type", d), ("value", v), ("body", b), ("nondep", false)])]
    | .proj s i e =>
      discard <| dumpName s
      let e ← dumpExprAux e
      put (.proj s i e) fun _ => return .mkObj [
        ("proj", .mkObj [("typeName", ← dumpName s), ("idx", i), ("struct", e)])]
  modify fun st => { st with visitedPtrs := st.visitedPtrs.insert p r }
  return r
where
  dumpNatDeps : M Unit := do
    let nat := ``Nat
    if (!(← get).visitedConstants.contains nat) && ((← read).env.find? nat).isSome
    then dumpConstant nat
  dumpStrDeps : M Unit := do
    let charOfNat := ``Char.ofNat
    if (!(← get).visitedConstants.contains charOfNat) && ((← read).env.find? charOfNat).isSome
    then dumpConstant charOfNat
    let stringOfList := ``String.ofList
    if (!(← get).visitedConstants.contains stringOfList) && ((← read).env.find? stringOfList).isSome
    then dumpConstant stringOfList

partial def dumpExpr (e : Expr) : M Nat := dumpExprAux e

partial def dumpConstant (c : Name) : M Unit := do
  let some declar := (← read).env.find? c
    | if (← get).ignoreMissing then return else panic! s!"Constant {c} not found in environment."
  if (declar.isUnsafe && !(← get).exportUnsafe) || (← get).visitedConstants.contains c then
    return
  modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
  match declar with
  | .axiomInfo val => do
    modify fun st => { st with axioms := st.axioms.push c }
    dumpDeps val.type
    dumpObj [
      ("axiom", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("isUnsafe", val.isUnsafe)
      ])
    ]
  | .defnInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    dumpObj [
      ("def", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),
        ("hints", val.hints.toJson),
        ("safety", val.safety.toJson),
        ("all", ← dumpNames val.all)
      ])
    ]
  | .opaqueInfo val => do
    dumpDeps val.type
    dumpDeps val.value
    dumpObj [
      ("opaque", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),
        ("all", ← dumpNames val.all),
        ("isUnsafe", val.isUnsafe)
      ])
    ]
  | .thmInfo val => do
   if !(← get).full c then
    dumpDeps val.type
    modify fun st => { st with axioms := st.axioms.push c }
    dumpObj [
      ("axiom", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("isUnsafe", false)
      ])
    ]
   else
    modify fun st => { st with thms := st.thms.push c }
    dumpDeps val.type
    dumpDeps val.value
    dumpObj [
      ("thm", Json.mkObj [
        ("name", ← dumpName val.name),
        ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type),
        ("value", ← dumpExpr val.value),
        ("all", ← dumpNames val.all)
      ])
    ]
  | .quotInfo _ =>
    -- Always dump full Quot package in the sensible order
    dumpConstant ``Eq
    for c in [`Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
      let some (.quotInfo val) := (← read).env.find? c
        | if (← get).ignoreMissing then return else panic! s!"Constant {c} not found in environment."
      modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
      dumpObj [
        ("quot", .mkObj [
          ("name", ← dumpName val.name),
          ("levelParams", ← dumpUparams val.levelParams),
          ("type", ← dumpExpr val.type),
          ("kind", val.kind.toJson)
        ])
      ]
  | .inductInfo baseIndVal => do
    let mut indVals := #[]
    let mut ctorVals := #[]
    let mut recursorNames := NameSet.empty
    for indName in baseIndVal.all do
      let val := ((← read).env.find? indName |>.get!).inductiveVal!
      assert! ((!val.isUnsafe) || (← get).exportUnsafe)
      indVals := indVals.push val
      for ctor in val.ctors do
        match ((← read).env.find? ctor |>.get!) with
        | .ctorInfo ctorVal =>
          assert! ((!ctorVal.isUnsafe) || (← get).exportUnsafe)
          ctorVals := ctorVals.push ctorVal
        | _ => panic! "Expected a `ConstantInfo.ctorInfo`."
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert indName }
      dumpDeps val.type
      if let .some names := (← get).recursorMap.get? baseIndVal.name
      then recursorNames := recursorNames.union names
      else assert! ctorVals.size == 0

    /- We dump the constructor dependencies (which will not include the inductives in this block since we've
    added the names to `visitedConstants`) before actually outputting anything in this inductive block to
    ensure e.g. the `LT` in `Fin.mk` is dumped before this inductive block appears in the export file. -/
    for ctorVal in ctorVals do
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert ctorVal.name }
      dumpDeps ctorVal.type

    let mut recursorVals := #[]
    for recursorName in recursorNames do
      match ((← read).env.find? recursorName |>.get!) with
      | .recInfo recVal =>
        assert! ((!recVal.isUnsafe) || (← get).exportUnsafe)
        recursorVals := recursorVals.push recVal
      | _ => panic! "expected a `constantinfo.recinfo`."
    for recursorVal in recursorVals do
      modify fun st => { st with visitedConstants:= st.visitedConstants.insert recursorVal.name }
      dumpDeps recursorVal.type

    /- We only dump these after we've already dumped the `recursorVal` type and added the name
    to `visitedConstants` so that `dumpDeps` does not retry dumping the appearance of `Foo.rec` -/
    for recursorVal in recursorVals do
      for rule in recursorVal.rules do
        dumpDeps rule.rhs

    let inductiveValsJson ← indVals.mapM <| fun indVal => do
      pure <| Json.mkObj [
          ("name", ← dumpName indVal.name),
          ("levelParams", ← dumpUparams indVal.levelParams),
          ("type", ← dumpExpr indVal.type),
          ("numParams", indVal.numParams),
          ("numIndices", indVal.numIndices),
          ("all", ← dumpNames indVal.all),
          ("ctors", ← dumpNames indVal.ctors),
          ("numNested", indVal.numNested),
          ("isRec", indVal.isRec),
          ("isReflexive", indVal.isReflexive),
          ("isUnsafe", indVal.isUnsafe),
      ]
    let ctorValsJson ← ctorVals.mapM <| fun ctorVal => do
      pure <| Json.mkObj [
          ("name", ← dumpName ctorVal.name),
          ("levelParams", ← dumpUparams ctorVal.levelParams),
          ("type", ← dumpExpr ctorVal.type),
          ("induct", ← dumpName ctorVal.induct),
          ("cidx", ctorVal.cidx),
          ("numParams", ctorVal.numParams),
          ("numFields", ctorVal.numFields),
          ("isUnsafe", ctorVal.isUnsafe)
      ]
    let recursorValsJson ← recursorVals.mapM <| fun recursorVal => do
      pure <| Json.mkObj [
          ("name", ← dumpName recursorVal.name),
          ("levelParams", ← dumpUparams recursorVal.levelParams),
          ("type", ← dumpExpr recursorVal.type),
          ("all", ← dumpNames recursorVal.all),
          ("numParams", recursorVal.numParams),
          ("numIndices", recursorVal.numIndices),
          ("numMotives", recursorVal.numMotives),
          ("numMinors", recursorVal.numMinors),
          ("rules", (← recursorVal.rules.mapM dumpRecRule).toJson),
          ("k", recursorVal.k),
          ("isUnsafe", recursorVal.isUnsafe),
      ]
    dumpObj [
      ("inductive", Json.mkObj [
        ("types", inductiveValsJson.toJson),
        ("ctors", ctorValsJson.toJson),
        ("recs", recursorValsJson.toJson),
      ])
    ]
  | .ctorInfo val => dumpConstant val.induct
  | .recInfo val =>
    for indName in val.all do
      dumpConstant indName
where
  dumpDeps e := do
    for c in e.getUsedConstants do
      dumpConstant c
  /- Return these for inclusion inline with the exported `recInfo`. -/
  dumpRecRule (rule : RecursorRule) : M Json := do
    return Json.mkObj [
      ("ctor", ← dumpName rule.ctor),
      ("nfields", rule.nfields),
      ("rhs", ← dumpExpr rule.rhs),
    ]
  dumpObj (fields : List (String × Json)) : M Unit :=
    IO.println <| Json.mkObj fields |>.compress

end

def exportMetadata : Json :=
  let leanMeta := Json.mkObj [
    ("version", versionString),
    ("githash", githash)
  ]
  let exporterMeta := Json.mkObj [
    ("name", "lean4export"),
    ("version", "3.1.0")
  ]
  let formatMeta := Json.mkObj [
    ("version", "3.1.0")
  ]

  Json.mkObj [
    ("meta", Json.mkObj [
      ("exporter", exporterMeta),
      ("lean", leanMeta),
      ("format", formatMeta)
    ])
  ]

def dumpMetadata : M Unit := do
  IO.println exportMetadata.compress


end LeanExport

open LeanExport

def readNames (f : String) : IO (Array Name) := do
  return ((← IO.FS.lines f).filter (· != "")).map fun s =>
    (s.splitOn ".").foldl (fun n c => if c.isNat then .num n c.toNat! else .str n c) .anonymous

/-- modexport IMPORT.. [--check=M1,M2 | --assume=M1,M2] [--check-all] [--axioms-out=F] [--roots=F] -- ROOT..
Roots are written in full. `--check`: of the other theorems only those of these modules; `--assume`: all but those of these modules.
A module name may end in `*`. -/
def main (args : List String) : IO Unit := do
  if args == ["--test-numbers"] then
    for k in [0:1500] do
      let n := (7 ^ (k * k / 100) * 10 ^ (k % 37) + k * 10 ^ (k % 50)) >>> (k % 11)
      unless natStr n == toString n do throw (.userError s!"natStr {k}")
      if k < 40 || k % 100 == 0 then for j in [n - 1, n, n + 1, 10 ^ k, 10 ^ k - 1] do unless natStr j == toString j do throw (.userError s!"natStr {k} {j}")
    IO.println "numbers ok"; return
  initSearchPath (← findSysroot)
  let (pre, roots) := args.span (· != "--")
  let (opts, imps) := pre.partition (·.startsWith "--")
  let opt (n : String) : Option String := opts.findSome? fun o => if o.startsWith n then some (o.drop n.length).toString else none
  let env ← importModules (imps.toArray.map fun m => { module := m.toName }) {}
  let mut rs := roots.tail.toArray.map (·.toName)
  if let some f := opt "--roots=" then rs := rs ++ (← readNames f)
  let mods (s : String) : Name → Bool :=
    let l := (s.splitOn ",").filter (· != "")
    fun m => l.any fun p => if p.endsWith "*" then m.toString.startsWith (p.dropEnd 1).toString else m.toString == p
  let modOf (c : Name) : Name := match env.getModuleIdxFor? c with | some i => env.header.moduleNames[i]! | none => .anonymous
  let sel : Name → Bool := match opt "--check=", opt "--assume=" with
    | some s, _ => mods s
    | _, some s => let f := mods s; fun m => !f m
    | _, _ => fun _ => true
  -- decided once for each module
  let selA := env.header.moduleNames.map sel
  let rset : NameHashSet := rs.foldl (·.insert ·) {}
  let full (c : Name) : Bool := rset.contains c || match env.getModuleIdxFor? c with | some i => selA[i]! | none => sel (modOf c)
  M.run env do
    initState env []
    modify fun st => { st with full }
    dumpMetadata
    for c in rs do dumpConstant c
    let st ← get
    if let some f := opt "--axioms-out=" then
      IO.FS.writeFile f (String.join (st.axioms.toList.map fun n => n.toString (escape := false) ++ "\n"))
    if let some f := opt "--theorems-out=" then
      IO.FS.writeFile f (String.join (st.thms.toList.map fun n => (modOf n).toString ++ " " ++ n.toString (escape := false) ++ "\n"))
    IO.eprintln s!"theorems {st.thms.size}, axioms {st.axioms.size}, expressions {st.visitedExprs.size}"
