import KSum
import Lean
/-!
# Prototype: evaluation of the sum in the kernel

NOT PROVED (see `KSum.lean`). The kernel keeps every intermediate number of a declaration in memory.
So the work is cut into theorems of limited size: the vectors after each file are stored as
literals, and each theorem checks a few automaton states of one step.
-/

namespace Chess.KP

/-- Sum without a superfluous addition. -/
def sumR {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => match l with
    | [] => f a
    | _ :: _ => Nat.add (f a) (sumR f l)

/-- Per combination: polynomials without and with a new enemy king, with the rays after the file. -/
abbrev Tab := List (List (Nat × Nat) × List (Nat × Nat))

def split (t : List (List Ent)) : Tab := t.map fun es =>
  ((es.filter fun e => e.dx == 0).map fun e => (e.rho, e.q),
   (es.filter fun e => e.dx == 1).map fun e => (e.rho, e.q))

/-- Sum of the source states, by rays and enemy king. -/
def gath (nρ : Nat) (V : Vec) (src : List Nat) : List (List Nat) :=
  let rows := src.map fun s => V.getD s []
  (List.range nρ).map fun ρ =>
    [sumR (fun R : List (List Nat) => (R.getD ρ []).getD 0 0) rows,
     sumR (fun R : List (List Nat) => (R.getD ρ []).getD 1 0) rows]

/-- Factors for the result with `x` enemy kings: rays, kings before the file, polynomial. -/
def facs (t : List (Nat × Nat) × List (Nat × Nat)) (x : Nat) : List (Nat × Nat × Nat) :=
  match x with
  | 0 => t.1.map fun e => (e.1, 0, e.2)
  | _ => (t.1.map fun e => (e.1, 1, e.2)) ++ t.2.map fun e => (e.1, 0, e.2)

def entryR (L : Lay) (masks : List (List Nat)) (T : Tab)
    (G : List (List (List Nat) × List (Nat × Nat × Nat × Nat))) (x : Nat) : Nat :=
  sumR (fun p : Nat × List (Nat × Nat × Nat) × List (List Nat) × Nat =>
      Nat.shiftLeft (Nat.land p.1 (sumR (fun e : Nat × Nat × Nat =>
        Nat.mul ((p.2.2.1.getD e.1 []).getD e.2.1 0) e.2.2) p.2.1)) p.2.2.2)
    (G.flatMap fun g => g.2.filterMap fun (j, a, b, m) =>
      match facs (T.getD j ([], [])) x with
      | [] => none
      | f :: fs => some ((masks.getD a []).getD b 0, f :: fs, g.1, L.pos a b m))

def eqN : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: k => match Nat.beq a b with | true => eqN l k | false => false
  | _, _ => false
def eqNN : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: l, b :: k => match eqN a b with | true => eqNN l k | false => false
  | _, _ => false
def eqV : Vec → Vec → Bool
  | [], [] => true
  | a :: l, b :: k => match eqNN a b with | true => eqV l k | false => false
  | _, _ => false

def stepR (L : Lay) (masks : List (List Nat)) (nρ : Nat) (T : List Tab) (P : Plan) (V : Vec) : Vec :=
  P.map fun pl =>
    let G := pl.map fun p => (gath nρ V p.1, p.2)
    T.map fun t => [entryR L masks t G 0, entryR L masks t G 1]

/-- The states `lo, ..., lo + n - 1` of `V'` are correct. -/
def chkStep (L : Lay) (masks : List (List Nat)) (nρ : Nat) (T : List Tab) (P : Plan) (V V' : Vec)
    (lo n : Nat) : Bool :=
  eqV (stepR L masks nρ T ((P.drop lo).take n) V) ((V'.drop lo).take n)

/-- Change to the product layout `L2` with the same digit width. -/
def convR (L L2 : Lay) (p : Nat) : Nat :=
  let msk := 2 ^ L.pos 0 0 1 - 1
  sumR (fun a => Nat.shiftLeft (
    let pa := Nat.land (Nat.shiftRight p (L.pos a 0 0)) (2 ^ L.pos 1 0 0 - 1)
    sumR (fun b => Nat.shiftLeft (
      let pb := Nat.land (Nat.shiftRight pa (L.pos 0 b 0)) (2 ^ L.pos 0 1 0 - 1)
      sumR (fun m => Nat.shiftLeft (Nat.land (Nat.shiftRight pb (L.pos 0 0 m)) msk) (L2.pos2 0 0 m))
        (List.range (min a b + 1)).reverse) (L2.pos2 0 b 0)) (List.range 9).reverse)
    (L2.pos2 a 0 0)) (List.range 9).reverse

/-- Products for some left states; `U` in the product layout, `W` in the layout `L`. -/
def joinR (L L2 : Lay) (U : List (List Nat)) (W : Vec) (ps : List (Nat × List Nat)) : Nat :=
  sumR (fun p : Nat × List Nat =>
    let u := U.getD p.1 []
    let g := (gath 1 W p.2).getD 0 []
    Nat.add (Nat.mul (u.getD 0 0) (convR L L2 (g.getD 1 0)))
      (Nat.mul (u.getD 1 0) (convR L L2 (g.getD 0 0)))) ps

def convU (L L2 : Lay) (V : Vec) : List (List Nat) :=
  V.map fun s => (s.getD 0 []).map (convR L L2)

end Chess.KP

open Lean Elab Command Meta Chess Chess.KP

/-- Expressions with raw literals. -/
class RawE (α : Type) where
  ty : Expr
  e : α → Expr
instance : RawE Nat := ⟨mkConst ``Nat, fun n => .lit (.natVal n)⟩
instance [RawE α] : RawE (List α) :=
  ⟨mkApp (mkConst ``List [0]) (RawE.ty α), fun l => l.foldr
    (fun a r => mkApp3 (mkConst ``List.cons [0]) (RawE.ty α) (RawE.e a) r)
    (mkApp (mkConst ``List.nil [0]) (RawE.ty α))⟩
instance [RawE α] [RawE β] : RawE (α × β) :=
  ⟨mkApp2 (mkConst ``Prod [0, 0]) (RawE.ty α) (RawE.ty β), fun p =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) (RawE.ty α) (RawE.ty β) (RawE.e p.1) (RawE.e p.2)⟩

def addLit {α : Type} [RawE α] (n : Name) (a : α) : CommandElabM Unit := do
  let d : DefinitionVal := {
    name := n
    levelParams := []
    type := RawE.ty α
    value := RawE.e a
    hints := .abbrev
    safety := .safe }
  liftCoreM (addDecl (.defnDecl d))

def rssKB (key : String) : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  let some l := (s.splitOn "\n").find? (·.startsWith key) | return 0
  return ((l.splitOn " ").filterMap String.toNat?).headD 0

/-- Add a theorem proved by `decide +kernel`; returns the time in ms. -/
def timed (label : String) (c : CommandElabM Syntax) : CommandElabM Nat := do
  let stx ← c
  let t0 ← IO.monoMsNow
  elabCommand stx
  let t := (← IO.monoMsNow) - t0
  if (← get).messages.hasErrors then throwError "failed: {label}"
  let msg := s!"{label}: {t} ms, rss {(← rssKB "VmRSS") / 1000} MB, peak {(← rssKB "VmHWM") / 1000} MB"
  IO.println msg
  -- standard output is only shown at the end of the command
  if let some f ← IO.getEnv "KLOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn msg
  return t
