import ChessBound.R5Fast
/-!
# The evaluation of a file with variable operations

The kernel compares the written out function of a file with `genL` for variable operations. So it can not unfold them.
-/

namespace Chess.R5

section
variable (ad ml sr sl ld : Nat → Nat → Nat)

def mulG (e x : Nat) : Nat := if e = 1 then x else ml e x
def lOG (m h e o w a : Nat) : Nat := ad (mulG ml e a) (sr (ad (ml (ld a m) o) (ml (ld (sr a h) m) w)) Rw)
def lPG (m h b : Nat) : Nat := ad (ld b m) (ld (sr b h) m)
def rOG (m e c a : Nat) : Nat := ad (mulG ml e a) (sr (ml (ld a m) c) Rw)

def pOpG (M : Nat → Nat) (c : Cell) (a b x : Nat) : Nat :=
  match c with
  | .fr e o pw =>
    let y := if e = 1 ∧ o = 8 then ad a (sr a Rm) else sr (ml a (e * 2 ^ Rw + o)) Rw
    if pw then ad y (mulG ml e b) else y
  | .rr t e o w pw =>
    if pw then ad (rOG ad ml sr ld (M t) e (o + w * 2 ^ (W * 2 ^ t)) a) (ml (ld b (M t)) (e * (1 + 2 ^ (W * 2 ^ t))))
    else rOG ad ml sr ld (M t) e (o + w * 2 ^ (W * 2 ^ t)) a
  | .rs t e o w =>
    ad (rOG ad ml sr ld (M t) e (o + w * 2 ^ (W * 2 ^ t)) a) (ml (ld x (M t)) (e * (1 + 2 ^ (W * 2 ^ t))))
  | .ll t e o w pw =>
    if pw then ad (lOG ad ml sr ld (M t) (W * 2 ^ t) e o w a) (mulG ml e (lPG ad sr ld (M t) (W * 2 ^ t) b))
    else lOG ad ml sr ld (M t) (W * 2 ^ t) e o w a
  | .ls t e o w => ad (lOG ad ml sr ld (M t) (W * 2 ^ t) e o w a) (mulG ml e (lPG ad sr ld (M t) (W * 2 ^ t) x))
  | .dk => a
  | .dr t => ml (ld a (M t)) (1 + 2 ^ (W * 2 ^ t))
  | .dl t => lPG ad sr ld (M t) (W * 2 ^ t) a
  | .mk => sl (ld (sr a (W * 1)) (M 3)) (W * 1)

def uFG (M : Nat → Nat) : List Cell → List Nat → List (List Nat) → Nat
  | [], N, _ => N.headD 0
  | c :: cs, N, X => pOpG ad ml sr sl ld M c (uFG M cs N X) (uFG M cs N.tail X.tail) (uFG M cs (X.headD []) [])

def pInG (M : Nat → Nat) (a : Nat) : Nat := ml (ld (sr a (W * 7)) (M 3)) (1 + 1 * 2 ^ (W * 1))
def pOutG (M : Nat → Nat) (a : Nat) : Nat := sl (ad (ld a (M 3)) (ld (sr a (W * 1)) (M 3))) (W * 7)

def genLG (M : Nat → Nat) (sp kg : Bool) (cs : List Cell) (J u : Nat) (l : List Nat) : Nat :=
  if kg then pOutG ad sr sl ld M (uFG ad ml sr sl ld M cs (((List.range 7).map fun k => l.getD k 0).map (pInG ml sr ld M)) [])
  else uFG ad ml sr sl ld M cs ((List.range 7).map fun k => l.getD k 0)
    (if sp then (List.range (J + 1)).map fun j => (List.range (u + 1)).map fun t =>
      l.getD (7 + (j * (u + 1) + t)) 0 else [])
end

theorem pOpG_eq (M : Nat → Nat) (c : Cell) (a b x : Nat) :
    pOpG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M c a b x = pOp M c a b x := by
  cases c <;> rfl

theorem uFG_eq (M : Nat → Nat) (cs : List Cell) (N : List Nat) (X : List (List Nat)) :
    uFG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M cs N X = uF M cs N X := by
  induction cs generalizing N X with
  | nil => rfl
  | cons c cs ih => simp only [uFG, uF, pOpG_eq, ih]

theorem AllEq.ofG {a : Nat} {F : Cur a} {M : Nat → Nat} {sp kg : Bool} {cs : List Cell} {J u : Nat}
    (h : AllEq a F (genLG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M sp kg cs J u)) :
    AllEq a F (genL M sp kg cs J u) := by
  have : genLG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M sp kg cs J u = genL M sp kg cs J u := by
    funext l
    unfold genLG genL genF
    simp only [uFG_eq]
    rfl
  rwa [this] at h

end Chess.R5
