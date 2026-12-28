import ChessBound.R7Step
import ChessBound.R5Gen
/-! # Masks of the evaluation with 200 bits (generated, checked by the kernel) -/
set_option maxRecDepth 100000
set_option Elab.async false

namespace Chess.R7
open Count R5 R6

/-! ## Masks -/

def MaskT (m0 m1 m2 m3 : Nat) (t : Nat) : Nat :=
  match t with | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3

theorem MaskOK.of {m0 m1 m2 m3 : Nat}
    (h : ((List.range 3).all fun t => Nat.beq (MaskT m0 m1 m2 m3 t) (S (List.range 320) fun j =>
      (if (cl t j && decide (j < 320)) = true then 2 ^ W - 1 else 0) * (2 ^ W) ^ j)) = true)
    (h3 : Nat.beq m3 (S (List.range 320) fun j =>
      (if (decide (j % 8 = 0) && decide (j < 320)) = true then 2 ^ W - 1 else 0) * (2 ^ W) ^ j) = true) :
    MaskOK (MaskT m0 m1 m2 m3) := by
  have hW := Nat.two_pow_pos W
  constructor
  · intro t ht
    rw [Nat.eq_of_beq_eq_true (List.all_eq_true.1 h t (List.mem_range.2 ht))]
    refine Dg.of_sum _ (fun i => ?_) (fun i hi => ?_)
    · split <;> omega
    · rw [ite_eq_right]; simp; omega
  · rw [show MaskT m0 m1 m2 m3 3 = m3 from rfl, Nat.eq_of_beq_eq_true h3]
    refine Dg.of_sum _ (fun i => ?_) (fun i hi => ?_)
    · split <;> omega
    · rw [ite_eq_right]; simp; omega

namespace Gen
open Lean Elab Command Meta R5.Gen

def dig8 (n : Nat) (q : Nat → Bool) (v : Nat) : Nat :=
  (List.range n).foldl (fun s i => if q i then s + v <<< (200 * i) else s) 0
def mask (t : Nat) : Nat := dig8 320 (fun i => if t < 3 then cl t i else i % 8 == 0) (2 ^ 200 - 1)
def repN (n : Nat) : Nat := dig8 n (fun _ => true) 1

def c7 (s : String) : Name := `Chess.R7 ++ Name.mkSimple s
def e7 (s : String) : Expr := c0 (c7 s)

elab "r7_mask" : command => do
  let ls := ((List.range 4).map fun t => lit (mask t)).toArray
  addE (c7 "MM") (mkForall `t .default natT natT) (mkAppN (c0 ``MaskT) ls)
  let st ← liftTermElabM do
    let ty ← inferType (mkAppN (c0 ``MaskOK.of) ls)
    let .forallE _ a b _ := ty | throwError "type"
    let .forallE _ b _ _ := b | throwError "type"
    return (a, b)
  addT (c7 "MM_1") st.1 rflB
  addT (c7 "MM_2") st.2 rflB
  addT (c7 "MM_ok") (mkApp (c0 ``MaskOK) (e7 "MM")) (mkAppN (c0 ``MaskOK.of) (ls ++ #[e7 "MM_1", e7 "MM_2"]))
  for (s, n) in [("rp7", 224), ("rpL", 320)] do
    addE (c7 s) natT (lit (repN n))
    addT (c7 (s ++ "_eq")) (isTrue (mkApp2 (c0 ``Nat.beq) (mkApp (c0 ``rep) (lit n)) (e7 s))) rflB

end Gen

r7_mask

end Chess.R7
