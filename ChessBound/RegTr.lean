import ChessBound.RegTab

/-!
# Search trees as tables

The value of a class is a sum over many states, but few states give nearly all of it. Their
values stand in a search tree, checked in parts; states that are not in the tree count zero.
-/

namespace Chess.Reg

inductive Tr where
  | lf
  | nd (l : Tr) (k v : Nat) (r : Tr)

/-- The value of a state in a search tree. -/
noncomputable def tlk (t : Tr) (s : Nat) : Nat :=
  Tr.rec (motive := fun _ => Nat) 0 (fun _ k v _ il ir =>
    bif Nat.beq s k then v else bif Nat.blt s k then il else ir) t

/-- All values of the tree are at most the values of `V`. -/
noncomputable def trOK (V : Nat → Nat) (t : Tr) : Bool :=
  Tr.rec (motive := fun _ => Bool) true (fun _ k v _ il ir => Nat.ble v (V k) && (il && ir)) t

theorem trOK_nd {V : Nat → Nat} {l r : Tr} {k v : Nat} (h : Nat.ble v (V k) = true) (hl : trOK V l = true)
    (hr : trOK V r = true) : trOK V (.nd l k v r) = true := by
  have e : trOK V (.nd l k v r) = (Nat.ble v (V k) && (trOK V l && trOK V r)) := rfl
  rw [e, h, hl, hr]; rfl

theorem tlk_le {V : Nat → Nat} : ∀ {t : Tr}, trOK V t = true → ∀ s, tlk t s ≤ V s
  | .lf, _, s => Nat.zero_le _
  | .nd l k v r, h, s => by
    have e : trOK V (.nd l k v r) = (Nat.ble v (V k) && (trOK V l && trOK V r)) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true] at h
    have e2 : tlk (.nd l k v r) s =
      bif Nat.beq s k then v else bif Nat.blt s k then tlk l s else tlk r s := rfl
    rw [e2]
    cases hb : Nat.beq s k with
    | true => rw [Nat.eq_of_beq_eq_true hb]; exact Nat.ble_eq.mp h.1
    | false =>
      cases hc : Nat.blt s k with
      | true => exact tlk_le h.2.1 s
      | false => exact tlk_le h.2.2 s

theorem trOK_mono {V V' : Nat → Nat} (h : ∀ s, V s ≤ V' s) : ∀ {t : Tr}, trOK V t = true → trOK V' t = true
  | .lf, _ => rfl
  | .nd l k v r, ht => by
    have e : trOK V (.nd l k v r) = (Nat.ble v (V k) && (trOK V l && trOK V r)) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true] at ht
    exact trOK_nd (Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp ht.1) (h _))) (trOK_mono h ht.2.1)
      (trOK_mono h ht.2.2)

/-- The value from two trees: the last states, and the states after the first choices. -/
theorem value_tr {H H' : Nat → Nat} (hH : ∀ s, H s ≤ H' s) {i1 i2 i : List (List Opt)} {te tc : Tr} {n : Nat}
    (hi : i = i1 ++ i2) (he : trOK H te = true) (hc : trOK (Vs (tlk te) i2) tc = true)
    (hn : Nat.ble n (Vs (tlk tc) i1 0) = true) : n ≤ Vs H' i 0 := by
  rw [hi, Vs_append]
  refine Nat.le_trans (Nat.ble_eq.mp hn) (Vs_mono (fun s => ?_) i1 0)
  exact Nat.le_trans (tlk_le hc s) (Vs_mono (fun s => Nat.le_trans (tlk_le he s) (hH s)) i2 s)

end Chess.Reg
