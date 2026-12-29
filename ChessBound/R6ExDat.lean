import ChessBound.R6ExGen
/-!
# Exact constants: data shared by all tables, with their checks
-/

namespace Chess.R5.T.Ex
open Lean Elab Command Count
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option Elab.async false

def ivE (i : Iv) : Expr := mkApp4 (mkConst ``Iv.mk) (mkRawNatLit i.o0) (mkRawNatLit i.o1) (mkRawNatLit i.g) (mkRawNatLit i.h)

/-- Class vectors by size, with the position in the block. -/
elab "mkJL" : command => do
  let pT := mkApp2 (mkConst ``Prod [0, 0]) natE (mkConst ``Iv)
  let e := lE (lT pT) ((List.range 17).map fun u => lE pT ((List.range (cnL.getD u 0)).map fun j =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) natE (mkConst ``Iv) (mkRawNatLit j) (ivE Isa[psL.getD u 0 + j]!)))
  constN `Chess.R5.T.Ex.JL e (lT (lT pT))
mkJL

elab "mkISl" : command => constN `Chess.R5.T.Ex.ISl (lE (mkConst ``Iv) (Isa.toList.map ivE)) (lT (mkConst ``Iv))
mkISl

theorem Is_eq : Is = ISl := by decide +kernel
theorem ISl_len : ISl.length = 675 := by decide +kernel

/-- Elements with their positions from `a` on. -/
def zi (a : Nat) : List Iv → List (Nat × Iv)
  | [] => []
  | x :: L => (a, x) :: zi (a + 1) L

theorem zi_eq (d : Iv) (L : List Iv) : ∀ a, (List.range L.length).map (fun k => (a + k, L.getD k d)) = zi a L := by
  induction L with
  | nil => intro a; rfl
  | cons x L ih =>
    intro a
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    show _ :: _ = _ :: zi (a + 1) L
    rw [← ih (a + 1)]
    congr 1
    apply List.map_congr_left; intro k _
    show (a + (k + 1), _) = (a + 1 + k, _)
    rw [show a + (k + 1) = a + 1 + k by omega]; rfl

theorem iv_eq (k : Nat) : iv k = ISl.getD k ⟨0, 0, 0, 0⟩ := by unfold iv; rw [Is_eq]

theorem okIs_ok : okIs = true := by
  have h : (ISl.all fun i => Nat.ble (i.o0 + i.g) 8 && (Nat.ble (i.o1 + i.h) 12 && (Nat.ble i.s 16 &&
    (Nat.ble i.o0 4 && (Nat.ble i.o1 4 && (Nat.ble i.g 4 && Nat.ble i.h 8)))))) = true := by decide +kernel
  unfold okIs
  rw [List.all_eq_true]; intro k hk
  rw [List.mem_range, ← ISl_len] at hk
  rw [iv_eq]
  exact List.all_eq_true.1 h _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)

def okJ' (u : Nat) : Prop :=
  (zi 0 ISl).filter (fun x => Nat.beq x.2.s u) = (JL.getD u []).map (fun x => (psL.getD u 0 + x.1, x.2)) ∧
    JL.getD u [] = zi 0 ((ISl.drop (psL.getD u 0)).take (cnL.getD u 0)) ∧ cnL.getD u 0 ≤ Nb ∧ psL.getD u 0 + cnL.getD u 0 ≤ 675

noncomputable instance (u : Nat) : Decidable (okJ' u) := by unfold okJ'; infer_instance

theorem jr_gen (d : Iv) (L : List Iv) (a c : Nat) (h : a + c ≤ L.length) :
    (List.range c).map (fun j => (j, L.getD (a + j) d)) = zi 0 ((L.drop a).take c) := by
  rw [← zi_eq d, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  apply List.map_congr_left; intro j hj
  rw [List.mem_range] at hj
  have e : ((L.drop a).take c).getD j d = L.getD (a + j) d := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  rw [e, Nat.zero_add]

theorem iv_fun : iv = fun k => ISl.getD k ⟨0, 0, 0, 0⟩ := funext iv_eq

theorem okJ_of {u : Nat} (h : okJ' u) : okJ JL u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : JL.getD u [] = Jr (psL.getD u 0) (cnL.getD u 0) := by
    rw [h2]
    unfold Jr
    rw [iv_fun]
    exact (jr_gen ⟨0, 0, 0, 0⟩ ISl _ _ (by rw [ISl_len]; exact h4)).symm
  refine ⟨?_, e, h3, h4⟩
  rw [← e, ← h1]
  unfold Iu
  have h5 := zi_eq ⟨0, 0, 0, 0⟩ ISl 0
  rw [ISl_len] at h5
  simp only [Nat.zero_add] at h5
  rw [← h5, iv_fun]

theorem JL_ok' : ∀ u < 17, okJ' u := by decide +kernel
theorem JL_ok (u : Nat) (hu : u < 17) : okJ JL u := okJ_of (JL_ok' u hu)

end Chess.R5.T.Ex
