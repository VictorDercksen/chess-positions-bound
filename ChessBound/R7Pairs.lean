import ChessBound.R7Total
import ChessBound.R7Link
import ChessBound.R6IfaceE
/-!
# Forms of the final statements for the generated modules
-/

namespace Chess.R7
open Count R5 R6

/-- Factors: group of `M`'s king, type of `D`'s king, number of officers. -/
def facL (L : List (List (List Nat))) (g td n : Nat) : Nat := ((L.getD g []).getD td []).getD n 0

theorem facL_big {L : List (List (List Nat))} (h : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true) (g td : Nat) :
    ∀ n, 28 ≤ n → facL L g td n = 0 := by
  intro n hn
  have h1 : ∀ x ∈ L, ∀ y ∈ x, y.length ≤ 28 := fun x hx y hy =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h x hx) y hy)
  unfold facL
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
  refine Nat.le_trans ?_ hn
  rw [List.getD_eq_getElem?_getD]
  cases h2 : (L.getD g [])[td]? with
  | none => exact Nat.zero_le _
  | some y =>
    refine h1 (L.getD g []) ?_ y (List.mem_of_getElem? h2)
    rw [List.getD_eq_getElem?_getD] at h2 ⊢
    cases h3 : L[g]? with
    | none => rw [h3] at h2; cases h2
    | some x => exact List.mem_of_getElem? h3

theorem topOK.of {L : List (List (List Nat))} (hL : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true) {g td : Nat} {sg : Nat → Nat}
    {w lam n N : Nat} {V : P Nat n} {T : P (P Nat 5) n} (hN : Nat.beq N (2 ^ n) = true)
    (h : ∀ t < N, ((List.range 28).all fun i => Nat.ble (facL L g td i * (sg i * dig w (V.get t) i)) (2 ^ lam * (T.get t).get i)) = true) :
    topOK (facL L g td) sg w lam V T := ⟨facL_big hL g td, by rw [← Nat.eq_of_beq_eq_true hN]; exact h⟩

/-! ## Tables, `D`'s king of type 3 to 5 -/

theorem c6_I {td : Nat} (h : 3 ≤ td) : c6 td = c6 3 := by
  funext n a b f; unfold c6; rw [ite_eq_right (by omega), ite_eq_right (by decide)]

theorem tab1I (h : TableS1I) {tm td : Nat} (hs : (Nat.blt tm 6 && Nat.ble 3 td && Nat.blt td 6) = true) :
    TabS1 tm td fun n a b f => facL fT6 (grp6 tm) td n * c6 3 n a b f := by
  simp only [Bool.and_eq_true] at hs
  intro l c a b f h1 h2 h3 h4 h5 h6 h7
  have := h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.2) (Nat.le_of_ble_eq_true hs.1.2) l c a b f h1 h2 h3 h4 h5 h6 h7
  rw [c6_I (Nat.le_of_ble_eq_true hs.1.2)] at this
  exact this

theorem tab2I (h : TableS2I) {tm td : Nat} (hs : (Nat.blt tm 6 && Nat.ble 3 td && Nat.blt td 6) = true) :
    TabS2 tm td fun n a b f => facL mT6 (grp6 tm) td n * c6 3 n a b f := by
  simp only [Bool.and_eq_true] at hs
  intro ty l mk c a b f h1 h2 h0 h3 h4 h5 h6 h7
  have := h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.2) (Nat.le_of_ble_eq_true hs.1.2) ty l mk c a b f h1 h2 h0 h3 h4 h5 h6 h7
  rw [c6_I (Nat.le_of_ble_eq_true hs.1.2)] at this
  exact this

/-! ## Checks of the size of the types -/

/-- The files of the automaton in the form of the generated modules. -/
theorem pairN_mk {DK F R df dr c1 c2 c : Nat} (h1 : CardLE (PosS DK F R df dr) c1) (h2 : CardLE (PosP DK F R df dr) c2)
    (hc : Nat.ble (c1 + c2) c = true) : PairN DK F R df dr c := PairN.of h1 h2 (Nat.le_of_ble_eq_true hc)

end Chess.R7
