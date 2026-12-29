import ChessBound.R7Pair
/-!
# Combinations from any eight blocks

`mixBlk` of `R7Pair` takes the blocks 0 to 7. Here the eight blocks are chosen (`qs`), so the vector behind a file can have more than 64 states.
-/

namespace Chess.R7.V
open Count R5 R6

/-- The state in the slots of the chosen blocks and its number. -/
def reQ (qs : List Nat) (y : Nat × Nat) : Nat × Nat := (y.1, 8 * qs.getD (y.2 / 8) 0 + y.2 % 8)

theorem mixBlkS {n m s e : Nat} {L L' : List Nat} {H : Nat → Fn} {mx mx' : List (List (Nat × Nat))} {Y : YT n} (hY : YOK Y)
    {F : P (P Nat 3) 3 → P Nat 3} {Lo : List (Option Nat)} (hF : XOK s mx' Lo F) {Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 : P (P Nat 3) n}
    {Qp : List (P (P Nat 3) n)} (qs : List Nat) (hV : VecS m L (VB Qp) H e)
    (hq : (List.range 8).map (fun i => Qp.getD (qs.getD i 0) (zP n)) = [Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7]) (hs : Nat.ble s 40 = true) (hne : mx.isEmpty = false)
    (hm : (L'.all fun j => Nat.ble (S (mx.getD j []) fun y => y.1) (2 ^ s) && (mx.getD j []).all fun y => L.contains y.2) = true)
    (hr : (L'.all fun j => decide (mx.getD j [] = (mx'.getD j []).map (reQ qs)) && (mx'.getD j []).all fun y => Nat.blt y.2 64) = true)
    {Qs : List (P (P Nat 3) n)} (b : Nat) (hQ : Qs.getD b (zP n) = Y F Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7)
    (hL : lbB b L' Lo = true) : VecS m L' (VB Qs) (fun t => mixF mx (H t)) (e * 2 ^ s) := by
  rw [lbB, List.all_eq_true] at hL
  refine VecS.mix hs hV (fun h => by rw [h] at hne; cases hne) hm fun t _ j hj => ?_
  have h := hL j hj
  rw [Bool.and_eq_true] at h
  have hr' := List.all_eq_true.1 hr j hj
  rw [Bool.and_eq_true] at hr'
  unfold VB
  rw [Nat.eq_of_beq_eq_true h.1, hQ, hY, zip8_get, hF _ (j % 8) (by omega) j (of_decide_eq_true h.2)]
  congr 1
  rw [sm7_eq, sm7_eq, of_decide_eq_true hr'.1, S_map]
  apply S_congr; intro y hy
  have h2 : y.2 / 8 < 8 := by
    have := Nat.le_of_ble_eq_true (List.all_eq_true.1 hr'.2 y hy); omega
  have e1 : (reQ qs y).2 / 8 = qs.getD (y.2 / 8) 0 := by unfold reQ; dsimp only; omega
  have e2 : (reQ qs y).2 % 8 = y.2 % 8 := by unfold reQ; dsimp only; omega
  have e0 : (reQ qs y).1 = y.1 := rfl
  rw [e1, e2, e0]
  congr 2
  have key : ∀ q < 8, Qp.getD (qs.getD q 0) (zP n) = [Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7].getD q (zP n) := by
    intro q hq'
    rw [← hq, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range hq']; rfl
  rw [key _ h2]
  generalize y.2 / 8 = q at h2 ⊢
  match q, h2 with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

end Chess.R7.V
