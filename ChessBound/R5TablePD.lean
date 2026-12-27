import ChessBound.R5TablePD7
/-! # The table `PDt` meets its specification, groups of checks -/

namespace Chess.R5.T
open Count

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd_all {F : Nat} (h0 : [0,1,2,3,4,5].all (chkPD PDt F) = true) (h1 : [6,7].all (chkPD PDt F) = true)
    (h2 : [8].all (chkPD PDt F) = true) (h3 : [9].all (chkPD PDt F) = true) (h4 : [10].all (chkPD PDt F) = true)
    (h5 : [11].all (chkPD PDt F) = true) (h6 : [12].all (chkPD PDt F) = true) (h7 : [13].all (chkPD PDt F) = true)
    (h8 : [14].all (chkPD PDt F) = true) (h9 : [15,16].all (chkPD PDt F) = true) :
    ∀ u < 17, chkPD PDt F u = true := by
  intro u hu
  have h : (List.range 17).all (chkPD PDt F) = true := by
    rw [show List.range 17 = [0,1,2,3,4,5] ++ ([6,7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ [15,16])))))))) by decide]
    simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; rfl
  exact List.all_eq_true.1 h u (List.mem_range.2 hu)

theorem PDt_ok : PDok PDt := PDok_of pd0 fun F hF => by
  match F, hF with
  | 0, _ => exact pd_all pd0_0 pd0_1 pd0_2 pd0_3 pd0_4 pd0_5 pd0_6 pd0_7 pd0_8 pd0_9
  | 1, _ => exact pd_all pd1_0 pd1_1 pd1_2 pd1_3 pd1_4 pd1_5 pd1_6 pd1_7 pd1_8 pd1_9
  | 2, _ => exact pd_all pd2_0 pd2_1 pd2_2 pd2_3 pd2_4 pd2_5 pd2_6 pd2_7 pd2_8 pd2_9
  | 3, _ => exact pd_all pd3_0 pd3_1 pd3_2 pd3_3 pd3_4 pd3_5 pd3_6 pd3_7 pd3_8 pd3_9
  | 4, _ => exact pd_all pd4_0 pd4_1 pd4_2 pd4_3 pd4_4 pd4_5 pd4_6 pd4_7 pd4_8 pd4_9
  | 5, _ => exact pd_all pd5_0 pd5_1 pd5_2 pd5_3 pd5_4 pd5_5 pd5_6 pd5_7 pd5_8 pd5_9
  | 6, _ => exact pd_all pd6_0 pd6_1 pd6_2 pd6_3 pd6_4 pd6_5 pd6_6 pd6_7 pd6_8 pd6_9
  | 7, _ => exact pd_all pd7_0 pd7_1 pd7_2 pd7_3 pd7_4 pd7_5 pd7_6 pd7_7 pd7_8 pd7_9
  | 8, _ => exact pd_all pd8_0 pd8_1 pd8_2 pd8_3 pd8_4 pd8_5 pd8_6 pd8_7 pd8_8 pd8_9
  | 9, _ => exact pd_all pd9_0 pd9_1 pd9_2 pd9_3 pd9_4 pd9_5 pd9_6 pd9_7 pd9_8 pd9_9
  | 10, _ => exact pd_all pd10_0 pd10_1 pd10_2 pd10_3 pd10_4 pd10_5 pd10_6 pd10_7 pd10_8 pd10_9
  | 11, _ => exact pd_all pd11_0 pd11_1 pd11_2 pd11_3 pd11_4 pd11_5 pd11_6 pd11_7 pd11_8 pd11_9
  | 12, _ => exact pd_all pd12_0 pd12_1 pd12_2 pd12_3 pd12_4 pd12_5 pd12_6 pd12_7 pd12_8 pd12_9
  | 13, _ => exact pd_all pd13_0 pd13_1 pd13_2 pd13_3 pd13_4 pd13_5 pd13_6 pd13_7 pd13_8 pd13_9
  | 14, _ => exact pd_all pd14_0 pd14_1 pd14_2 pd14_3 pd14_4 pd14_5 pd14_6 pd14_7 pd14_8 pd14_9
  | 15, _ => exact pd_all pd15_0 pd15_1 pd15_2 pd15_3 pd15_4 pd15_5 pd15_6 pd15_7 pd15_8 pd15_9
  | n + 16, h => exact absurd h (by omega)

theorem wdP_len' : wdP.length = 16 := by decide +kernel
theorem PDt_len : PDt.length ≤ 32 := Nat.le_of_ble_eq_true (by decide +kernel)

theorem X_all {X : List (List Nat)} {m : Nat} (hm : m ≤ 30) (h0 : [0,1,2,3,4,5].all (chkX PDt X m) = true)
    (h1 : [6,7,8,9,10,11].all (chkX PDt X m) = true) (h2 : [12,13,14,15,16].all (chkX PDt X m) = true) : XOk X m := by
  apply XOk_of PDt_ok PDt_len wdP_len' hm
  intro s hs
  have h : (List.range 17).all (chkX PDt X m) = true := by
    rw [show List.range 17 = [0,1,2,3,4,5] ++ ([6,7,8,9,10,11] ++ [12,13,14,15,16]) by decide, List.all_append,
      List.all_append, h0, h1, h2]; rfl
  exact List.all_eq_true.1 h s (List.mem_range.2 hs)

/-! ## Groups of vectors -/

/-- Five vectors with `q.1` classes. -/
def vch (q : Nat × Nat) : List Nat := ((vsl q.1).drop (5 * q.2)).take 5

noncomputable def chkG (X : List (List Nat)) (m : Nat) (qs : List (Nat × Nat)) : Bool := qs.all fun q => (vch q).all (chkV X m q.1)

theorem chkG_app {X : List (List Nat)} {m : Nat} {q r : List (Nat × Nat)} (h : chkG X m q = true) (h' : chkG X m r = true) : chkG X m (q ++ r) = true := by
  unfold chkG at *; rw [List.all_append, h, h']; rfl

/-- Every vector occurs. -/
def cover (m : Nat) (qs : List (Nat × Nat)) : Bool :=
  (List.range 225).all fun v => !(Nat.ble (m + sz v) 30) || qs.any fun q => Nat.beq q.1 (sz v) && (vch q).any (Nat.beq v)

theorem chkG_ok {X : List (List Nat)} {m : Nat} {qs : List (Nat × Nat)} (h : chkG X m qs = true) (hc : cover m qs = true) :
    ∀ v < 225, m + sz v ≤ 30 → chkV X m (sz v) v = true := by
  intro v hv hm
  have h1 := List.all_eq_true.1 hc v (List.mem_range.2 hv)
  rw [Nat.ble_eq_true_of_le hm] at h1
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff] at h1
  obtain ⟨q, hq, e1, w, hw, rfl⟩ := h1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h q hq) v hw
  rwa [e1] at h2

end Chess.R5.T
