import ChessBound.R7Castle
import ChessBound.R7Pairs
/-!
# Castling with the weights 56/64 and 60/64 at `D`'s king

`TabR` of `R7CardC` uses the weights `wt62`, which are meant for shapes with two marked men; for castling it is FALSE with the factors in use (counterexample of
the table side). This module contains the correct statement `TabW`, `Tab3W` with the weights `wtR` and the runs for it. `TabR`, `Tab3` and the factors `rkE7`,
`rkI7` of `R7Cfg` are not used any more; they stay only because the certificates of the machines import these modules.
-/

namespace Chess.R7
open Count R5 R6 DC

/-! ## The table -/

/-- Weight of a class at `D`'s king, times 64. -/
def wDR : Fl → Nat | .n => 64 | .h => 60 | _ => 56
def wtR (l : List Of) : Nat := (l.map fun x => wM x.m * wDR x.d).prod

/-- TABLE SIDE, castling: `nw` rooks of `M` and `nb` rooks of `D` on given squares; `C` contains the factor for `nw`, `nb` and counts all officers. -/
def TabW (tm td nw nb : Nat) (C : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (l : List Of) (rw rb : List Bool) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6 c l → rw.length = nw → rb.length = nb → l.length + (nw + nb) + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NNR a b f l (rkL rw rb) * 16 * 2 ^ 20 * 512 ^ l.length ≤ C (l.length + (nw + nb)) a b f * wtR l * (16 + 3 * bad6 l)

/-- `L`: factors by the numbers of the rooks of `M` and `D` and of the officers. -/
def Tab3W (lo hi : Nat) (L : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → ∀ nw < 3, ∀ nb < 3, 0 < nw + nb → TabW tm td nw nb fun n a b f => facL L nw nb n * c n a b f

/-- Factors for castling, machine `E`, times `2 ^ 20`: rooks of `M`, rooks of `D`, number of officers (`castle_factors_int.txt`). -/
def rkEW : List (List (List Nat)) :=
  [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 104859, 124508, 134637, 140210, 148731, 156058, 161313, 169097, 175400, 179815, 187974, 189948, 194241, 196117, 196989, 191599, 184874, 178268, 196130, 190269, 184418, 178528, 174769, 170039, 165478, 159513],
    [0, 0, 13619, 14796, 16169, 17616, 19082, 20586, 21959, 23352, 24653, 25829, 26934, 28031, 29107, 29775, 28382, 25442, 23671, 25854, 24674, 23515, 22515, 21580, 20684, 19724, 18615]],
   [[0, 104859, 124508, 136959, 144869, 148659, 152123, 152765, 156704, 157713, 155394, 154794, 154222, 158737, 162612, 165473, 166769, 164014, 156040, 185335, 174376, 167307, 161076, 155978, 151579, 147989, 145697],
    [0, 0, 13619, 16251, 18428, 20420, 22199, 23553, 25148, 26441, 27563, 29295, 29635, 29605, 29431, 28956, 26876, 25365, 24226, 26643, 25374, 24374, 23445, 22668, 21921, 21297, 20845],
    [0, 0, 0, 1779, 1947, 2220, 2491, 2726, 3025, 3326, 3599, 3704, 3889, 3921, 3864, 3801, 3683, 3360, 3164, 3411, 3220, 3070, 2956, 2847, 2734, 2632, 2512]],
   [[0, 0, 13619, 15796, 17027, 17458, 17898, 18227, 18715, 19253, 19777, 20436, 21588, 22991, 24164, 25099, 24342, 21967, 20202, 20625, 19153, 18278, 17616, 17130, 16704, 16477, 16048],
    [0, 0, 0, 1779, 2022, 2200, 2392, 2453, 2550, 2630, 2682, 2735, 2739, 2726, 2740, 2778, 2860, 2846, 2614, 2974, 2775, 2661, 2570, 2516, 2470, 2417, 2335],
    [0, 0, 0, 0, 245, 250, 261, 285, 298, 309, 332, 350, 365, 368, 353, 335, 325, 313, 308, 337, 327, 317, 310, 306, 299, 293, 291]]]

/-- Factors for castling, machine `I`, times `2 ^ 20`: rooks of `M`, rooks of `D`, number of officers (`castle_factors_int.txt`). -/
def rkIW : List (List (List Nat)) :=
  [[[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 104859, 119839, 125491, 129709, 134463, 140257, 145039, 151701, 157886, 159599, 161370, 160585, 159748, 159018, 158232, 158533, 152593, 149308, 170088, 166221, 162241, 157753, 154180, 150641, 147436, 142379],
    [0, 0, 13109, 13816, 14685, 15501, 16334, 17222, 18262, 18924, 19939, 20983, 22011, 22948, 23564, 23789, 22743, 20485, 19893, 22162, 21133, 20369, 19765, 19063, 18368, 17584, 16622]],
   [[0, 104859, 119839, 127655, 134020, 135873, 138482, 138853, 138848, 141227, 142027, 142918, 147306, 151603, 155620, 159150, 157962, 153084, 146019, 172145, 160680, 153223, 147038, 141851, 137167, 133442, 131011],
    [0, 0, 13109, 15147, 17048, 18284, 19647, 21019, 22468, 23742, 24470, 25350, 25878, 25661, 25235, 24316, 22770, 21696, 21001, 23698, 22800, 21939, 21144, 20437, 19770, 19175, 18761],
    [0, 0, 0, 1658, 1802, 1977, 2185, 2407, 2617, 2890, 3101, 3244, 3167, 3209, 3156, 3105, 3062, 2879, 2719, 3018, 2870, 2743, 2643, 2555, 2459, 2371, 2265]],
   [[0, 0, 13109, 15075, 16195, 16526, 16974, 17408, 17874, 18395, 18969, 19715, 20737, 22030, 23275, 24145, 23056, 20614, 18911, 19373, 17833, 16896, 16231, 15713, 15220, 14871, 14542],
    [0, 0, 0, 1658, 1923, 2082, 2154, 2295, 2362, 2446, 2530, 2567, 2609, 2586, 2591, 2629, 2670, 2656, 2465, 2792, 2583, 2462, 2367, 2308, 2253, 2193, 2115],
    [0, 0, 0, 0, 227, 224, 238, 250, 267, 282, 299, 314, 323, 321, 313, 297, 293, 285, 278, 305, 300, 290, 284, 279, 271, 266, 264]]]

/-! ## Weights -/

/-- Factor of a cell; the weights become whole numbers. -/
def cellER (df dr f r : Nat) : Nat := match dcls df dr f r with | .n => 1 | .h => 16 | _ => 8
/-- Weight of an officer that is not marked, with the factor of its cell, times 8. -/
def ofWR (df dr f r : Nat) (m : Fl) : Nat := cellER df dr f r * (wM m * wDR (dcls df dr f r)) / 64
theorem ofWR_ge (df dr f r : Nat) (m : Fl) : cellER df dr f r * (wM m * wDR (dcls df dr f r)) ≤ ofWR df dr f r m * 64 := by
  unfold ofWR cellER
  cases dcls df dr f r <;> cases m <;> decide

def EwR (F R df dr : Nat) : Nat := R5.PP (eK7 (cellER df dr) F R df dr)
theorem EwR_pos (F R df dr : Nat) : 0 < EwR F R df dr := PP_pos fun f r => by
  unfold eK7; split
  · decide
  · unfold cellER; split <;> decide

/-- Weight of an officer times 512, marked ones have weight 1. -/
def wmkR (u : Nat → Nat → Sh) (F R df dr : Nat) (mks : List (Nat × Nat)) (p : Nat × Nat) : Nat :=
  if p ∈ mks then 512 else wM (mcls u F R p.1 p.2) * wDR (dcls df dr p.1 p.2)

/-- Weight of an officer in the run for the bad shapes. -/
def WbR (e z : Nat) (d m : Fl) : Nat := (e * (wM m * wDR d * bet7 z m d) + (64 * z - 1)) / (64 * z)
theorem WbR_g (e z : Nat) (d : Fl) : WbR e z d .g = WbR e z d .o := by cases d <;> rfl

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat} {mks : List (Nat × Nat)}
theorem wmkR_prod (hm : Mks u mks) : ((opos u).map (wmkR u F R df dr mks)).prod = wtR (ofl62 u F R df dr mks) * 512 ^ mks.length := by
  rw [← prod_perm (hm.perm.map (wmkR u F R df dr mks)), List.map_append, List.prod_append]
  congr 1
  · unfold wtR ofl62
    rw [List.map_map]
    congr 1
    apply List.map_congr_left; intro p hp
    have := of_decide_eq_true (List.mem_filter.1 hp).2
    unfold wmkR; rw [ite_eq_right this]; rfl
  · exact prod_const _ _ _ fun p hp => ite_eq_left hp

end

/-- Files of the run for the values. -/
def fileW (mks : List (Nat × Nat)) (F R df dr : Nat) : Nat → Fr := file1 F R df dr (cellER df dr) (ofWR df dr) (codeR mks)
/-- Files of the run for the bad shapes. -/
def fileWB (mks : List (Nat × Nat)) (F R df dr e z : Nat) : Nat → Fr := file1 F R df dr (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks)

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat}

theorem gAW_ge {mks : List (Nat × Nat)} (h : Shp u F R df dr) (hm : Mks u mks) :
    EwR F R df dr * (wtR (ofl62 u F R df dr mks) * 512 ^ mks.length) ≤
      gA1 u F R (cellER df dr) (ofWR df dr) (codeR mks) * 64 ^ offs u 8 := by
  rw [← wmkR_prod hm]
  refine PP_ge (g := gw1 u F R (cellER df dr) (ofWR df dr) (codeR mks)) fun f hf r hr => ?_
  by_cases hc : codeR mks f r = 1
  · have hmem := code_oneR.1 hc
    have hu : u f r = .m := by
      have : (f, r) ∈ opos u := hm.perm.subset (List.mem_append_right _ hmem)
      exact (mem_opos this).2.2
    have e0 : gw1 u F R (cellER df dr) (ofWR df dr) (codeR mks) f r = 8 * cellER df dr f r := by unfold gw1; exact ite_eq_left hc
    have hk : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
      rintro (h1 | h1)
      · rw [(h.king f hf r hr).2 h1] at hu; cases hu
      · rw [(h.other f hf r hr).2 h1] at hu; cases hu
    rw [e0]
    unfold eK7 wmkR
    rw [ite_eq_right hk, ite_eq_left hu, ite_eq_left hmem]
    simp only [R5.mm, hu, ite_true, Nat.pow_one]; omega
  · have e0 : gw1 u F R (cellER df dr) (ofWR df dr) (codeR mks) f r = gwt u F R f r (cellER df dr f r) (ofWR df dr f r) := by
      unfold gw1; exact ite_eq_right hc
    rw [e0]
    refine gwt_ge h hf hr fun _ => ?_
    unfold wmkR
    rw [ite_eq_right fun h => hc (code_oneR.2 h)]
    exact ofWR_ge _ _ _ _ _


/-- Weight of an officer in the bad run, times `64 z` for each officer; marked ones have `512 z`. -/
theorem gBW_ge {mks : List (Nat × Nat)} {e z : Nat} (h : Shp u F R df dr) (hm : Mks u mks) (hz : 2 ≤ z) :
    EwB F R df dr e * (wtR (ofl62 u F R df dr mks) * 512 ^ mks.length) * bad6 (ofl62 u F R df dr mks) * z ≤
      2 * gA1 u F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks) * 64 ^ offs u 8 := by
  let w := fun p : Nat × Nat => if p ∈ mks then 512 * z else wM (mcls u F R p.1 p.2) * wDR (dcls df dr p.1 p.2) * bet7 z (mcls u F R p.1 p.2) (dcls df dr p.1 p.2)
  have h1 : EwB F R df dr e * ((opos u).map w).prod ≤
      gA1 u F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks) * (64 * z) ^ offs u 8 := by
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks)) fun f hf r hr => ?_
    by_cases hc : codeR mks f r = 1
    · have hmem := code_oneR.1 hc
      have hu : u f r = .m := (mem_opos (hm.perm.subset (List.mem_append_right _ hmem) : (f, r) ∈ opos u)).2.2
      have e0 : gw1 u F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks) f r = 8 * e := by unfold gw1; exact ite_eq_left hc
      have hk : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
        rintro (h1 | h1)
        · rw [(h.king f hf r hr).2 h1] at hu; cases hu
        · rw [(h.other f hf r hr).2 h1] at hu; cases hu
      rw [e0]
      unfold eK7
      simp only [w]
      rw [ite_eq_right hk, ite_eq_left hu, ite_eq_left hmem]
      simp only [R5.mm, hu, ite_true, Nat.pow_one]
      exact Nat.le_of_eq (by rw [show (512 : Nat) = 8 * 64 from rfl]; ac_rfl)
    · have e0 : gw1 u F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks) f r = gwt u F R f r e (WbR e z (dcls df dr f r)) := by
        unfold gw1; exact ite_eq_right hc
      rw [e0]
      refine gwt_ge h hf hr fun _ => ?_
      simp only [w]
      rw [ite_eq_right fun h => hc (code_oneR.2 h)]
      exact ceil_ge _ (by omega : 0 < 64 * z)
  have h2 : ((opos u).map w).prod = wtR (ofl62 u F R df dr mks) * ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod * (512 * z) ^ mks.length := by
    rw [← prod_perm (hm.perm.map w), List.map_append, List.prod_append]
    congr 1
    · have : ((opos u).filter fun p => decide (p ∉ mks)).map w = ((opos u).filter fun p => decide (p ∉ mks)).map fun p =>
          wM (mcls u F R p.1 p.2) * wDR (dcls df dr p.1 p.2) * bet7 z (mcls u F R p.1 p.2) (dcls df dr p.1 p.2) := by
        apply List.map_congr_left; intro p hp
        exact ite_eq_right (of_decide_eq_true (List.mem_filter.1 hp).2)
      rw [this]
      unfold wtR ofl62
      rw [List.map_map, List.map_map]
      generalize (opos u).filter (fun p => decide (p ∉ mks)) = l
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.prod_cons, ih, Function.comp]; ac_rfl
    · exact prod_const _ _ _ fun p hp => ite_eq_left hp
  have h3 := bad_le hz (ofl62 u F R df dr mks)
  have h4 := len62 (F := F) (R := R) (df := df) (dr := dr) hm
  rw [h2] at h1
  generalize gA1 u F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks) = G at h1 ⊢
  generalize ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod = A at h1 h3
  generalize bad6 (ofl62 u F R df dr mks) = B at h3 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  generalize wtR (ofl62 u F R df dr mks) = W at h1 ⊢
  generalize mks.length = m at h1 h4 ⊢
  generalize (ofl62 u F R df dr mks).length = k at h3 h4
  have hz0 : 0 < z ^ (k + m) := Nat.pow_pos (by omega)
  rw [← h4] at h1 ⊢
  apply Nat.le_of_mul_le_mul_right (c := z ^ (k + m)) _ hz0
  calc E * (W * 512 ^ m) * B * z * z ^ (k + m) = E * (W * 512 ^ m) * z ^ m * (B * z ^ (k + 1)) := by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
    _ ≤ E * (W * 512 ^ m) * z ^ m * (2 * A) := Nat.mul_le_mul_left _ h3
    _ = 2 * (E * (W * A * (512 * z) ^ m)) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 2 * (G * (64 * z) ^ (k + m)) := Nat.mul_le_mul_left _ h1
    _ = 2 * G * 64 ^ (k + m) * z ^ (k + m) := by rw [Nat.mul_pow]; ac_rfl
end

/-! ## Count -/

section
variable {mw mb : List (Nat × Nat)} {b : Board}

theorem shapeW {F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hT : TabW (ktyp F R) (ktyp df dr) mw.length mb.length C)
    (hE : EndOK C h Z) (hz : 2 ≤ z) (hn : Nrm b) (hk : Kg b F R df dr) (hr : Rks mw mb b) (hd : (mw ++ mb).Nodup) :
    NNR (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl62 (ub b) F R df dr (mw ++ mb)) (rkM mw mb) *
        (16 * 2 ^ 20 * Z * z * EwR F R df dr * EwB F R df dr e) ≤
      16 * z * EwB F R df dr e * (gA1 (ub b) F R (cellER df dr) (ofWR df dr) (codeR (mw ++ mb)) * Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) +
      6 * EwR F R df dr * (gA1 (ub b) F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR (mw ++ mb)) *
        Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) := by
  have hs := shp_board hn hk
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
  have hmk := hr.mks hd
  have hlen := len62 (F := F) (R := R) (df := df) (dr := dr) hmk
  have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 ((opos (ub b)).filter fun p => decide (p ∉ mw ++ mb)) List.filter_sublist
    (fun p => dcls df dr p.1 p.2) fun p hp c hc h => dcls_mcls (by
      rintro ⟨e1, e2⟩
      have := (mem_opos (List.mem_filter.1 hp).1).2.2
      rw [e1, e2] at this; exact d7 this) hc h
  have hl2 : (ofl62 (ub b) F R df dr (mw ++ mb)).length + (mw.length + mb.length) = offs (ub b) 8 := by rw [← List.length_append]; exact hlen
  have ht := hT _ (mw.map drk) (mb.map drk) _ _ _ _ hfc.1 hfc.2 (List.length_map _) (List.length_map _)
    (by show (ofl62 (ub b) F R df dr (mw ++ mb)).length + _ + _ + _ ≤ 30; rw [hl2]; exact d1) d2 d3 d4 d5
  change NNR _ _ _ (ofl62 (ub b) F R df dr (mw ++ mb)) (rkM mw mb) * 16 * 2 ^ 20 * 512 ^ (ofl62 (ub b) F R df dr (mw ++ mb)).length ≤
    C ((ofl62 (ub b) F R df dr (mw ++ mb)).length + _) _ _ _ * wtR (ofl62 (ub b) F R df dr (mw ++ mb)) *
      (16 + 3 * bad6 (ofl62 (ub b) F R df dr (mw ++ mb))) at ht
  rw [hl2] at ht
  rw [d8]
  have h1 := gAW_ge hs hmk
  have h2 := gBW_ge (e := e) hs hmk hz
  have h3 := hE (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
  generalize gA1 (ub b) F R (cellER df dr) (ofWR df dr) (codeR (mw ++ mb)) = G at h1 ⊢
  generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR (mw ++ mb)) = B at h2 ⊢
  generalize EwR F R df dr = E at h1 ⊢
  generalize EwB F R df dr e = E' at h2 ⊢
  generalize bad6 (ofl62 (ub b) F R df dr (mw ++ mb)) = y at ht h2
  generalize NNR _ _ _ _ _ = x at ht ⊢
  generalize C _ _ _ _ = c at ht h3
  generalize h _ _ _ _ = v at h3 ⊢
  generalize offs (ub b) 8 = n at h1 h2 h3 hlen
  generalize (mw ++ mb).length = k at h1 h2 hlen
  generalize (ofl62 (ub b) F R df dr (mw ++ mb)).length = m at ht hlen
  have hW : 512 ^ m * 512 ^ k = 512 ^ n := by rw [← Nat.pow_add, hlen]
  generalize wtR (ofl62 (ub b) F R df dr (mw ++ mb)) = w at ht h1 h2
  apply Nat.le_of_mul_le_mul_right (c := 512 ^ n) _ (Nat.pow_pos (by decide))
  have e8 : (512 : Nat) ^ n = 8 ^ n * 64 ^ n := by rw [← Nat.mul_pow]
  calc x * (16 * 2 ^ 20 * Z * z * E * E') * 512 ^ n = (x * 16 * 2 ^ 20 * 512 ^ m) * (512 ^ k * Z * z * E * E') := by rw [← hW]; ac_rfl
    _ ≤ (c * w * (16 + 3 * y)) * (512 ^ k * Z * z * E * E') := Nat.mul_le_mul_right _ ht
    _ = (c * Z) * (16 * z * E' * (E * (w * 512 ^ k)) + 3 * E * (E' * (w * 512 ^ k) * y * z)) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add]; congr 1 <;> ac_rfl
    _ ≤ (8 ^ n * v) * (16 * z * E' * (G * 64 ^ n) + 3 * E * (2 * B * 64 ^ n)) :=
        Nat.mul_le_mul h3 (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))
    _ = (16 * z * E' * (G * v) + 6 * E * (B * v)) * 512 ^ n := by
        rw [e8, Nat.mul_add, Nat.add_mul, show (6 : Nat) = 3 * 2 from rfl]; congr 1 <;> ac_rfl

theorem pairW {F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hd : (mw ++ mb).Nodup)
    (hT : TabW (ktyp F R) (ktyp df dr) mw.length mb.length C) (hE : EndOK C h Z) (hz : 2 ≤ z) (he : 0 < e) (hZ : 0 < Z) {X Y : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv h) (fileW (mw ++ mb) F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv h) (fileWB (mw ++ mb) F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y) :
    CardLE (PosR mw mb F R df dr) ((16 * z * EwB F R df dr e * X + 6 * EwR F R df dr * Y) /
      (16 * 2 ^ 20 * Z * z * EwR F R df dr * EwB F R df dr e)) := by
  classical
  let D := 16 * 2 ^ 20 * Z * z * EwR F R df dr * EwB F R df dr e
  have hD : 0 < D := by
    have p2 : 0 < EwB F R df dr e := PP_pos fun f r => by
      unfold eK7; split
      · decide
      · exact he
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hZ) (by omega)) (EwR_pos _ _ _ _)) p2
  let mks := mw ++ mb
  let valid : List (List Sh) → Bool := fun l => decide (∃ b, PosR mw mb F R df dr b ∧ cols (ub b) = l)
  let ol : List (List Sh) → List Of := fun l => ofl62 (ofCols l) F R df dr mks
  let ok : List (List Sh) → List Piece → Bool := fun l τ =>
    okL (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol l ++ (rkM mw mb).map (·.1)) (τ ++ (rkM mw mb).map (·.2))
  let L : List (List (List Sh) × List Piece) := (pi (List.replicate 8 Cols)).flatMap fun l => (pi ((ol l).map fun _ => Lt)).map fun τ => (l, τ)
  have hcols : ∀ (b : Board), PosR mw mb F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ol (cols (ub b)) = ofl62 (ub b) F R df dr mks := fun b hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl62_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.2.1.hF hb.2.1.hR _⟩
  have h1 : CardLE (PosR mw mb F R df dr) (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (cols (ub b), tauR mks b)) (fun x => valid x.1 && ok x.1 x.2) ?_ ?_
    · intro x y hx hy hxy
      exact code_injR hx.2.2 hy.2.2 (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    · intro b hb
      obtain ⟨e1, e2⟩ := hcols b hb
      refine ⟨?_, ?_⟩
      · simp only [L, List.mem_flatMap, List.mem_map]
        refine ⟨_, cols_mem _, _, ?_, rfl⟩
        rw [e2]
        unfold tauR ofl62
        rw [List.map_map]
        exact mem_pi_map _ (fun _ => Lt) _ fun p hp => (pcAt_mem (mem_opos (List.mem_filter.1 hp).1).2.2).2
      · simp only [Bool.and_eq_true, valid, ok, decide_eq_true_eq]
        refine ⟨⟨b, hb, rfl⟩, ?_⟩
        rw [e1, e2]; exact okR_board hb.1 hb.2.1 hb.2.2 hd
  refine h1.mono (fun _ h => h) ?_
  rw [Nat.le_div_iff_mul_le hD]
  have h2 : (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) * D =
      S (pi (List.replicate 8 Cols)) fun l => if valid l = true then
        NNR (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol l) (rkM mw mb) * D else 0 := by
    rw [← S_mul_right]
    simp only [L]
    rw [S_flatMap]
    apply S_congr; intro l _
    rw [S_map]
    by_cases hv : valid l = true
    · simp only [hv, Bool.true_and, ite_true]
      rw [S_mul_right]; rfl
    · have hv : valid l = false := by simpa using hv
      simp [hv, S_zero]
  rw [h2]
  let gX : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosR mw mb F R df dr b ∧ cols (ub b) = l then
      gA1 (ub hl.choose) F R (cellER df dr) (ofWR df dr) (codeR mks) * Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gY : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosR mw mb F R df dr b ∧ cols (ub b) = l then
      gA1 (ub hl.choose) F R (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks) *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have hfit : ∀ b, PosR mw mb F R df dr b → ∀ f < 8, ∀ r < 8, fitC (codeR mks f r) (ub b f r) := by
    intro b hb f _ r _
    unfold codeR
    by_cases hm : (f, r) ∈ mks
    · rw [ite_eq_left hm]; exact (mem_opos (hb.2.2.mem _ hm).1).2.2
    · rw [ite_eq_right hm]; trivial
  have s1 := shapes1 F R df dr (cellER df dr) (ofWR df dr) (codeR mks) (fun f r => rfl) (Hv h) valid gX fun l _ hv => by
    have hl := of_decide_eq_true hv
    refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, hfit _ hl.choose_spec.1, ?_⟩
    simp only [gX, hl, dite_true]; exact Nat.le_refl _
  have s2 := shapes1 F R df dr (fun _ _ => e) (fun f r => WbR e z (dcls df dr f r)) (codeR mks) (fun f r => WbR_g _ _ _) (Hv h) valid gY
    fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, hfit _ hl.choose_spec.1, ?_⟩
      simp only [gY, hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ l, (if valid l = true then NNR (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol l) (rkM mw mb) * D else 0) ≤
      16 * z * EwB F R df dr e * (if valid l = true then gX l else 0) + 6 * EwR F R df dr * (if valid l = true then gY l else 0) := by
    intro l
    by_cases hv : valid l = true
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv]
      have hl := of_decide_eq_true hv
      have hb := hl.choose_spec
      obtain ⟨e1, e2⟩ := hcols _ hb.1
      have e3 : cols (ub hl.choose) = l := hb.2
      simp only [gX, gY, hl, dite_true]
      rw [e3] at e1 e2
      rw [e1, e2]
      exact shapeW hT hE hz hb.1.1 hb.1.2.1 hb.1.2.2 hd
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun l _ => h3 l) ?_
  rw [S_add, S_mul_left, S_mul_left]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans s1 hX)) (Nat.mul_le_mul_left _ (Nat.le_trans s2 hY))
end

/-! ## Form for the programs -/

theorem Tab3W.at {lo hi : Nat} {L : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab3W lo hi L c) {tm td nw nb : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi && Nat.blt nw 3 && Nat.blt nb 3 && Nat.blt 0 (nw + nb)) = true) :
    TabW tm td nw nb fun n a b f => facL L nw nb n * c n a b f := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  exact h tm (Nat.le_of_ble_eq_true h1) td (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3) nw (Nat.le_of_ble_eq_true h4) nb
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6)

theorem S3W_pair {mw mb : List (Nat × Nat)} {F R df dr e z : Nat} {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {φ : Nat → Nat} {X Y v : Nat}
    (hT : TabW (ktyp F R) (ktyp df dr) mw.length mb.length fun n a b f => φ n * c n a b f)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileW (mw ++ mb) F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileWB (mw ++ mb) F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hs : (decide (mw ++ mb).Nodup && Nat.ble 2 z && Nat.ble 1 e) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * EwR F R df dr * Y) (v * (16 * 2 ^ 20 * 2 ^ K * z * EwR F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosR mw mb F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  exact (pairW (of_decide_eq_true h1) hT (hF_ok φ c K) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3) (Nat.two_pow_pos K) hX hY).mono
    (fun _ h => h) (div_ble hv)

end Chess.R7
