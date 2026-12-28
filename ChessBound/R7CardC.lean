import ChessBound.R7Card3
/-!
# Castling: boards with rooks on given squares

A castling right fixes the squares of the king and of one or two rooks. `mw`, `mb`: squares of the rooks of `M` and `D`. The rooks are marked men as in
`R7Card3`: no class at the kings, no weight, but they count for the promoted men. The checks are those of `R5` (`okL`): only neighbouring squares and
knights at `D`'s king, at most one checker. One run with one state for each pair of kings.
-/

namespace Chess.R7
open Count R5 R6 DC

/-! ## The table -/

/-- The rooks as officers without a class; the flag is the color of the square. -/
def rkL (rw rb : List Bool) : List (Of × Piece) :=
  rw.map (fun x => (⟨.n, .n, x⟩, ⟨.white, .rook⟩)) ++ rb.map fun x => (⟨.n, .n, x⟩, ⟨.black, .rook⟩)

/-- Number of ways to choose the pieces of the officers `l` if there are the rooks `rk` too. -/
def NNR (a b f : Nat) (l : List Of) (rk : List (Of × Piece)) : Nat :=
  S (pi (l.map fun _ => Lt)) fun τ => if okL a b f (l ++ rk.map (·.1)) (τ ++ rk.map (·.2)) then 1 else 0

/-- TABLE SIDE, castling: `nw` rooks of `M` and `nb` rooks of `D` on given squares; `C` contains the factor for `nw`, `nb` and counts all officers. -/
def TabR (tm td nw nb : Nat) (C : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (l : List Of) (rw rb : List Bool) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6 c l → rw.length = nw → rb.length = nb → l.length + (nw + nb) + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NNR a b f l (rkL rw rb) * 16 * 2 ^ 20 * 512 ^ l.length ≤ C (l.length + (nw + nb)) a b f * wt62 l * (16 + 3 * bad6 l)

/-! ## Weights -/

/-- Contents of the squares: 1 for a rook. -/
def codeR (mks : List (Nat × Nat)) (f r : Nat) : Nat := if (f, r) ∈ mks then 1 else 0
theorem code_oneR {mks : List (Nat × Nat)} {f r : Nat} : codeR mks f r = 1 ↔ (f, r) ∈ mks := by unfold codeR; split <;> simp [*]

/-- Files of the run for the values. -/
def fileR (mks : List (Nat × Nat)) (F R df dr : Nat) : Nat → Fr := file1 F R df dr (cellE2 df dr) (ofW2 df dr) (codeR mks)
/-- Files of the run for the bad shapes. -/
def fileRB (mks : List (Nat × Nat)) (F R df dr e z : Nat) : Nat → Fr := file1 F R df dr (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks)

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat}

theorem gAR_ge {mks : List (Nat × Nat)} (h : Shp u F R df dr) (hm : Mks u mks) :
    EwP F R df dr * (wt62 (ofl62 u F R df dr mks) * 512 ^ mks.length) ≤
      gA1 u F R (cellE2 df dr) (ofW2 df dr) (codeR mks) * 64 ^ offs u 8 := by
  rw [← wmk_prod hm]
  refine PP_ge (g := gw1 u F R (cellE2 df dr) (ofW2 df dr) (codeR mks)) fun f hf r hr => ?_
  by_cases hc : codeR mks f r = 1
  · have hmem := code_oneR.1 hc
    have hu : u f r = .m := by
      have : (f, r) ∈ opos u := hm.perm.subset (List.mem_append_right _ hmem)
      exact (mem_opos this).2.2
    have e0 : gw1 u F R (cellE2 df dr) (ofW2 df dr) (codeR mks) f r = 8 * cellE2 df dr f r := by unfold gw1; exact ite_eq_left hc
    have hk : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
      rintro (h1 | h1)
      · rw [(h.king f hf r hr).2 h1] at hu; cases hu
      · rw [(h.other f hf r hr).2 h1] at hu; cases hu
    rw [e0]
    unfold eK7 wmk
    rw [ite_eq_right hk, ite_eq_left hu, ite_eq_left hmem]
    simp only [R5.mm, hu, ite_true, Nat.pow_one]; omega
  · have e0 : gw1 u F R (cellE2 df dr) (ofW2 df dr) (codeR mks) f r = gwt u F R f r (cellE2 df dr f r) (ofW2 df dr f r) := by
      unfold gw1; exact ite_eq_right hc
    rw [e0]
    refine gwt_ge h hf hr fun _ => ?_
    unfold wmk
    rw [ite_eq_right fun h => hc (code_oneR.2 h)]
    exact ofW2_ge _ _ _ _ _


/-- Weight of an officer in the bad run, times `64 z` for each officer; marked ones have `512 z`. -/
theorem gBR_ge {mks : List (Nat × Nat)} {e z : Nat} (h : Shp u F R df dr) (hm : Mks u mks) (hz : 2 ≤ z) :
    EwB F R df dr e * (wt62 (ofl62 u F R df dr mks) * 512 ^ mks.length) * bad6 (ofl62 u F R df dr mks) * z ≤
      2 * gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks) * 64 ^ offs u 8 := by
  let w := fun p : Nat × Nat => if p ∈ mks then 512 * z else wM (mcls u F R p.1 p.2) * wD2 (dcls df dr p.1 p.2) * bet7 z (mcls u F R p.1 p.2) (dcls df dr p.1 p.2)
  have h1 : EwB F R df dr e * ((opos u).map w).prod ≤
      gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks) * (64 * z) ^ offs u 8 := by
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks)) fun f hf r hr => ?_
    by_cases hc : codeR mks f r = 1
    · have hmem := code_oneR.1 hc
      have hu : u f r = .m := (mem_opos (hm.perm.subset (List.mem_append_right _ hmem) : (f, r) ∈ opos u)).2.2
      have e0 : gw1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks) f r = 8 * e := by unfold gw1; exact ite_eq_left hc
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
    · have e0 : gw1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks) f r = gwt u F R f r e (Wb2 e z (dcls df dr f r)) := by
        unfold gw1; exact ite_eq_right hc
      rw [e0]
      refine gwt_ge h hf hr fun _ => ?_
      simp only [w]
      rw [ite_eq_right fun h => hc (code_oneR.2 h)]
      exact ceil_ge _ (by omega : 0 < 64 * z)
  have h2 : ((opos u).map w).prod = wt62 (ofl62 u F R df dr mks) * ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod * (512 * z) ^ mks.length := by
    rw [← prod_perm (hm.perm.map w), List.map_append, List.prod_append]
    congr 1
    · have : ((opos u).filter fun p => decide (p ∉ mks)).map w = ((opos u).filter fun p => decide (p ∉ mks)).map fun p =>
          wM (mcls u F R p.1 p.2) * wD2 (dcls df dr p.1 p.2) * bet7 z (mcls u F R p.1 p.2) (dcls df dr p.1 p.2) := by
        apply List.map_congr_left; intro p hp
        exact ite_eq_right (of_decide_eq_true (List.mem_filter.1 hp).2)
      rw [this]
      unfold wt62 ofl62
      rw [List.map_map, List.map_map]
      generalize (opos u).filter (fun p => decide (p ∉ mks)) = l
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.prod_cons, ih, Function.comp]; ac_rfl
    · exact prod_const _ _ _ fun p hp => ite_eq_left hp
  have h3 := bad_le hz (ofl62 u F R df dr mks)
  have h4 := len62 (F := F) (R := R) (df := df) (dr := dr) hm
  rw [h2] at h1
  generalize gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks) = G at h1 ⊢
  generalize ((ofl62 u F R df dr mks).map fun x => bet7 z x.m x.d).prod = A at h1 h3
  generalize bad6 (ofl62 u F R df dr mks) = B at h3 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  generalize wt62 (ofl62 u F R df dr mks) = W at h1 ⊢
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

/-! ## One shape -/

/-- The rooks stand on their squares. -/
structure Rks (mw mb : List (Nat × Nat)) (b : Board) : Prop where
  w : ∀ p ∈ mw, p.1 < 8 ∧ p.2 < 8 ∧ b (qs p.1 p.2) = some ⟨.white, .rook⟩
  b : ∀ p ∈ mb, p.1 < 8 ∧ p.2 < 8 ∧ b (qs p.1 p.2) = some ⟨.black, .rook⟩

/-- The rooks for the table. -/
def rkM (mw mb : List (Nat × Nat)) : List (Of × Piece) := rkL (mw.map drk) (mb.map drk)

theorem mem_opos_of {u : Nat → Nat → Sh} {f r : Nat} (hf : f < 8) (hr : r < 8) (h : u f r = .m) : (f, r) ∈ opos u := by
  unfold opos
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨f, hf, r, hr, by rw [ite_eq_left h]⟩

section
variable {mw mb : List (Nat × Nat)} {b : Board}

theorem Rks.mem (h : Rks mw mb b) : ∀ p ∈ mw ++ mb, p ∈ opos (ub b) ∧ pcAt b p = if p ∈ mw then ⟨.white, .rook⟩ else ⟨.black, .rook⟩ := by
  intro p hp
  by_cases h1 : p ∈ mw
  · obtain ⟨a, c, d⟩ := h.w p h1
    refine ⟨mem_opos_of a c (by unfold ub; rw [d]; rfl), ?_⟩
    rw [ite_eq_left h1]; unfold pcAt; rw [d]; rfl
  · obtain ⟨a, c, d⟩ := h.b p ((List.mem_append.1 hp).resolve_left h1)
    refine ⟨mem_opos_of a c (by unfold ub; rw [d]; rfl), ?_⟩
    rw [ite_eq_right h1]; unfold pcAt; rw [d]; rfl

theorem Rks.mks (h : Rks mw mb b) (hn : (mw ++ mb).Nodup) : Mks (ub b) (mw ++ mb) := by
  constructor
  have h1 : ((opos (ub b)).filter fun p => decide (p ∈ mw ++ mb)).Perm (mw ++ mb) := by
    refine (List.perm_ext_iff_of_nodup ((opos_nodup _).sublist List.filter_sublist) hn).2 fun p => ?_
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hp => ⟨(h.mem p hp).1, hp⟩⟩
  have h2 := List.filter_append_perm (fun p => decide (p ∈ mw ++ mb)) (opos (ub b))
  have e : (opos (ub b)).filter (fun p => !decide (p ∈ mw ++ mb)) = (opos (ub b)).filter fun p => decide (p ∉ mw ++ mb) := by
    apply List.filter_congr; intro p _; exact decide_not.symm
  rw [e] at h2
  exact (List.perm_append_comm.trans ((h1.symm.append_right _))).trans h2

/-- Pieces of the other officers. -/
def tauR (mks : List (Nat × Nat)) (b : Board) : List Piece := ((opos (ub b)).filter fun p => decide (p ∉ mks)).map (pcAt b)

theorem rkM_eq (h : Rks mw mb b) (hn : (mw ++ mb).Nodup) : rkM mw mb = (mw ++ mb).map fun p => ((⟨.n, .n, drk p⟩ : Of), pcAt b p) := by
  unfold rkM rkL
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left; intro p hp
    simp only [Function.comp]
    rw [(h.mem p (List.mem_append_left _ hp)).2, ite_eq_left hp]
  · apply List.map_congr_left; intro p hp
    simp only [Function.comp]
    rw [(h.mem p (List.mem_append_right _ hp)).2, ite_eq_right fun h1 => (List.nodup_append.1 hn).2.2 p h1 p hp rfl]

theorem okR_board {F R df dr : Nat} (hn : Nrm b) (hk : Kg b F R df dr) (h : Rks mw mb b) (hd : (mw ++ mb).Nodup) :
    okL (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl62 (ub b) F R df dr (mw ++ mb) ++ (rkM mw mb).map (·.1))
      (tauR (mw ++ mb) b ++ (rkM mw mb).map (·.2)) = true := by
  have h0 := okL_board hn hk
  have hz : (ofl (ub b) F R df dr).zip (tau b) = (opos (ub b)).map fun p =>
      ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    unfold ofl tau; rw [List.zip_map']
  have hp := (h.mks hd).perm
  have hz2 : (ofl62 (ub b) F R df dr (mw ++ mb) ++ (rkM mw mb).map (·.1)).zip (tauR (mw ++ mb) b ++ (rkM mw mb).map (·.2)) =
      (((opos (ub b)).filter fun p => decide (p ∉ mw ++ mb)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) ++
      (mw ++ mb).map fun p => ((⟨.n, .n, drk p⟩ : Of), pcAt b p) := by
    rw [List.zip_append (by unfold ofl62 tauR; rw [List.length_map, List.length_map])]
    congr 1
    · unfold ofl62 tauR; rw [List.zip_map']
    · rw [rkM_eq h hd, List.map_map, List.map_map, List.zip_map']; rfl
  have hl : (ofl62 (ub b) F R df dr (mw ++ mb) ++ (rkM mw mb).map (·.1)).length = (ofl (ub b) F R df dr).length := by
    have := hp.length_eq
    rw [List.length_append] at this
    rw [rkM_eq h hd]
    unfold ofl62 ofl
    simp only [List.length_append, List.length_map] at this ⊢
    exact this
  have hexc : ∀ c, exL c ((((opos (ub b)).filter fun p => decide (p ∉ mw ++ mb)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) ++
        (mw ++ mb).map fun p => ((⟨.n, .n, drk p⟩ : Of), pcAt b p)) =
      exL c ((opos (ub b)).map fun p => ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) := by
    intro c
    rw [exL_exB, exL_exB]
    apply exB_perm
    have := hp.map fun p => (drk p, pcAt b p)
    rw [List.map_append] at this
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    exact this
  unfold okL at h0 ⊢
  dsimp only at h0 ⊢
  rw [hz] at h0
  rw [hz2, hl]
  simp only [Bool.and_eq_true] at h0 ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h0
  rw [hexc, hexc]
  refine ⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩
  · rw [List.all_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true] at h1 ⊢
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact h1 _ (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
    · rw [List.all_eq_true]; intro y hy
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
      simp [hits]
  · refine Nat.ble_eq_true_of_le (Nat.le_trans ?_ (Nat.le_of_ble_eq_true h2))
    rw [List.countP_append]
    have e0 : ((mw ++ mb).map fun p => ((⟨.n, .n, drk p⟩ : Of), pcAt b p)).countP (fun y => decide (y.2.color = .white) && hits y.1.d y.2.kind) = 0 := by
      rw [List.countP_eq_zero]; intro y hy
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
      simp [hits]
    rw [e0, Nat.add_zero]
    exact (List.filter_sublist.map _).countP_le

theorem shapeR {F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hT : TabR (ktyp F R) (ktyp df dr) mw.length mb.length C)
    (hE : EndOK C h Z) (hz : 2 ≤ z) (hn : Nrm b) (hk : Kg b F R df dr) (hr : Rks mw mb b) (hd : (mw ++ mb).Nodup) :
    NNR (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl62 (ub b) F R df dr (mw ++ mb)) (rkM mw mb) *
        (16 * 2 ^ 20 * Z * z * EwP F R df dr * EwB F R df dr e) ≤
      16 * z * EwB F R df dr e * (gA1 (ub b) F R (cellE2 df dr) (ofW2 df dr) (codeR (mw ++ mb)) * Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) +
      6 * EwP F R df dr * (gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR (mw ++ mb)) *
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
    C ((ofl62 (ub b) F R df dr (mw ++ mb)).length + _) _ _ _ * wt62 (ofl62 (ub b) F R df dr (mw ++ mb)) *
      (16 + 3 * bad6 (ofl62 (ub b) F R df dr (mw ++ mb))) at ht
  rw [hl2] at ht
  rw [d8]
  have h1 := gAR_ge hs hmk
  have h2 := gBR_ge (e := e) hs hmk hz
  have h3 := hE (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
  generalize gA1 (ub b) F R (cellE2 df dr) (ofW2 df dr) (codeR (mw ++ mb)) = G at h1 ⊢
  generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR (mw ++ mb)) = B at h2 ⊢
  generalize EwP F R df dr = E at h1 ⊢
  generalize EwB F R df dr e = E' at h2 ⊢
  generalize bad6 (ofl62 (ub b) F R df dr (mw ++ mb)) = y at ht h2
  generalize NNR _ _ _ _ _ = x at ht ⊢
  generalize C _ _ _ _ = c at ht h3
  generalize h _ _ _ _ = v at h3 ⊢
  generalize offs (ub b) 8 = n at h1 h2 h3 hlen
  generalize (mw ++ mb).length = k at h1 h2 hlen
  generalize (ofl62 (ub b) F R df dr (mw ++ mb)).length = m at ht hlen
  have hW : 512 ^ m * 512 ^ k = 512 ^ n := by rw [← Nat.pow_add, hlen]
  generalize wt62 (ofl62 (ub b) F R df dr (mw ++ mb)) = w at ht h1 h2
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

/-! ## The count -/

/-- Boards in normal form with the kings and the rooks on these squares. -/
def PosR (mw mb : List (Nat × Nat)) (F R df dr : Nat) (b : Board) : Prop := Nrm b ∧ Kg b F R df dr ∧ Rks mw mb b

theorem code_injR {b' : Board} (hq : Rks mw mb b) (hq' : Rks mw mb b') (h1 : cols (ub b) = cols (ub b'))
    (h2 : tauR (mw ++ mb) b = tauR (mw ++ mb) b') : b = b' := by
  have hu : ∀ f < 8, ∀ r < 8, ub b f r = ub b' f r := by
    intro f hf r hr; rw [← ofCols_eq (ub b) hf hr, h1, ofCols_eq (ub b') hf hr]
  funext s
  obtain ⟨f, hf, r, hr, rfl⟩ := qs_surj s
  have h4 := hu f hf r hr
  by_cases hm : ub b' f r = .m
  · have hp := mem_opos_of hf hr hm
    have a1 := (pcAt_mem (p := (f, r)) (h4.trans hm)).1
    have a2 := (pcAt_mem (p := (f, r)) hm).1
    simp only at a1 a2
    rw [a1, a2]
    by_cases hk : (f, r) ∈ mw ++ mb
    · rw [(hq.mem _ hk).2, (hq'.mem _ hk).2]
    · unfold tauR at h2
      rw [opos_congr hu] at h2
      have := List.map_inj_left.1 h2 (f, r) (List.mem_filter.2 ⟨hp, by simpa using hk⟩)
      rw [this]
  · exact shOf_cases h4 hm

theorem pairR {F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hd : (mw ++ mb).Nodup)
    (hT : TabR (ktyp F R) (ktyp df dr) mw.length mb.length C) (hE : EndOK C h Z) (hz : 2 ≤ z) (he : 0 < e) (hZ : 0 < Z) {X Y : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv h) (fileR (mw ++ mb) F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv h) (fileRB (mw ++ mb) F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y) :
    CardLE (PosR mw mb F R df dr) ((16 * z * EwB F R df dr e * X + 6 * EwP F R df dr * Y) /
      (16 * 2 ^ 20 * Z * z * EwP F R df dr * EwB F R df dr e)) := by
  classical
  let D := 16 * 2 ^ 20 * Z * z * EwP F R df dr * EwB F R df dr e
  have hD : 0 < D := by
    have p2 : 0 < EwB F R df dr e := PP_pos fun f r => by
      unfold eK7; split
      · decide
      · exact he
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hZ) (by omega)) (EwP_pos _ _ _ _)) p2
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
      gA1 (ub hl.choose) F R (cellE2 df dr) (ofW2 df dr) (codeR mks) * Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gY : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosR mw mb F R df dr b ∧ cols (ub b) = l then
      gA1 (ub hl.choose) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks) *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have hfit : ∀ b, PosR mw mb F R df dr b → ∀ f < 8, ∀ r < 8, fitC (codeR mks f r) (ub b f r) := by
    intro b hb f _ r _
    unfold codeR
    by_cases hm : (f, r) ∈ mks
    · rw [ite_eq_left hm]; exact (mem_opos (hb.2.2.mem _ hm).1).2.2
    · rw [ite_eq_right hm]; trivial
  have s1 := shapes1 F R df dr (cellE2 df dr) (ofW2 df dr) (codeR mks) (fun f r => rfl) (Hv h) valid gX fun l _ hv => by
    have hl := of_decide_eq_true hv
    refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, hfit _ hl.choose_spec.1, ?_⟩
    simp only [gX, hl, dite_true]; exact Nat.le_refl _
  have s2 := shapes1 F R df dr (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (codeR mks) (fun f r => Wb2_g _ _ _) (Hv h) valid gY
    fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, hfit _ hl.choose_spec.1, ?_⟩
      simp only [gY, hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ l, (if valid l = true then NNR (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol l) (rkM mw mb) * D else 0) ≤
      16 * z * EwB F R df dr e * (if valid l = true then gX l else 0) + 6 * EwP F R df dr * (if valid l = true then gY l else 0) := by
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
      exact shapeR hT hE hz hb.1.1 hb.1.2.1 hb.1.2.2 hd
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun l _ => h3 l) ?_
  rw [S_add, S_mul_left, S_mul_left]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans s1 hX)) (Nat.mul_le_mul_left _ (Nat.le_trans s2 hY))
end

end Chess.R7
