import ChessBound.R7CardE
import ChessBound.R7ShpV
/-!
# The bad shapes with the exact classes

As `R7CardE`, but the runs for the bad shapes follow the lines of `D`'s king (`R7ShpV`). They are as long as the run for the values, and much smaller
than the runs with one state if `D`'s king stands in the middle.
-/

namespace Chess.R7
open Count R5 R6

/-- Weight of an officer in the run for the color `X`. -/
def VX (X : Bool) (e z td f r : Nat) (m d : Fl) : Nat :=
  if (((f + r) % 2 == 0) == X) = true then (e * (wM m * wD td d * bet7 z m d) + (1000 * z - 1)) / (1000 * z) else (e * (wM m * wD td d) + 999) / 1000

theorem VX_ok (X : Bool) (e z td : Nat) : VOK (VX X e z td) := by
  constructor
  · intro f r d; cases d <;> rfl
  · intro d hd f r m
    cases d with
    | n => cases hd
    | h => cases hd
    | o => rfl
    | g => cases m <;> rfl

theorem VX_ge (X : Bool) (e : Nat) {z : Nat} (hz : 4 ≤ z) (td : Nat) (m d : Fl) (f r : Nat) :
    e * (wM m * wD td d * betX z X ⟨m, d, (f + r) % 2 == 0⟩) ≤ VX X e z td f r m d * (1000 * z) := by
  unfold VX betX
  by_cases hX : (((f + r) % 2 == 0) == X) = true
  · rw [ite_eq_left hX, ite_eq_left hX]
    exact ceil_ge _ (by omega : 0 < 1000 * z)
  · rw [ite_eq_right hX, ite_eq_right hX]
    calc e * (wM m * wD td d * z) = e * (wM m * wD td d) * z := by ac_rfl
      _ ≤ (e * (wM m * wD td d) + 999) / 1000 * 1000 * z := Nat.mul_le_mul_right _ (ceil_ge _ (by decide : 0 < 1000))
      _ = _ := Nat.mul_assoc _ _ _

/-- The files for the bad shapes of the color `X`. -/
def fileVX (X : Bool) (DK F R df dr td e z : Nat) : Nat → Fr := fileV (fun _ _ => e) (VX X e z td) DK F R df dr

theorem gVX_ge (X : Bool) {u : Nat → Nat → Sh} {DK F R df dr td e z : Nat} (h : Shp u F R df dr) (hz : 4 ≤ z) :
    EwB F R df dr e * wt6 td (ofl6 DK u F R df dr) * badX X (ofl6 DK u F R df dr) * z ≤
      4 * gAV (fun _ _ => e) (VX X e z td) u DK F R df dr * 1000 ^ offs u 8 := by
  have hlen : (ofl6 DK u F R df dr).length = offs u 8 := by unfold ofl6; rw [List.length_map, length_opos]
  have e1 : wt6 td (ofl6 DK u F R df dr) * ((ofl6 DK u F R df dr).map fun x => betX z X x).prod =
      ((opos u).map fun p => wM (mcls u F R p.1 p.2) * wD td (dcl6 DK u df dr p.1 p.2) * betX z X ⟨mcls u F R p.1 p.2, dcl6 DK u df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩).prod := by
    unfold wt6 ofl6
    rw [List.map_map, List.map_map]
    generalize opos u = l
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, List.prod_cons, ← ih, Function.comp]; ac_rfl
  have h1 : EwB F R df dr e * (wt6 td (ofl6 DK u F R df dr) * ((ofl6 DK u F R df dr).map fun x => betX z X x).prod) ≤
      gAV (fun _ _ => e) (VX X e z td) u DK F R df dr * (1000 * z) ^ offs u 8 := by
    rw [e1]
    refine PP_ge (g := gwV (fun _ _ => e) (VX X e z td) u DK F R df dr) fun f hf r hr => gwt_ge h hf hr fun _ => ?_
    exact VX_ge X e hz td _ _ f r
  have h2 := badX_le X hz (ofl6 DK u F R df dr)
  rw [hlen] at h2
  generalize gAV (fun _ _ => e) (VX X e z td) u DK F R df dr = G at h1 ⊢
  generalize ((ofl6 DK u F R df dr).map fun x => betX z X x).prod = A at h1 h2
  generalize wt6 td (ofl6 DK u F R df dr) = w at h1 ⊢
  generalize badX X (ofl6 DK u F R df dr) = B at h2 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  have hz0 : 0 < z ^ offs u 8 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right (c := z ^ offs u 8) _ hz0
  calc E * w * B * z * z ^ offs u 8 = E * w * (B * z ^ (offs u 8 + 1)) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ E * w * (4 * A) := Nat.mul_le_mul_left _ h2
    _ = 4 * (E * (w * A)) := by ac_rfl
    _ ≤ 4 * (G * (1000 * z) ^ offs u 8) := Nat.mul_le_mul_left _ h1
    _ = 4 * G * 1000 ^ offs u 8 * z ^ offs u 8 := by rw [Nat.mul_pow]; ac_rfl

/-! ## The count -/

theorem shapeSX {DK F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hT : TabS1E (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z)
    (hz : 4 ≤ z) {b : Board} (hn : Nrm b) (hk : Kg b F R df dr) :
    NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) *
        (2 ^ 26 * Z * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e) ≤
      64 * z * EwB F R df dr e * (gA7 (ub b) DK F R df dr (ktyp df dr) * Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) +
      12 * EwS DK F R df dr (ktyp df dr) * (gAV (fun _ _ => e) (VX true e z (ktyp df dr)) (ub b) DK F R df dr *
        Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) +
      12 * EwS DK F R df dr (ktyp df dr) * (gAV (fun _ _ => e) (VX false e z (ktyp df dr)) (ub b) DK F R df dr *
        Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) := by
  have hs := shp_board hn hk
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
  have hlen : (ofl6 DK (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl6; rw [List.length_map, length_opos]
  have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 (opos (ub b)) (List.Sublist.refl _) (fun p => dcl6 DK (ub b) df dr p.1 p.2)
    fun p _ c hc h => dcl6_mcls hc h
  have hce : Col6E ((df + dr) % 2 == 0) (ofl6 DK (ub b) F R df dr) := by
    refine ⟨⟨(F + R) % 2 == 0, fun x hx => ?_⟩, hfc.2.d⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨fun h => col_g h, fun h => col_h (mcls_h h)⟩
  have ht := hT _ _ _ _ _ hfc.1 hce (by show (ofl6 DK (ub b) F R df dr).length + _ + _ ≤ 30; rw [hlen]; exact d1) d2 d3 d4 d5
  change NN _ _ _ (ofl6 DK (ub b) F R df dr) * 64 * 2 ^ 20 * 8000 ^ (ofl6 DK (ub b) F R df dr).length ≤
    C (ofl6 DK (ub b) F R df dr).length _ _ _ * wt6 _ (ofl6 DK (ub b) F R df dr) *
      (64 + 3 * (badX true (ofl6 DK (ub b) F R df dr) + badX false (ofl6 DK (ub b) F R df dr))) at ht
  rw [hlen] at ht
  rw [d8]
  have h1 := gA7_ge (DK := DK) (td := ktyp df dr) hs
  have h2 := gVX_ge true (DK := DK) (td := ktyp df dr) (e := e) hs hz
  have h2' := gVX_ge false (DK := DK) (td := ktyp df dr) (e := e) hs hz
  have h3 := hE (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
  generalize gA7 (ub b) DK F R df dr (ktyp df dr) = G at h1 ⊢
  generalize gAV (fun _ _ => e) (VX true e z (ktyp df dr)) (ub b) DK F R df dr = B at h2 ⊢
  generalize gAV (fun _ _ => e) (VX false e z (ktyp df dr)) (ub b) DK F R df dr = B' at h2' ⊢
  generalize EwS DK F R df dr (ktyp df dr) = E at h1 ⊢
  generalize EwB F R df dr e = E' at h2 h2' ⊢
  generalize wt6 (ktyp df dr) (ofl6 DK (ub b) F R df dr) = w at ht h1 h2 h2'
  generalize badX true (ofl6 DK (ub b) F R df dr) = q at ht h2
  generalize badX false (ofl6 DK (ub b) F R df dr) = q' at ht h2'
  generalize NN _ _ _ _ = x at ht ⊢
  generalize C _ _ _ _ = c at ht h3
  generalize h _ _ _ _ = v at h3 ⊢
  generalize offs (ub b) 8 = n at ht h1 h2 h2' h3
  apply Nat.le_of_mul_le_mul_right (c := 8000 ^ n) _ (Nat.pow_pos (by decide))
  have e8 : (8000 : Nat) ^ n = 8 ^ n * 1000 ^ n := by rw [← Nat.mul_pow]
  calc x * (2 ^ 26 * Z * z * E * E') * 8000 ^ n = (x * 64 * 2 ^ 20 * 8000 ^ n) * (Z * z * E * E') := by
        rw [show (2 : Nat) ^ 26 = 64 * 2 ^ 20 from rfl]; ac_rfl
    _ ≤ (c * w * (64 + 3 * (q + q'))) * (Z * z * E * E') := Nat.mul_le_mul_right _ ht
    _ = (c * Z) * (64 * z * E' * (E * w) + 3 * E * (E' * w * q * z) + 3 * E * (E' * w * q' * z)) := by
        rw [Nat.mul_add 3, ← Nat.add_assoc, Nat.mul_add (c * Z), Nat.mul_add (c * Z), Nat.mul_add (c * w), Nat.mul_add (c * w), Nat.add_mul, Nat.add_mul]
        congr 1
        · congr 1 <;> ac_rfl
        · ac_rfl
    _ ≤ (8 ^ n * v) * (64 * z * E' * (G * 1000 ^ n) + 3 * E * (4 * B * 1000 ^ n) + 3 * E * (4 * B' * 1000 ^ n)) :=
        Nat.mul_le_mul h3 (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)) (Nat.mul_le_mul_left _ h2'))
    _ = (64 * z * E' * (G * v) + 12 * E * (B * v) + 12 * E * (B' * v)) * 8000 ^ n := by
        rw [e8, show (12 : Nat) = 3 * 4 from rfl, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]
        congr 1
        · congr 1 <;> ac_rfl
        · ac_rfl

section
variable {DK F R df dr : Nat}

theorem pairSX {e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabS1E (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z) (hz : 4 ≤ z) (he : 0 < e) (hZ : 0 < Z) {X Y Y' : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv h) (fileS DK F R df dr (ktyp df dr)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv h) (fileVX true DK F R df dr (ktyp df dr) e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hY' : S (List.range 8) (fun s => VF7 (Hv h) (fileVX false DK F R df dr (ktyp df dr) e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y') :
    CardLE (PosS DK F R df dr) ((64 * z * EwB F R df dr e * X + 12 * EwS DK F R df dr (ktyp df dr) * Y + 12 * EwS DK F R df dr (ktyp df dr) * Y') /
      (2 ^ 26 * Z * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e)) := by
  classical
  let D := 2 ^ 26 * Z * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e
  have hD : 0 < D := by
    have p1 : 0 < EwS DK F R df dr (ktyp df dr) := EwS_pos _ _ _ _ _ _
    have p2 : 0 < EwB F R df dr e := PP_pos fun f r => by
      unfold eK7; split
      · decide
      · exact he
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hZ) (by omega)) p1) p2
  let valid : List (List Sh) → Bool := fun l => decide (∃ b, PosS DK F R df dr b ∧ cols (ub b) = l)
  let lt : List (List Sh) → List (List Piece) := fun l => pi ((ofl6 DK (ofCols l) F R df dr).map fun _ => Lt)
  let ok : List (List Sh) → List Piece → Bool := fun l τ =>
    okL (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) τ
  let L : List (List (List Sh) × List Piece) := (pi (List.replicate 8 Cols)).flatMap fun l => (lt l).map fun τ => (l, τ)
  have hcols : ∀ (b : Board), PosS DK F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ofl6 DK (ofCols (cols (ub b))) F R df dr = ofl6 DK (ub b) F R df dr := fun b hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl6_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.2.1.hF hb.2.1.hR hdf hdr⟩
  have h1 : CardLE (PosS DK F R df dr) (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (cols (ub b), tau b)) (fun x => valid x.1 && ok x.1 x.2) ?_ ?_
    · intro x y _ _ hxy
      exact code_inj (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    · intro b hb
      obtain ⟨e1, e2⟩ := hcols b hb
      refine ⟨?_, ?_⟩
      · simp only [L, List.mem_flatMap, List.mem_map]
        refine ⟨_, cols_mem _, _, ?_, rfl⟩
        simp only [lt]; rw [e2]; exact tau_mem6 b
      · simp only [Bool.and_eq_true, valid, ok, decide_eq_true_eq]
        refine ⟨⟨b, hb, rfl⟩, ?_⟩
        rw [e1, e2]; exact okL6 hb.1 hb.2.2 hb.2.1
  refine h1.mono (fun _ h => h) ?_
  rw [Nat.le_div_iff_mul_le hD]
  have h2 : (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) * D =
      S (pi (List.replicate 8 Cols)) fun l => if valid l = true then
        NN (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) * D else 0 := by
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
  let gX : List (List Sh) → Nat := fun l => gA7 (ofCols l) DK F R df dr (ktyp df dr) * Hv h (pst (ofCols l) 8) (Bix (ofCols l) F R 8)
  let gY : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      gAV (fun _ _ => e) (VX true e z (ktyp df dr)) (ub hl.choose) DK F R df dr *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gY' : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      gAV (fun _ _ => e) (VX false e z (ktyp df dr)) (ub hl.choose) DK F R df dr *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gX' : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      gA7 (ub hl.choose) DK F R df dr (ktyp df dr) * Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 := shapesS DK F R df dr (ktyp df dr) hdf hdr hDK (Hv h) valid gX' fun l _ hv => by
    have hl := of_decide_eq_true hv
    refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, ?_⟩
    simp only [gX', hl, dite_true]; exact Nat.le_refl _
  have s2 := shapesV (VX_ok true e z (ktyp df dr)) DK F R df dr hdf hdr hDK (Hv h) valid gY fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, ?_⟩
      simp only [gY, hl, dite_true]; exact Nat.le_refl _
  have s2' := shapesV (VX_ok false e z (ktyp df dr)) DK F R df dr hdf hdr hDK (Hv h) valid gY' fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, ?_⟩
      simp only [gY', hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ l, (if valid l = true then NN (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) * D else 0) ≤
      64 * z * EwB F R df dr e * (if valid l = true then gX' l else 0) + 12 * EwS DK F R df dr (ktyp df dr) * (if valid l = true then gY l else 0) +
        12 * EwS DK F R df dr (ktyp df dr) * (if valid l = true then gY' l else 0) := by
    intro l
    by_cases hv : valid l = true
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, ite_eq_left hv]
      have hl := of_decide_eq_true hv
      have hb := hl.choose_spec
      obtain ⟨e1, e2⟩ := hcols _ hb.1
      have e3 : cols (ub hl.choose) = l := hb.2
      simp only [gX', gY, gY', hl, dite_true]
      rw [e3] at e1 e2
      rw [e1, e2]
      exact shapeSX hT hE hz hb.1.1 hb.1.2.1
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun l _ => h3 l) ?_
  rw [S_add, S_add, S_mul_left, S_mul_left, S_mul_left]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans s1 hX)) (Nat.mul_le_mul_left _ (Nat.le_trans s2 hY)))
    (Nat.mul_le_mul_left _ (Nat.le_trans s2' hY'))
end

end Chess.R7
