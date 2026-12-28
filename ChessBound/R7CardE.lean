import ChessBound.R7Card1
import ChessBound.R6IfaceE
/-!
# At most one checker, table with colors

As `R7Card1`, with the table `TableS1E` of `R6IfaceE`: more colors, and a term for bad shapes for each color `X` of the squares. The run for `X` has the
factor `z ≥ 4` for every class, only on the squares of the color `X`.
-/

namespace Chess.R7
open Count R5 R6

def betX (z : Nat) (X : Bool) (x : Of) : Nat := if (x.dark == X) = true then bet7 z x.m x.d else z

theorem betX_prod (z : Nat) (X : Bool) (l : List Of) : (l.map (betX z X)).prod * z ^ freX X l = z ^ (l.length + dblX X l) := by
  unfold freX dblX
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.countP_cons, List.countP_cons, List.length_cons]
    generalize (l.map (betX z X)).prod = A at ih ⊢
    generalize l.countP (fun x => (x.dark == X) && (decide (x.m = .n) && decide (x.d = .n))) = p at ih ⊢
    generalize l.countP (fun x => (x.dark == X) && (decide (x.m ≠ .n) && decide (x.d ≠ .n))) = q at ih ⊢
    obtain ⟨m, d, k⟩ := x
    have a : ∀ i, betX z X ⟨m, d, k⟩ * A * z ^ (p + i) = betX z X ⟨m, d, k⟩ * z ^ i * (A * z ^ p) := by
      intro i; rw [Nat.pow_add]; ac_rfl
    rw [a, ih]
    unfold betX
    cases k <;> cases X <;> cases m <;> cases d <;> simp [bet7, Nat.pow_succ, Nat.pow_add] <;> ac_rfl

theorem badX_le (X : Bool) {z : Nat} (hz : 4 ≤ z) (l : List Of) : badX X l * z ^ (l.length + 1) ≤ 4 * (l.map fun x => betX z X x).prod := by
  have h := betX_prod z X l
  unfold badX
  split
  · rw [Nat.zero_mul]; exact Nat.zero_le _
  · rename_i h1
    obtain ⟨e, he⟩ : ∃ e, dblX X l = freX X l + (e + 1) := ⟨dblX X l - freX X l - 1, by omega⟩
    rw [he, show freX X l + (e + 1) - freX X l = e + 1 by omega]
    rw [he] at h
    change _ ≤ 4 * (l.map (betX z X)).prod
    generalize (l.map (betX z X)).prod = A at h ⊢
    have hz0 : 0 < z ^ freX X l := Nat.pow_pos (by omega)
    have h2 : A = z ^ (l.length + 1) * z ^ e := by
      apply Nat.eq_of_mul_eq_mul_right hz0
      rw [h, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [h2]
    have h3 : 4 ^ e ≤ z ^ e := Nat.pow_le_pow_left hz e
    calc 4 ^ (e + 1) * z ^ (l.length + 1) = 4 * (z ^ (l.length + 1) * 4 ^ e) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 4 * (z ^ (l.length + 1) * z ^ e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)

/-- Weight of an officer in the run for the color `X`. -/
def WbX (X : Bool) (e z td : Nat) (d : Fl) (f r : Nat) (m : Fl) : Nat :=
  if (((f + r) % 2 == 0) == X) = true then Wb e z td d m else (e * (wM m * max (wD td d) (wD td .n)) + 999) / 1000

theorem WbX_g (X : Bool) (e z td : Nat) (d : Fl) (f r : Nat) : WbX X e z td d f r .g = WbX X e z td d f r .o := by
  unfold WbX; rw [Wb_g]; rfl

theorem WbX_ge (X : Bool) (e : Nat) {z : Nat} (hz : 4 ≤ z) (td : Nat) (m : Fl) {d d' : Fl} (h : d = .n ∨ d = d' ∨ (d = .g ∧ d' = .o)) (f r : Nat) :
    e * (wM m * wD td d * betX z X ⟨m, d, (f + r) % 2 == 0⟩) ≤ WbX X e z td d' f r m * (1000 * z) := by
  unfold WbX betX
  by_cases hX : (((f + r) % 2 == 0) == X) = true
  · rw [ite_eq_left hX, ite_eq_left hX]
    refine Nat.le_trans (Nat.mul_le_mul_left e ?_) (ceil_ge _ (by omega : 0 < 1000 * z))
    rcases h with rfl | rfl | ⟨rfl, rfl⟩
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_max_left _ _)
      cases m <;> rfl
  · rw [ite_eq_right hX, ite_eq_right hX]
    have h1 : wD td d ≤ max (wD td d') (wD td .n) := by
      rcases h with rfl | rfl | ⟨rfl, rfl⟩
      · exact Nat.le_max_right _ _
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_left _ _
    calc e * (wM m * wD td d * z) = e * (wM m * wD td d) * z := by ac_rfl
      _ ≤ e * (wM m * max (wD td d') (wD td .n)) * z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
      _ ≤ (e * (wM m * max (wD td d') (wD td .n)) + 999) / 1000 * 1000 * z := Nat.mul_le_mul_right _ (ceil_ge _ (by decide : 0 < 1000))
      _ = _ := Nat.mul_assoc _ _ _

/-- The files for the bad shapes of the color `X`. -/
def fileBX (X : Bool) (DK F R df dr td e z : Nat) : Nat → Fr :=
  file1 F R df dr (fun _ _ => e) (fun f r => WbX X e z td (clP DK df dr f r) f r) (fun _ _ => 0)

theorem gBX_ge (X : Bool) {u : Nat → Nat → Sh} {DK F R df dr td e z : Nat} (h : Shp u F R df dr) (hdr : dr < 8) (hz : 4 ≤ z) :
    EwB F R df dr e * wt6 td (ofl6 DK u F R df dr) * badX X (ofl6 DK u F R df dr) * z ≤
      4 * gA1 u F R (fun _ _ => e) (fun f r => WbX X e z td (clP DK df dr f r) f r) (fun _ _ => 0) * 1000 ^ offs u 8 := by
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
      gA1 u F R (fun _ _ => e) (fun f r => WbX X e z td (clP DK df dr f r) f r) (fun _ _ => 0) * (1000 * z) ^ offs u 8 := by
    rw [e1]
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (fun f r => WbX X e z td (clP DK df dr f r) f r) (fun _ _ => 0)) fun f hf r hr => ?_
    have e0 : gw1 u F R (fun _ _ => e) (fun f r => WbX X e z td (clP DK df dr f r) f r) (fun _ _ => 0) f r = gwt u F R f r e (WbX X e z td (clP DK df dr f r) f r) := by
      unfold gw1; exact ite_eq_right (fun h => by cases h)
    rw [e0]
    refine gwt_ge h hf hr fun hu => ?_
    have hne : ¬(f = df ∧ r = dr) := fun h1 => by rw [(h.other f hf r hr).2 h1] at hu; cases hu
    refine WbX_ge X e hz td (mcls u F R f r) (d := dcl6 DK u df dr f r) ?_ f r
    exact clP_or (u := u) (DK := DK) hdr hf hr hne
  have h2 := badX_le X hz (ofl6 DK u F R df dr)
  rw [hlen] at h2
  generalize gA1 u F R (fun _ _ => e) (fun f r => WbX X e z td (clP DK df dr f r) f r) (fun _ _ => 0) = G at h1 ⊢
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

/-- The table for one pair of types of the kings, constants `C`. -/
def TabS1E (tm td : Nat) (C : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (l : List Of) (c : Bool) (a b f : Nat), Few6 tm td l → Col6E c l →
  l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 64 * 2 ^ 20 * 8000 ^ l.length ≤ C l.length a b f * wt6 td l * (64 + 3 * (badX true l + badX false l))

theorem shapeSE {DK F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hT : TabS1E (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z)
    (hz : 4 ≤ z) {b : Board} (hn : Nrm b) (hk : Kg b F R df dr) :
    NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) *
        (2 ^ 26 * Z * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e) ≤
      64 * z * EwB F R df dr e * (gA7 (ub b) DK F R df dr (ktyp df dr) * Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) +
      12 * EwS DK F R df dr (ktyp df dr) * (gA1 (ub b) F R (fun _ _ => e) (fun f r => WbX true e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) *
        Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) +
      12 * EwS DK F R df dr (ktyp df dr) * (gA1 (ub b) F R (fun _ _ => e) (fun f r => WbX false e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) *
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
  have h2 := gBX_ge true (DK := DK) (td := ktyp df dr) (e := e) hs hk.hdr hz
  have h2' := gBX_ge false (DK := DK) (td := ktyp df dr) (e := e) hs hk.hdr hz
  have h3 := hE (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
  generalize gA7 (ub b) DK F R df dr (ktyp df dr) = G at h1 ⊢
  generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => WbX true e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) = B at h2 ⊢
  generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => WbX false e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) = B' at h2' ⊢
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

/-- The number of boards of a pair of kings with at most one checker, from the values of the three runs. -/
theorem pairSE {e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabS1E (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z) (hz : 4 ≤ z) (he : 0 < e) (hZ : 0 < Z) {X Y Y' : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv h) (fileS DK F R df dr (ktyp df dr)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv h) (fileBX true DK F R df dr (ktyp df dr) e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hY' : S (List.range 8) (fun s => VF7 (Hv h) (fileBX false DK F R df dr (ktyp df dr) e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y') :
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
      gA1 (ub hl.choose) F R (fun _ _ => e) (fun f r => WbX true e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gY' : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      gA1 (ub hl.choose) F R (fun _ _ => e) (fun f r => WbX false e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gX' : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      gA7 (ub hl.choose) DK F R df dr (ktyp df dr) * Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 := shapesS DK F R df dr (ktyp df dr) hdf hdr hDK (Hv h) valid gX' fun l _ hv => by
    have hl := of_decide_eq_true hv
    refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, ?_⟩
    simp only [gX', hl, dite_true]; exact Nat.le_refl _
  have s2 := shapes1 F R df dr (fun _ _ => e) (fun f r => WbX true e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) (fun f r => WbX_g _ _ _ _ _ _ _)
    (Hv h) valid gY fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, fun _ _ _ _ => trivial, ?_⟩
      simp only [gY, hl, dite_true]; exact Nat.le_refl _
  have s2' := shapes1 F R df dr (fun _ _ => e) (fun f r => WbX false e z (ktyp df dr) (clP DK df dr f r) f r) (fun _ _ => 0) (fun f r => WbX_g _ _ _ _ _ _ _)
    (Hv h) valid gY' fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, fun _ _ _ _ => trivial, ?_⟩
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
      exact shapeSE hT hE hz hb.1.1 hb.1.2.1
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun l _ => h3 l) ?_
  rw [S_add, S_add, S_mul_left, S_mul_left, S_mul_left]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans s1 hX)) (Nat.mul_le_mul_left _ (Nat.le_trans s2 hY)))
    (Nat.mul_le_mul_left _ (Nat.le_trans s2' hY'))
end

end Chess.R7
