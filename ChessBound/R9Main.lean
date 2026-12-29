import ChessBound.R9Cell
/-!
# One pair of kings, main run of stage C

The boards with at most one checker where `A` holds for the shape: on the marked squares next to `D`'s king stands no white pawn, or the file has at least three
pawns. The colors are changed on the files of `φ` (`swW φ`).
-/

namespace Chess.R7.W
open Count R5 R6 DC

/-! ## Colors changed on some files -/

def swW (φ : Nat → Bool) (u : Nat → Nat → Sh) (f r : Nat) : Sh := if φ f then Ep.swp (u f r) else u f r

section
variable (φ : Nat → Bool)

theorem swW_e {u : Nat → Nat → Sh} {f r : Nat} (y : Sh) (hy : y = .e ∨ y = .m ∨ y = .o ∨ y = .x) : swW φ u f r = y ↔ u f r = y := by
  unfold swW; split
  · rcases hy with rfl | rfl | rfl | rfl <;> cases u f r <;> simp [Ep.swp]
  · exact Iff.rfl

theorem swW_pawn {u : Nat → Nat → Sh} {f r : Nat} : (swW φ u f r = .w ∨ swW φ u f r = .b) ↔ (u f r = .w ∨ u f r = .b) := by
  unfold swW; split
  · cases u f r <;> simp [Ep.swp]
  · exact Iff.rfl

theorem shpE_swW {u : Nat → Nat → Sh} {F R df dr : Nat} (h : R5.Shp u F R df dr) : Ep.ShpE (swW φ u) F R df dr :=
  ⟨h.hF, h.hR, fun f hf r hr => (swW_e φ .o (by simp)).trans (h.king f hf r hr), fun f hf r hr => (swW_e φ .x (by simp)).trans (h.other f hf r hr),
    fun f hf r hr hh => h.pawn f hf r hr ((swW_pawn φ).1 hh)⟩

theorem wd_swW (u : Nat → Nat → Sh) (d : Nat) : fw φ d (wd (colOf (swW φ u) d)) = wd (colOf u d) := by
  unfold fw colOf
  by_cases h : φ d = true
  · rw [ite_eq_left h]
    generalize List.range 8 = l
    induction l with
    | nil => rfl
    | cons r l ih =>
      have e : swW φ u d r = Ep.swp (u d r) := by unfold swW; exact ite_eq_left h
      simp only [List.map_cons, wd] at ih ⊢
      rw [List.filterMap_cons, List.filterMap_cons, e]
      cases u d r <;> simp only [Ep.swp, List.map_cons, ih, Bool.not_true, Bool.not_false]
  · rw [ite_eq_right h]
    have e : (swW φ u d) = u d := by funext r; unfold swW; exact ite_eq_right h
    rw [e]

theorem pst_swW (u : Nat → Nat → Sh) (d : Nat) : pst u (d + 1) = acW φ d (pst u d) (wd (colOf (swW φ u) d)) := by
  unfold acW; rw [wd_swW]; rfl

theorem swW_ee (u : Nat → Nat → Sh) (f r : Nat) : swW φ u f r = .e ↔ u f r = .e := swW_e φ .e (by simp)
theorem mm_swW (u : Nat → Nat → Sh) (f r : Nat) : R5.mm (swW φ u f r) = R5.mm (u f r) := by
  unfold R5.mm
  by_cases h : u f r = .m
  · rw [ite_eq_left h, ite_eq_left ((swW_e φ .m (by simp)).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h ((swW_e φ .m (by simp)).1 h1)]
theorem Bix_swW (u : Nat → Nat → Sh) (F R f : Nat) : Bix (swW φ u) F R f = Bix u F R f := by
  unfold Bix offs; rw [Ep.bord_e (swW_ee φ u)]; simp only [mm_swW]
theorem gwt_swW (u : Nat → Nat → Sh) (F R f r e : Nat) (W : Fl → Nat) : gwt (swW φ u) F R f r e W = gwt u F R f r e W := by
  unfold gwt; rw [Ep.mcls_e (swW_ee φ u)]
  have e : swW φ u f r = Ep.swp (u f r) ∨ swW φ u f r = u f r := by unfold swW; split <;> simp
  rcases e with e | e <;> rw [e]
  cases u f r <;> rfl
theorem gwV_swW (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (u : Nat → Nat → Sh) (DK F R df dr f r : Nat) :
    gwV E V (swW φ u) DK F R df dr f r = gwV E V u DK F R df dr f r := by
  unfold gwV; rw [gwt_swW]; unfold dcl6; simp only [Ep.mcls_e (swW_ee φ u)]

theorem gwV_swW' (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (u : Nat → Nat → Sh) (DK F R df dr : Nat) :
    gwV E V (swW φ u) DK F R df dr = gwV E V u DK F R df dr := by funext f r; exact gwV_swW φ E V u DK F R df dr f r

/-! ## The sum over the shapes does not change -/

theorem S_allSh_swp (g : Sh → Nat) : S allSh (fun y => g (Ep.swp y)) = S allSh g := by
  simp only [allSh, S_cons, S_nil, Ep.swp]; omega

theorem S_col_swp (n : Nat) (g : List Sh → Nat) : S (pi (List.replicate n allSh)) (fun y => g (y.map Ep.swp)) = S (pi (List.replicate n allSh)) g := by
  induction n generalizing g with
  | zero => simp [pi]
  | succ n ih =>
    simp only [List.replicate_succ, S_pi_cons, List.map_cons]
    rw [← S_allSh_swp fun a => S (pi (List.replicate n allSh)) fun w => g (a :: w)]
    apply S_congr; intro a _
    exact ih fun w => g (Ep.swp a :: w)

/-- Colors changed in a list of files, the last one is file 7. -/
def swk : Nat → List (List Sh) → List (List Sh)
  | k + 1, y :: R => (if φ (7 - k) then y.map Ep.swp else y) :: swk k R
  | _, l => l

theorem S_swk (k : Nat) (g : List (List Sh) → Nat) : S (pi (List.replicate k Cols)) (fun l => g (swk φ k l)) = S (pi (List.replicate k Cols)) g := by
  induction k generalizing g with
  | zero => simp [pi, swk]
  | succ k ih =>
    simp only [List.replicate_succ, S_pi_cons, swk]
    have h1 : ∀ a, S (pi (List.replicate k Cols)) (fun w => g ((if φ (7 - k) = true then a.map Ep.swp else a) :: swk φ k w)) =
        S (pi (List.replicate k Cols)) fun w => g ((if φ (7 - k) = true then a.map Ep.swp else a) :: w) := fun a =>
      ih fun w => g ((if φ (7 - k) = true then a.map Ep.swp else a) :: w)
    simp only [h1]
    split
    · exact S_col_swp 8 fun a => S (pi (List.replicate k Cols)) fun w => g (a :: w)
    · rfl

theorem swk_cols (u : Nat → Nat → Sh) : swk φ 8 (cols u) = cols (swW φ u) := by
  have h : ∀ d, (if φ d = true then (colOf u d).map Ep.swp else colOf u d) = colOf (swW φ u) d := by
    intro d; unfold colOf swW; split
    · rw [List.map_map]; rfl
    · rfl
  show swk φ 8 [colOf u 0, colOf u 1, colOf u 2, colOf u 3, colOf u 4, colOf u 5, colOf u 6, colOf u 7] = _
  simp only [swk, h]; rfl
end

/-! ## The run -/

/-- `X` bounds the sum of `G` over any selection of shapes with `A`. -/
def RunA (A : (Nat → Nat → Sh) → Prop) (F R df dr : Nat) (G : (Nat → Nat → Sh) → Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  ∀ (Q : List (List Sh) → Bool) (g : List (List Sh) → Nat),
    (∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧ A u ∧ g l ≤ G u * H (pst u 8) (Bix u F R 8)) →
    S (pi (List.replicate 8 Cols)) (fun l => if Q l = true then g l else 0) ≤ X

theorem RunA.of {A : (Nat → Nat → Sh) → Prop} {F R df dr : Nat} {G : (Nat → Nat → Sh) → Nat} {H : PS → Nat → Nat} {X : Nat} (h : RunS F R df dr G H X) :
    RunA A F R df dr G H X := fun Q g hh => h Q g fun l h1 h2 => by
  obtain ⟨u, a, b, _, c⟩ := hh l h1 h2; exact ⟨u, a, b, c⟩

/-- Condition on the shape. -/
def AW (φ : Nat → Bool) (mk : Nat → Nat → Bool) (u : Nat → Nat → Sh) : Prop := MkOK3 mk (swW φ u)

theorem RunA.ofW {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} (hV : VOK V) {φ : Nat → Bool} {mk : Nat → Nat → Bool} {DK F R df dr : Nat} (hdf : df < 8)
    (hdr : dr < 8) (hDK : 1 ≤ DK) {H : PS → Nat → Nat} {X : Nat}
    (hX : S (List.range 8) (fun s => VFM φ H (fileW E V mk DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RunA (AW φ mk) F R df dr (fun u => gAV E V u DK F R df dr) H X := fun Q g h => by
  refine Nat.le_trans ?_ hX
  rw [show (fun s => VFM φ H (fileW E V mk DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) = fun s => S (pi (List.replicate 8 Cols)) fun l =>
    bpM φ H (fileW E V mk DK F R df dr) 8 (swk φ 8 l) ⟨0, 0, 0, 0⟩ 0 s from funext fun s =>
      (VFM_eq φ H _ (fun d _ => by simp [fileW]) 8 _ 0 s).trans (S_swk φ 8 fun l => bpM φ H (fileW E V mk DK F R df dr) 8 l ⟨0, 0, 0, 0⟩ 0 s).symm]
  rw [S_comm]
  apply S_mono
  intro l hl'
  split
  · rename_i hq
    obtain ⟨u, rfl, h1, h3, h2⟩ := h l hl' hq
    have := bpM_ge φ H (fileW E V mk DK F R df dr) (colOf (swW φ u)) (fun f => enc (kF (swW φ u) DK df dr f)) (Bix (swW φ u) F R) _ (pst u) (fun d _ => pst_swW φ u d)
      (fun d hd => fileW_pth (shpE_swW φ h1) h3 hV hdf hdr hDK hd) 8 (Nat.le_refl _)
    rw [prod_reverse8 fun f => ((List.range 8).map (gwV E V (swW φ u) DK F R df dr f)).prod] at this
    simp only [gwV_swW', Bix_swW] at this
    have e : Bix u F R (8 - 8) = enc (bord u F R 0) := by simp [Bix, offs]
    rw [e, Nat.sub_self, kF_zero] at this
    refine Nat.le_trans (Nat.le_trans h2 this) ?_
    rw [swk_cols]
    exact S_le_of_mem (List.mem_range.2 (enc_lt _)) fun s => bpM φ H (fileW E V mk DK F R df dr) 8 (cols (swW φ u)) ⟨0, 0, 0, 0⟩ 0 s
  · exact Nat.zero_le _

/-- Boards of a pair of kings with at most one checker and `A` for the shape. -/
def PosA (A : (Nat → Nat → Sh) → Prop) (DK F R df dr : Nat) (b : Board) : Prop := PosS DK F R df dr b ∧ A (ub b)

/-- The number of boards of a pair of kings with at most one checker, from any number of runs. -/
theorem countA {DK F R df dr D : Nat} {A : (Nat → Nat → Sh) → Prop} (hdf : df < 8) (hdr : dr < 8) (rs : List Run) (hD : 0 < D)
    (h1' : ∀ r ∈ rs, RunA A F R df dr r.G (Hv r.h) r.X)
    (h2' : ∀ b, PosA A DK F R df dr b → NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) * D ≤
      S rs fun r => r.a * (r.G (ub b) * Hv r.h (pst (ub b) 8) (Bix (ub b) F R 8))) :
    CardLE (PosA A DK F R df dr) ((S rs fun r => r.a * r.X) / D) := by
  classical
  let valid : List (List Sh) → Bool := fun l => decide (∃ b, PosA A DK F R df dr b ∧ cols (ub b) = l)
  let lt : List (List Sh) → List (List Piece) := fun l => pi ((ofl6 DK (ofCols l) F R df dr).map fun _ => Lt)
  let ok : List (List Sh) → List Piece → Bool := fun l τ =>
    okL (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) τ
  let L : List (List (List Sh) × List Piece) := (pi (List.replicate 8 Cols)).flatMap fun l => (lt l).map fun τ => (l, τ)
  have hcols : ∀ (b : Board), PosA A DK F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ofl6 DK (ofCols (cols (ub b))) F R df dr = ofl6 DK (ub b) F R df dr := fun b hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl6_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.1.2.1.hF hb.1.2.1.hR hdf hdr⟩
  have h1 : CardLE (PosA A DK F R df dr) (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) := by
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
        rw [e1, e2]; exact okL6 hb.1.1 hb.1.2.2 hb.1.2.1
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
  let gR : Run → List (List Sh) → Nat := fun r l =>
    if hl : ∃ b, PosA A DK F R df dr b ∧ cols (ub b) = l then
      r.G (ub hl.choose) * Hv r.h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 : ∀ r ∈ rs, S (pi (List.replicate 8 Cols)) (fun l => if valid l = true then gR r l else 0) ≤ r.X := fun r hr =>
    h1' r hr valid (gR r) fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1.1 hl.choose_spec.1.1.2.1, hl.choose_spec.1.2, ?_⟩
      simp only [gR, hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ l, (if valid l = true then NN (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) * D else 0) ≤
      S rs fun r => r.a * (if valid l = true then gR r l else 0) := by
    intro l
    by_cases hv : valid l = true
    · rw [ite_eq_left hv]
      have hl := of_decide_eq_true hv
      have hb := hl.choose_spec
      obtain ⟨e1, e2⟩ := hcols _ hb.1
      have e3 : cols (ub hl.choose) = l := hb.2
      rw [e3] at e1 e2
      rw [e1, e2]
      refine Nat.le_trans (h2' _ hb.1) (Nat.le_of_eq (S_congr fun r _ => ?_))
      rw [ite_eq_left hv]
      simp only [gR, hl, dite_true]
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun l _ => h3 l) ?_
  rw [S_comm]
  refine S_mono fun r hr => ?_
  rw [S_mul_left]
  exact Nat.mul_le_mul_left _ (s1 r hr)

/-- A run with values `val` of the officers in units `1 / K`. -/
def RBA (A : (Nat → Nat → Sh) → Prop) (DK F R df dr : Nat) (val : Of → Nat) (K E : Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  ∃ G, RunA A F R df dr G H X ∧ ∀ u, Shp u F R df dr → E * ((ofl6 DK u F R df dr).map val).prod ≤ G u * K ^ offs u 8

theorem RBA.of {A : (Nat → Nat → Sh) → Prop} {DK F R df dr : Nat} {val : Of → Nat} {K E : Nat} {H : PS → Nat → Nat} {X : Nat} (h : RB DK F R df dr val K E H X) :
    RBA A DK F R df dr val K E H X := by
  obtain ⟨G, h1, h2⟩ := h; exact ⟨G, RunA.of h1, h2⟩

theorem RBA.mkW {φ : Nat → Bool} {mk : Nat → Nat → Bool} {DK F R df dr : Nat} {val : Of → Nat} {E : Nat → Nat → Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat}
    (hv : ValOK val) (hs : (Nat.ble 1 K && Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 DK) = true)
    (hX : S (List.range 8) (fun s => VFM φ H (fileW E (VG val E K) mk DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RBA (AW φ mk) DK F R df dr val K (R5.PP (eK7 E F R df dr)) H X := by
  simp only [Bool.and_eq_true] at hs
  refine ⟨_, RunA.ofW (VG_ok hv E K) (Nat.le_of_ble_eq_true hs.1.1.2) (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2) hX, fun u h => ?_⟩
  rw [ofl_prod]
  refine PP_ge (g := gwV E (VG val E K) u DK F R df dr) fun f hf r hr => gwt_ge h hf hr fun _ => ?_
  exact ceil_ge _ (Nat.le_of_ble_eq_true hs.1.1.1)

theorem pairA1 {A : (Nat → Nat → Sh) → Prop} {DK F R df dr p q z E0 EB K : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hdf : df < 8) (hdr : dr < 8)
    (hT : TabN1 (ktyp F R) (ktyp df dr) Fa B c) (hq : 0 < q) (hpq : q ≤ p) (hz : 2 ≤ z) (h0 : 0 < E0) (hB : 0 < EB) {X YT YF U : Nat}
    (r0 : RBA A DK F R df dr (val0 (ktyp df dr)) 1000 E0 (Hv (hF Fa c K)) X)
    (rT : RBA A DK F R df dr (valC (ktyp df dr) p q true) (1000 * (p * q)) EB (Hv (hF (fun n => B n - Fa n) c K)) YT)
    (rF : RBA A DK F R df dr (valC (ktyp df dr) p q false) (1000 * (p * q)) EB (Hv (hF (fun n => B n - Fa n) c K)) YF)
    (rU : RBA A DK F R df dr (valU (ktyp df dr) z) (1000 * z) EB (Hv (hF B c K)) U) :
    CardLE (PosA A DK F R df dr) ((32 * p * z * EB * X + 32 * q * z * E0 * YT + 32 * q * z * E0 * YF + 6 * p * E0 * U) / (2 ^ 25 * 2 ^ K * p * z * E0 * EB)) := by
  obtain ⟨G0, a0, b0⟩ := r0
  obtain ⟨GT, aT, bT⟩ := rT
  obtain ⟨GF, aF, bF⟩ := rF
  obtain ⟨GU, aU, bU⟩ := rU
  have hD : 0 < 2 ^ 25 * 2 ^ K * p * z * E0 * EB :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos K)) (by omega)) (by omega)) h0) hB
  have key := countA (A := A) (DK := DK) (F := F) (R := R) hdf hdr
    [⟨32 * p * z * EB, G0, hF Fa c K, X⟩, ⟨32 * q * z * E0, GT, hF (fun n => B n - Fa n) c K, YT⟩, ⟨32 * q * z * E0, GF, hF (fun n => B n - Fa n) c K, YF⟩,
      ⟨6 * p * E0, GU, hF B c K, U⟩] hD ?_ ?_
  · simp only [S_cons, S_nil, Nat.add_zero, ← Nat.add_assoc] at key; exact key
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  · intro b hb
    obtain ⟨⟨hn, hk, _⟩, _⟩ := hb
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
    change NN _ _ _ (ofl6 DK (ub b) F R df dr) * 32 * 2 ^ 20 * 8000 ^ (ofl6 DK (ub b) F R df dr).length ≤
      (if badC (ofl6 DK (ub b) F R df dr) = true then B (ofl6 DK (ub b) F R df dr).length else Fa (ofl6 DK (ub b) F R df dr).length) *
      c (ofl6 DK (ub b) F R df dr).length _ _ _ * wt6N _ (ofl6 DK (ub b) F R df dr) * (32 + 3 * bad6 (ofl6 DK (ub b) F R df dr)) at ht
    simp only [S_cons, S_nil, Nat.add_zero]
    rw [d8, d8, d8]
    have b0 := b0 _ hs; have bT := bT _ hs; have bF := bF _ hs; have bU := bU _ hs
    have iT := ind_le true hq hpq (ofl6 DK (ub b) F R df dr)
    have iF := ind_le false hq hpq (ofl6 DK (ub b) F R df dr)
    have iU := bad_le hz (ofl6 DK (ub b) F R df dr)
    have hfb := facB_le (Fa (offs (ub b) 8)) (B (offs (ub b) 8)) (ofl6 DK (ub b) F R df dr)
    have e0 : ∀ φ : Nat → Nat, φ (offs (ub b) 8) * c (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f * 2 ^ K ≤
        8 ^ offs (ub b) 8 * hF φ c K (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := fun φ => hF_ok φ c K _ _ _ _
    have h0 := e0 Fa; have h1 := e0 fun n => B n - Fa n; have h3 := e0 B
    have w0 : ((ofl6 DK (ub b) F R df dr).map (val0 (ktyp df dr))).prod = wt6N (ktyp df dr) (ofl6 DK (ub b) F R df dr) := rfl
    have wC : ∀ X, ((ofl6 DK (ub b) F R df dr).map (valC (ktyp df dr) p q X)).prod =
        wt6N (ktyp df dr) (ofl6 DK (ub b) F R df dr) * ((ofl6 DK (ub b) F R df dr).map (betN p q X)).prod := fun X => prod_mul _ _ _
    have wU : ((ofl6 DK (ub b) F R df dr).map (valU (ktyp df dr) z)).prod =
        wt6N (ktyp df dr) (ofl6 DK (ub b) F R df dr) * ((ofl6 DK (ub b) F R df dr).map fun x => bet7 z x.m x.d).prod := prod_mul _ _ _
    rw [w0] at b0; rw [wC] at bT bF; rw [wU] at bU
    rw [hlen] at ht iT iF iU
    generalize ofl6 DK (ub b) F R df dr = l at ht b0 bT bF bU iT iF iU hfb ⊢
    generalize (l.map (betN p q true)).prod = PT at bT iT
    generalize (l.map (betN p q false)).prod = PF at bF iF
    generalize (l.map fun x => bet7 z x.m x.d).prod = PU at bU iU
    generalize wt6N (ktyp df dr) l = w at ht b0 bT bF bU
    generalize ind true l = jT at iT hfb
    generalize ind false l = jF at iF hfb
    generalize bad6 l = y at ht iU hfb
    generalize (if badC l = true then B (offs (ub b) 8) else Fa (offs (ub b) 8)) = φ at ht hfb
    generalize Fa (offs (ub b) 8) = f0 at h0 h1 hfb
    generalize B (offs (ub b) 8) = f3 at h1 h3 hfb
    generalize f3 - f0 = f1 at h1 hfb
    generalize NN _ _ _ _ = x at ht ⊢
    generalize hF Fa c K _ _ _ _ = v0 at h0 ⊢
    generalize hF (fun n => B n - Fa n) c K _ _ _ _ = v1 at h1 ⊢
    generalize hF B c K _ _ _ _ = v3 at h3 ⊢
    generalize c _ _ _ _ = k at ht h0 h1 h3
    generalize G0 (ub b) = g0 at b0 ⊢
    generalize GT (ub b) = gT at bT ⊢
    generalize GF (ub b) = gF at bF ⊢
    generalize GU (ub b) = gU at bU ⊢
    generalize offs (ub b) 8 = n at ht b0 bT bF bU iT iF iU h0 h1 h3
    have hp : 0 < p := by omega
    -- the runs for the colors
    have col : ∀ {j P g}, j * p * (p * q) ^ n ≤ q * P → EB * (w * P) ≤ g * (1000 * (p * q)) ^ n → EB * w * j * p ≤ q * g * 1000 ^ n := by
      intro j P g i1 i2
      apply Nat.le_of_mul_le_mul_right (c := (p * q) ^ n) _ (Nat.pow_pos (Nat.mul_pos hp hq))
      calc EB * w * j * p * (p * q) ^ n = EB * w * (j * p * (p * q) ^ n) := by ac_rfl
        _ ≤ EB * w * (q * P) := Nat.mul_le_mul_left _ i1
        _ = q * (EB * (w * P)) := by ac_rfl
        _ ≤ q * (g * (1000 * (p * q)) ^ n) := Nat.mul_le_mul_left _ i2
        _ = q * g * 1000 ^ n * (p * q) ^ n := by rw [Nat.mul_pow]; ac_rfl
    have cT := col iT bT
    have cF := col iF bF
    have cU : EB * w * y * z ≤ 2 * gU * 1000 ^ n := by
      apply Nat.le_of_mul_le_mul_right (c := z ^ n) _ (Nat.pow_pos (by omega))
      calc EB * w * y * z * z ^ n = EB * w * (y * z ^ (n + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ EB * w * (2 * PU) := Nat.mul_le_mul_left _ iU
        _ = 2 * (EB * (w * PU)) := by ac_rfl
        _ ≤ 2 * (gU * (1000 * z) ^ n) := Nat.mul_le_mul_left _ bU
        _ = 2 * gU * 1000 ^ n * z ^ n := by rw [Nat.mul_pow]; ac_rfl
    have e8 : (8000 : Nat) ^ n = 8 ^ n * 1000 ^ n := by rw [← Nat.mul_pow]
    apply Nat.le_of_mul_le_mul_right (c := 8000 ^ n) _ (Nat.pow_pos (by decide))
    calc x * (2 ^ 25 * 2 ^ K * p * z * E0 * EB) * 8000 ^ n = (x * 32 * 2 ^ 20 * 8000 ^ n) * (2 ^ K * p * z * E0 * EB) := by
          rw [show (2 : Nat) ^ 25 = 32 * 2 ^ 20 from rfl]; ac_rfl
      _ ≤ (φ * k * w * (32 + 3 * y)) * (2 ^ K * p * z * E0 * EB) := Nat.mul_le_mul_right _ ht
      _ = (φ * (32 + 3 * y)) * (k * w * (2 ^ K * p * z * E0 * EB)) := by ac_rfl
      _ ≤ (32 * f0 + 32 * (f1 * jT) + 32 * (f1 * jF) + 3 * (f3 * y)) * (k * w * (2 ^ K * p * z * E0 * EB)) := Nat.mul_le_mul_right _ hfb
      _ = (f0 * k * 2 ^ K) * (32 * p * z * EB * (E0 * w)) + (f1 * k * 2 ^ K) * (32 * z * E0 * (EB * w * jT * p)) +
          (f1 * k * 2 ^ K) * (32 * z * E0 * (EB * w * jF * p)) + (f3 * k * 2 ^ K) * (3 * p * E0 * (EB * w * y * z)) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl
      _ ≤ (8 ^ n * v0) * (32 * p * z * EB * (g0 * 1000 ^ n)) + (8 ^ n * v1) * (32 * z * E0 * (q * gT * 1000 ^ n)) +
          (8 ^ n * v1) * (32 * z * E0 * (q * gF * 1000 ^ n)) + (8 ^ n * v3) * (3 * p * E0 * (2 * gU * 1000 ^ n)) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h0 (Nat.mul_le_mul_left _ b0)) (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cT)))
            (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cF))) (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ cU))
      _ = (32 * p * z * EB * (g0 * v0) + (32 * q * z * E0 * (gT * v1) + (32 * q * z * E0 * (gF * v1) + 6 * p * E0 * (gU * v3)))) * 8000 ^ n := by
          rw [e8, show (6 : Nat) = 3 * 2 from rfl, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl

/-! ## Two checkers -/

/-- A pair of kings, at most one checker, with the check of the numbers. -/
theorem A1_pair {A : (Nat → Nat → Sh) → Prop} {DK F R df dr p q z E0 e K v : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat}
    {X YT YF U : Nat} (hT : TabN1 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c)
    (r0 : RBA A DK F R df dr (val0 (ktyp df dr)) 1000 (R5.PP (eK7 (cellEN DK df dr (ktyp df dr)) F R df dr)) (Hv (hF (facL L g (ktyp df dr)) c K)) X)
    (rT : RBA A DK F R df dr (valC (ktyp df dr) p q true) (1000 * (p * q)) (EwB F R df dr e) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YT)
    (rF : RBA A DK F R df dr (valC (ktyp df dr) p q false) (1000 * (p * q)) (EwB F R df dr e) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YF)
    (rU : RBA A DK F R df dr (valU (ktyp df dr) z) (1000 * z) (EwB F R df dr e) (Hv (hF (facL LB g (ktyp df dr)) c K)) U)
    (hE0 : Nat.beq E0 (R5.PP (eK7 (cellEN DK df dr (ktyp df dr)) F R df dr)) = true)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 E0) = true)
    (hv : Nat.ble (32 * p * z * EwB F R df dr e * X + 32 * q * z * E0 * YT + 32 * q * z * E0 * YF + 6 * p * E0 * U)
      (v * (2 ^ 25 * 2 ^ K * p * z * E0 * EwB F R df dr e)) = true) : CardLE (PosA A DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  have hE : 0 < EwB F R df dr e := PP_pos fun f r => by
    unfold eK7; split
    · decide
    · exact Nat.le_of_ble_eq_true h6
  rw [← Nat.eq_of_beq_eq_true hE0] at r0
  exact (pairA1 (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5)
    (Nat.le_of_ble_eq_true h7) hE r0 rT rF rU).mono (fun _ h => h) (div_ble hv)

end Chess.R7.W
