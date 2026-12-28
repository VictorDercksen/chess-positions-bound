import ChessBound.E7Run
import ChessBound.R7Pairs
/-!
# The number of boards with the pattern of an en passant target
-/

namespace Chess.R7.Ep
open Count R5 R6

/-! ## Shapes with changed letters -/

theorem sw_congr {u v : Nat → Nat → Sh} (e : ∀ f < 8, ∀ r < 8, u f r = v f r) {f r : Nat} (hf : f < 8) (hr : r < 8) : sw u f r = sw v f r := by
  unfold sw; rw [e f hf r hr]

theorem cols_sw {u v : Nat → Nat → Sh} (h : cols (sw u) = cols (sw v)) : cols u = cols v := by
  have h1 : ∀ f < 8, ∀ r < 8, u f r = v f r := fun f hf r hr => by
    have : ∀ f < 8, ∀ r < 8, sw u f r = sw v f r := fun f hf r hr => by rw [← ofCols_eq (sw u) hf hr, h, ofCols_eq (sw v) hf hr]
    have := sw_congr this hf hr
    rwa [sw_sw, sw_sw] at this
  unfold cols colOf
  apply List.map_congr_left; intro f hf
  apply List.map_congr_left; intro r hr
  exact h1 f (List.mem_range.1 hf) r (List.mem_range.1 hr)

section
variable {u v : Nat → Nat → Sh} (h : ∀ f r, u f r = .e ↔ v f r = .e)
include h
theorem opn_e (F R : Nat) (δ : Bool) (t i : Nat) : R5.opn u F R δ t i = R5.opn v F R δ t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold R5.opn; rw [ih]
    cases rk R t (i + 1) with
    | none => rfl
    | some r => dsimp only; rw [decide_eq_decide.2 (h _ _)]
theorem vert_e (F x y : Nat) : vert u F x y = vert v F x y := by
  unfold vert; congr 1; funext z; rw [decide_eq_decide.2 (h _ _)]
theorem mcls_e (F R f r : Nat) : mcls u F R f r = mcls v F R f r := by
  unfold mcls; simp only [vert_e h, opn_e h]
theorem bord_e (F R f : Nat) : bord u F R f = bord v F R f := by
  funext t; unfold bord; simp only [opn_e h]
end

theorem sw_ee (u : Nat → Nat → Sh) (f r : Nat) : sw u f r = .e ↔ u f r = .e := sw_e .e (by simp)
theorem mm_sw (u : Nat → Nat → Sh) (f r : Nat) : R5.mm (sw u f r) = R5.mm (u f r) := by
  unfold R5.mm
  by_cases h : u f r = .m
  · rw [ite_eq_left h, ite_eq_left ((sw_e .m (by simp)).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h ((sw_e .m (by simp)).1 h1)]
theorem Bix_sw (u : Nat → Nat → Sh) (F R f : Nat) : Bix (sw u) F R f = Bix u F R f := by
  unfold Bix offs; rw [bord_e (sw_ee u)]; simp only [mm_sw]
theorem opos_sw (u : Nat → Nat → Sh) : opos (sw u) = opos u := by
  unfold opos
  congr 1; funext f; congr 1; funext r
  by_cases h : u f r = .m
  · rw [ite_eq_left h, ite_eq_left ((sw_e .m (by simp)).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h ((sw_e .m (by simp)).1 h1)]
theorem ofl6_sw (DK : Nat) (u : Nat → Nat → Sh) (F R df dr : Nat) : ofl6 DK (sw u) F R df dr = ofl6 DK u F R df dr := by
  unfold ofl6 dcl6; rw [opos_sw]; simp only [mcls_e (sw_ee u)]
theorem gwt_sw (u : Nat → Nat → Sh) (F R f r e : Nat) (W : Fl → Nat) : gwt (sw u) F R f r e W = gwt u F R f r e W := by
  unfold gwt; rw [mcls_e (sw_ee u)]
  have e : sw u f r = swp (u f r) ∨ sw u f r = u f r := by unfold sw; split <;> simp
  rcases e with e | e <;> rw [e]
  cases u f r <;> rfl

/-! ## Boards with a pattern -/

/-- Boards of a pair of kings with at most one checker (lines of `D`'s king to the neighbouring squares) and the forced contents `C`. -/
def PosC (C : Nat → Nat → Nat) (F R df dr : Nat) (b : Board) : Prop := PosS 1 F R df dr b ∧ ∀ f < 8, ∀ r < 8, fitE (C f r) (sw (ub b) f r)

/-- `X` bounds the sum of `G` over any selection of shapes that fit `C`. -/
def RunC (C : Nat → Nat → Nat) (F R df dr : Nat) (G : (Nat → Nat → Sh) → Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  ∀ (Q : List (List Sh) → Bool) (g : List (List Sh) → Nat),
    (∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols (sw u) = l ∧ Shp u F R df dr ∧
      (∀ f < 8, ∀ r < 8, fitE (C f r) (sw u f r)) ∧ g l ≤ G u * H (pst u 8) (Bix u F R 8)) →
    S (pi (List.replicate 8 Cols)) (fun l => if Q l = true then g l else 0) ≤ X

/-- The number of boards of a pair of kings with at most one checker, from any number of runs. -/
theorem countC {C : Nat → Nat → Nat} {F R df dr D : Nat} (hdf : df < 8) (hdr : dr < 8) (rs : List Run) (hD : 0 < D)
    (h1' : ∀ r ∈ rs, RunC C F R df dr r.G (Hv r.h) r.X)
    (h2' : ∀ b, PosC C F R df dr b → NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 1 (ub b) F R df dr) * D ≤
      S rs fun r => r.a * (r.G (ub b) * Hv r.h (pst (ub b) 8) (Bix (ub b) F R 8))) :
    CardLE (PosC C F R df dr) ((S rs fun r => r.a * r.X) / D) := by
  classical
  let valid : List (List Sh) → Bool := fun l => decide (∃ b, PosC C F R df dr b ∧ cols (sw (ub b)) = l)
  let lt : List (List Sh) → List (List Piece) := fun l => pi ((ofl6 1 (ofCols l) F R df dr).map fun _ => Lt)
  let ok : List (List Sh) → List Piece → Bool := fun l τ =>
    okL (pst (sw (ofCols l)) 8).a (pst (sw (ofCols l)) 8).b (pst (sw (ofCols l)) 8).f (ofl6 1 (ofCols l) F R df dr) τ
  let L : List (List (List Sh) × List Piece) := (pi (List.replicate 8 Cols)).flatMap fun l => (lt l).map fun τ => (l, τ)
  have hcols : ∀ (b : Board), PosC C F R df dr b → pst (sw (ofCols (cols (sw (ub b))))) 8 = pst (ub b) 8 ∧
      ofl6 1 (ofCols (cols (sw (ub b)))) F R df dr = ofl6 1 (ub b) F R df dr := fun b hb =>
    ⟨pst_congr (fun f hf r hr => by rw [sw_congr (fun f hf r hr => ofCols_eq (sw (ub b)) hf hr) hf hr, sw_sw]) 8 (Nat.le_refl _),
      (ofl6_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.1.2.1.hF hb.1.2.1.hR hdf hdr).trans (ofl6_sw _ _ _ _ _ _)⟩
  have h1 : CardLE (PosC C F R df dr) (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (cols (sw (ub b)), tau b)) (fun x => valid x.1 && ok x.1 x.2) ?_ ?_
    · intro x y _ _ hxy
      exact code_inj (cols_sw (congrArg Prod.fst hxy)) (congrArg Prod.snd hxy)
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
        NN (pst (sw (ofCols l)) 8).a (pst (sw (ofCols l)) 8).b (pst (sw (ofCols l)) 8).f (ofl6 1 (ofCols l) F R df dr) * D else 0 := by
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
    if hl : ∃ b, PosC C F R df dr b ∧ cols (sw (ub b)) = l then
      r.G (ub hl.choose) * Hv r.h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 : ∀ r ∈ rs, S (pi (List.replicate 8 Cols)) (fun l => if valid l = true then gR r l else 0) ≤ r.X := fun r hr =>
    h1' r hr valid (gR r) fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1.1 hl.choose_spec.1.1.2.1, hl.choose_spec.1.2, ?_⟩
      simp only [gR, hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ l, (if valid l = true then NN (pst (sw (ofCols l)) 8).a (pst (sw (ofCols l)) 8).b (pst (sw (ofCols l)) 8).f (ofl6 1 (ofCols l) F R df dr) * D else 0) ≤
      S rs fun r => r.a * (if valid l = true then gR r l else 0) := by
    intro l
    by_cases hv : valid l = true
    · rw [ite_eq_left hv]
      have hl := of_decide_eq_true hv
      have hb := hl.choose_spec
      obtain ⟨e1, e2⟩ := hcols _ hb.1
      have e3 : cols (sw (ub hl.choose)) = l := hb.2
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

/-! ## Runs -/

theorem dcl1 {u : Nat → Nat → Sh} {df dr f r : Nat} (hne : ¬(f = df ∧ r = dr)) : dcl6 1 u df dr f r = dcls df dr f r := by
  cases hd : dcls df dr f r with
  | n =>
    unfold dcls at hd
    have h1 : ¬(absd f df ≤ 1 ∧ absd r dr ≤ 1) := fun h => by rw [ite_eq_left h] at hd; split at hd <;> cases hd
    rw [ite_eq_right h1] at hd
    have h2 : ¬ absd f df * absd r dr = 2 := fun h => by rw [ite_eq_left h] at hd; cases hd
    have h3 : ¬ max (absd f df) (absd r dr) ≤ 1 := fun h => h1 ⟨by omega, by omega⟩
    unfold dcl6
    cases hm : mcls u df dr f r with
    | h => exact absurd (mcls_h hm) h2
    | n => dsimp only; rw [ite_eq_right h3]
    | o => dsimp only; rw [ite_eq_right h3]
    | g => dsimp only; rw [ite_eq_right h3]
  | h => unfold dcl6; rw [dcls_mcls hne (by decide) hd]
  | o =>
    have h1 : absd f df ≤ 1 ∧ absd r dr ≤ 1 := Classical.byContradiction fun h => by
      unfold dcls at hd; rw [ite_eq_right h] at hd; split at hd <;> cases hd
    unfold dcl6; rw [dcls_mcls hne (by decide) hd]; dsimp only; rw [ite_eq_left (by omega)]
  | g =>
    have h1 : absd f df ≤ 1 ∧ absd r dr ≤ 1 := Classical.byContradiction fun h => by
      unfold dcls at hd; rw [ite_eq_right h] at hd; split at hd <;> cases hd
    unfold dcl6; rw [dcls_mcls hne (by decide) hd]; dsimp only; rw [ite_eq_left (by omega)]

/-- Weights for the value `val` with the factors `E`, unit `1 / K`. -/
def WV (val : Of → Nat) (E : Nat → Nat → Nat) (K df dr f r : Nat) (m : Fl) : Nat := VG val E K f r m (dcls df dr f r)
theorem WV_g {val : Of → Nat} (h : ValOK val) (E : Nat → Nat → Nat) (K df dr f r : Nat) : WV val E K df dr f r .g = WV val E K df dr f r .o := by
  unfold WV VG; rw [h.m]

/-- A run for the value `val`: `E` is the product of the factors, `K` the unit. -/
def RB (C : Nat → Nat → Nat) (F R df dr : Nat) (val : Of → Nat) (K E : Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  ∃ G, RunC C F R df dr G H X ∧ ∀ u, Shp u F R df dr → E * ((ofl6 1 u F R df dr).map val).prod ≤ G u * K ^ offs u 8

theorem RB.of {C : Nat → Nat → Nat} {F R df dr : Nat} {val : Of → Nat} (hv : ValOK val) (E : Nat → Nat → Nat) {K : Nat} (hK : 0 < K)
    (H : PS → Nat → Nat) : RB C F R df dr val K (R5.PP (eK7 E F R df dr)) H
      (S (List.range 8) fun s => VFE H (file1E F R df dr E (WV val E K df dr) C) 8 ⟨0, 0, 0, 0⟩ 0 s) := by
  refine ⟨fun u => R5.PP fun f r => gwt u F R f r (E f r) (WV val E K df dr f r), fun Q g h => ?_, fun u h => ?_⟩
  · refine shapesE F R df dr E (WV val E K df dr) C (fun f r => WV_g hv E K df dr f r) H Q g fun l h1 h2 => ?_
    obtain ⟨u, a, b, c, d⟩ := h l h1 h2
    refine ⟨u, a, b, c, ?_⟩
    rw [Bix_sw]; simp only [gwt_sw]; exact d
  · rw [ofl_prod]
    refine PP_ge (g := fun f r => gwt u F R f r (E f r) (WV val E K df dr f r)) fun f hf r hr => gwt_ge h hf hr fun hu => ?_
    have hne : ¬(f = df ∧ r = dr) := fun h1 => by rw [(h.other f hf r hr).2 h1] at hu; cases hu
    dsimp only
    rw [dcl1 hne]
    exact ceil_ge _ hK

theorem pairC {C : Nat → Nat → Nat} {F R df dr p q z E0 EB K : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hdf : df < 8) (hdr : dr < 8)
    (hT : TabN1 (ktyp F R) (ktyp df dr) Fa B c) (hq : 0 < q) (hpq : q ≤ p) (hz : 2 ≤ z) (h0 : 0 < E0) (hB : 0 < EB) {X YT YF U : Nat}
    (r0 : RB C F R df dr (val0 (ktyp df dr)) 1000 E0 (Hv (hF Fa c K)) X)
    (rT : RB C F R df dr (valC (ktyp df dr) p q true) (1000 * (p * q)) EB (Hv (hF (fun n => B n - Fa n) c K)) YT)
    (rF : RB C F R df dr (valC (ktyp df dr) p q false) (1000 * (p * q)) EB (Hv (hF (fun n => B n - Fa n) c K)) YF)
    (rU : RB C F R df dr (valU (ktyp df dr) z) (1000 * z) EB (Hv (hF B c K)) U) :
    CardLE (PosC C F R df dr) ((32 * p * z * EB * X + 32 * q * z * E0 * YT + 32 * q * z * E0 * YF + 6 * p * E0 * U) / (2 ^ 25 * 2 ^ K * p * z * E0 * EB)) := by
  obtain ⟨G0, a0, b0⟩ := r0
  obtain ⟨GT, aT, bT⟩ := rT
  obtain ⟨GF, aF, bF⟩ := rF
  obtain ⟨GU, aU, bU⟩ := rU
  have hD : 0 < 2 ^ 25 * 2 ^ K * p * z * E0 * EB :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos K)) (by omega)) (by omega)) h0) hB
  have key := countC (C := C) (F := F) (R := R) hdf hdr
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
    have hlen : (ofl6 1 (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl6; rw [List.length_map, length_opos]
    have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 (opos (ub b)) (List.Sublist.refl _) (fun p => dcl6 1 (ub b) df dr p.1 p.2)
      fun p _ c hc h => dcl6_mcls hc h
    have hce : Col6E ((df + dr) % 2 == 0) (ofl6 1 (ub b) F R df dr) := by
      refine ⟨⟨(F + R) % 2 == 0, fun x hx => ?_⟩, hfc.2.d⟩
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨fun h => col_g h, fun h => col_h (mcls_h h)⟩
    have ht := hT _ _ _ _ _ hfc.1 hce (by show (ofl6 1 (ub b) F R df dr).length + _ + _ ≤ 30; rw [hlen]; exact d1) d2 d3 d4 d5
    change NN _ _ _ (ofl6 1 (ub b) F R df dr) * 32 * 2 ^ 20 * 8000 ^ (ofl6 1 (ub b) F R df dr).length ≤
      (if badC (ofl6 1 (ub b) F R df dr) = true then B (ofl6 1 (ub b) F R df dr).length else Fa (ofl6 1 (ub b) F R df dr).length) *
      c (ofl6 1 (ub b) F R df dr).length _ _ _ * wt6N _ (ofl6 1 (ub b) F R df dr) * (32 + 3 * bad6 (ofl6 1 (ub b) F R df dr)) at ht
    simp only [S_cons, S_nil, Nat.add_zero]
    rw [d8, d8, d8]
    have b0 := b0 _ hs; have bT := bT _ hs; have bF := bF _ hs; have bU := bU _ hs
    have iT := ind_le true hq hpq (ofl6 1 (ub b) F R df dr)
    have iF := ind_le false hq hpq (ofl6 1 (ub b) F R df dr)
    have iU := bad_le hz (ofl6 1 (ub b) F R df dr)
    have hfb := facB_le (Fa (offs (ub b) 8)) (B (offs (ub b) 8)) (ofl6 1 (ub b) F R df dr)
    have e0 : ∀ φ : Nat → Nat, φ (offs (ub b) 8) * c (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f * 2 ^ K ≤
        8 ^ offs (ub b) 8 * hF φ c K (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := fun φ => hF_ok φ c K _ _ _ _
    have h0 := e0 Fa; have h1 := e0 fun n => B n - Fa n; have h3 := e0 B
    have w0 : ((ofl6 1 (ub b) F R df dr).map (val0 (ktyp df dr))).prod = wt6N (ktyp df dr) (ofl6 1 (ub b) F R df dr) := rfl
    have wC : ∀ X, ((ofl6 1 (ub b) F R df dr).map (valC (ktyp df dr) p q X)).prod =
        wt6N (ktyp df dr) (ofl6 1 (ub b) F R df dr) * ((ofl6 1 (ub b) F R df dr).map (betN p q X)).prod := fun X => prod_mul _ _ _
    have wU : ((ofl6 1 (ub b) F R df dr).map (valU (ktyp df dr) z)).prod =
        wt6N (ktyp df dr) (ofl6 1 (ub b) F R df dr) * ((ofl6 1 (ub b) F R df dr).map fun x => bet7 z x.m x.d).prod := prod_mul _ _ _
    rw [w0] at b0; rw [wC] at bT bF; rw [wU] at bU
    rw [hlen] at ht iT iF iU
    generalize ofl6 1 (ub b) F R df dr = l at ht b0 bT bF bU iT iF iU hfb ⊢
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

end Chess.R7.Ep
