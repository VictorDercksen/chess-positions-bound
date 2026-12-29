import ChessBound.R9Paw
/-!
# Pawn run of stage C: boards of a pair of kings

A white pawn on `(q, r0)` attacks `D`'s king, and at most one man does. So no officer does, and the table for patterns without marked officers applies.
-/

namespace Chess.R7.W
open Count R5 R6 DC

/-- The pieces `τ` fit the officers `l`, none of them attacks `D`'s king. -/
def okP (a b f : Nat) (l : List Of) (τ : List Piece) : Bool := okZ a b f (l.zip τ)
def NNP (a b f : Nat) (l : List Of) : Nat := S (pi (l.map fun _ => Lt)) fun τ => if okP a b f l τ then 1 else 0

theorem NN2_nil (a b f : Nat) (l : List Of) : NN2 a b f l [] = NNP a b f l := by
  unfold NN2 NNP okP
  apply S_congr; intro τ _
  simp [pi]

/-- The pawn on `(q, r0)` attacks `D`'s king. -/
theorem pawn_attack {b : Board} {q r0 df dr DK : Nat} (hdf : df < 8) (hdr : dr < 8) (hq : q < 8) (h1 : q = df + 1 ∨ df = q + 1) (h2 : dr = r0 + 1)
    (hu : ub b q r0 = .w) : atkFrom b .white (qs df dr) (qs q r0) = true ∧ within b DK (qs df dr) (qs q r0) = true ∧ b (qs q r0) = some ⟨.white, .pawn⟩ := by
  have hb : b (qs q r0) = some ⟨.white, .pawn⟩ := by
    unfold ub shOf at hu
    cases hh : b (qs q r0) with
    | none => rw [hh] at hu; cases hu
    | some p => obtain ⟨c, k⟩ := p; rw [hh] at hu; cases c <;> cases k <;> first | rfl | (simp at hu)
  refine ⟨hits_attack hb (.inr (.inr (.inl ⟨rfl, ?_⟩))), ?_, hb⟩
  · rcases h1 with h1 | h1
    · left
      rw [shift_eq]; simp only [file, rank, qs, fwd]; omega
    · right
      rw [shift_eq]; simp only [file, rank, qs, fwd]; omega
  · unfold within; rw [hb]; rfl

theorem okP_board {b : Board} {DK F R df dr q r0 : Nat} (hn : Nrm b) (hr : One DK .white b) (hk : Kg b F R df dr) (hq : q < 8)
    (h1 : q = df + 1 ∨ df = q + 1) (h2 : dr = r0 + 1) (hu : ub b q r0 = .w) :
    okP (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) (tau b) = true := by
  have h0 := okL6 hn hr hk
  have hz : (ofl6 DK (ub b) F R df dr).zip (tau b) = (opos (ub b)).map fun p =>
      ((⟨mcls (ub b) F R p.1 p.2, dcl6 DK (ub b) df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    unfold ofl6 tau; rw [List.zip_map']
  obtain ⟨a1, a2, a3⟩ := pawn_attack (DK := DK) hk.hdf hk.hdr hq h1 h2 hu
  unfold okL at h0
  unfold okP okZ
  dsimp only at h0
  rw [hz] at h0 ⊢
  simp only [Bool.and_eq_true] at h0 ⊢
  obtain ⟨⟨⟨⟨b1, _⟩, b3⟩, b4⟩, b5⟩ := h0
  refine ⟨⟨⟨⟨b1, ?_⟩, b3⟩, b4⟩, ?_⟩
  · rw [List.all_eq_true]
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    have hm := mem_opos hp
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hc : (pcAt b p).color = .white
    · right
      apply Classical.byContradiction; intro hh
      have hh : hits (dcl6 DK (ub b) df dr p.1 p.2) (pcAt b p).kind = true := by simpa using hh
      have pc : b (qs p.1 p.2) = some ⟨(pcAt b p).color, (pcAt b p).kind⟩ := (pcAt_mem hm.2.2).1
      have nk : ¬(p.1 = df ∧ p.2 = dr) := by
        rintro ⟨e1, e2⟩; have hm := hm.2.2; rw [e1, e2] at hm; unfold ub at hm; rw [hk.bk] at hm; cases hm
      obtain ⟨w1, w2⟩ := within_hits hk.hdf hk.hdr hm.1 hm.2.1 pc hh
      have g1 := mcls_hits (b := b) (c := .white) hk.hdf hk.hdr hm.1 hm.2.1 nk w1
      have := hr _ _ _ hk.bk (hits_attack (by rw [pc, hc]) g1) w2 a1 a2
      have hu' := hm.2.2
      unfold ub at hu'
      rw [this, a3] at hu'; cases hu'
    · left; exact hc
  · have hlen : ((opos (ub b)).map fun p => ((⟨mcls (ub b) F R p.1 p.2, dcl6 DK (ub b) df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)).length =
        (ofl6 DK (ub b) F R df dr).length := by unfold ofl6; simp
    rw [hlen]; exact b5

/-- The number of boards of a pair of kings with at most one checker, from any number of runs. -/
theorem countP {DK F R df dr D : Nat} {A : (Nat → Nat → Sh) → Prop} (hdf : df < 8) (hdr : dr < 8)
    (hok : ∀ b, PosA A DK F R df dr b → okP (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) (tau b) = true) (rs : List Run) (hD : 0 < D)
    (h1' : ∀ r ∈ rs, RunA A F R df dr r.G (Hv r.h) r.X)
    (h2' : ∀ b, PosA A DK F R df dr b → NNP (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) * D ≤
      S rs fun r => r.a * (r.G (ub b) * Hv r.h (pst (ub b) 8) (Bix (ub b) F R 8))) :
    CardLE (PosA A DK F R df dr) ((S rs fun r => r.a * r.X) / D) := by
  classical
  let valid : List (List Sh) → Bool := fun l => decide (∃ b, PosA A DK F R df dr b ∧ cols (ub b) = l)
  let lt : List (List Sh) → List (List Piece) := fun l => pi ((ofl6 DK (ofCols l) F R df dr).map fun _ => Lt)
  let ok : List (List Sh) → List Piece → Bool := fun l τ =>
    okP (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) τ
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
        rw [e1, e2]; exact hok b hb
  refine h1.mono (fun _ h => h) ?_
  rw [Nat.le_div_iff_mul_le hD]
  have h2 : (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) * D =
      S (pi (List.replicate 8 Cols)) fun l => if valid l = true then
        NNP (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) * D else 0 := by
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
  have h3 : ∀ l, (if valid l = true then NNP (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) * D else 0) ≤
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

/-! ## The table and the numbers -/

/-- Weights for patterns without marked officers, times 512. -/
def valP (x : Of) : Nat := wM x.m * wD2 x.d
def valPU (z : Nat) (x : Of) : Nat := valP x * bet7 z x.m x.d
theorem valP_ok : ValOK valP := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem valPU_ok (z : Nat) : ValOK (valPU z) := ⟨fun d _ => by cases d <;> rfl, fun m _ => by cases m <;> rfl⟩

/-- TABLE SIDE, pawn run: no officer attacks `D`'s king; `B n` is the factor for all shapes with `n` officers. -/
def TabP (tm td : Nat) (B : Nat → Nat) (c : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (l : List Of) (cc : Bool) (a b f : Nat),
  Few6 tm td l → Col6E cc l → l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l [] * 16 * 2 ^ 20 * 512 ^ l.length ≤ B l.length * c l.length a b f * wt62 l * (16 + 3 * bad6 l)

theorem pairP {DK F R df dr q r0 z E0 EB K : Nat} {B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hdf : df < 8) (hdr : dr < 8) (hq : q < 8)
    (g1 : q = df + 1 ∨ df = q + 1) (g2 : dr = r0 + 1)
    (hT : TabP (ktyp F R) (ktyp df dr) B c) (hz : 2 ≤ z) (h0 : 0 < E0) (hB : 0 < EB) {X U : Nat}
    (r0' : RBA (AP q r0) DK F R df dr valP 64 E0 (Hv (hF B c K)) X)
    (rU : RBA (AP q r0) DK F R df dr (valPU z) (64 * z) EB (Hv (hF B c K)) U) :
    CardLE (PosA (AP q r0) DK F R df dr) ((16 * z * EB * X + 6 * E0 * U) / (2 ^ 24 * 2 ^ K * z * E0 * EB)) := by
  obtain ⟨G0, a0, b0⟩ := r0'
  obtain ⟨GU, aU, bU⟩ := rU
  have hD : 0 < 2 ^ 24 * 2 ^ K * z * E0 * EB :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos K)) (by omega)) h0) hB
  have key := countP (A := AP q r0) (DK := DK) (F := F) (R := R) hdf hdr (fun b hb => okP_board hb.1.1 hb.1.2.2 hb.1.2.1 hq g1 g2 hb.2.1)
    [⟨16 * z * EB, G0, hF B c K, X⟩, ⟨6 * E0, GU, hF B c K, U⟩] hD ?_ ?_
  · simp only [S_cons, S_nil, Nat.add_zero] at key; exact key
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> assumption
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
    rw [NN2_nil] at ht
    change NNP _ _ _ (ofl6 DK (ub b) F R df dr) * 16 * 2 ^ 20 * 512 ^ (ofl6 DK (ub b) F R df dr).length ≤
      B (ofl6 DK (ub b) F R df dr).length * c (ofl6 DK (ub b) F R df dr).length _ _ _ * wt62 (ofl6 DK (ub b) F R df dr) *
        (16 + 3 * bad6 (ofl6 DK (ub b) F R df dr)) at ht
    simp only [S_cons, S_nil, Nat.add_zero]
    rw [d8]
    have b0 := b0 _ hs; have bU := bU _ hs
    have iU := bad_le hz (ofl6 DK (ub b) F R df dr)
    have h3 : B (offs (ub b) 8) * c (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f * 2 ^ K ≤
        8 ^ offs (ub b) 8 * hF B c K (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := hF_ok B c K _ _ _ _
    have w0 : ((ofl6 DK (ub b) F R df dr).map valP).prod = wt62 (ofl6 DK (ub b) F R df dr) := rfl
    have wU : ((ofl6 DK (ub b) F R df dr).map (valPU z)).prod =
        wt62 (ofl6 DK (ub b) F R df dr) * ((ofl6 DK (ub b) F R df dr).map fun x => bet7 z x.m x.d).prod := prod_mul _ _ _
    rw [w0] at b0; rw [wU] at bU
    rw [hlen] at ht iU
    generalize ofl6 DK (ub b) F R df dr = l at ht b0 bU iU ⊢
    generalize (l.map fun x => bet7 z x.m x.d).prod = PU at bU iU
    generalize wt62 l = w at ht b0 bU
    generalize bad6 l = y at ht iU
    generalize B (offs (ub b) 8) = f3 at ht h3
    generalize NNP _ _ _ _ = x at ht ⊢
    generalize hF B c K _ _ _ _ = v at h3 ⊢
    generalize c _ _ _ _ = k at ht h3
    generalize G0 (ub b) = g0 at b0 ⊢
    generalize GU (ub b) = gU at bU ⊢
    generalize offs (ub b) 8 = n at ht b0 bU iU h3
    have cU : EB * w * y * z ≤ 2 * gU * 64 ^ n := by
      apply Nat.le_of_mul_le_mul_right (c := z ^ n) _ (Nat.pow_pos (by omega))
      calc EB * w * y * z * z ^ n = EB * w * (y * z ^ (n + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ EB * w * (2 * PU) := Nat.mul_le_mul_left _ iU
        _ = 2 * (EB * (w * PU)) := by ac_rfl
        _ ≤ 2 * (gU * (64 * z) ^ n) := Nat.mul_le_mul_left _ bU
        _ = 2 * gU * 64 ^ n * z ^ n := by rw [Nat.mul_pow]; ac_rfl
    have e8 : (512 : Nat) ^ n = 8 ^ n * 64 ^ n := by rw [← Nat.mul_pow]
    apply Nat.le_of_mul_le_mul_right (c := 512 ^ n) _ (Nat.pow_pos (by decide))
    calc x * (2 ^ 24 * 2 ^ K * z * E0 * EB) * 512 ^ n = (x * 16 * 2 ^ 20 * 512 ^ n) * (2 ^ K * z * E0 * EB) := by
          rw [show (2 : Nat) ^ 24 = 16 * 2 ^ 20 from rfl]; ac_rfl
      _ ≤ (f3 * k * w * (16 + 3 * y)) * (2 ^ K * z * E0 * EB) := Nat.mul_le_mul_right _ ht
      _ = (f3 * k * 2 ^ K) * (16 * z * EB * (E0 * w)) + (f3 * k * 2 ^ K) * (3 * E0 * (EB * w * y * z)) := by
          rw [Nat.mul_add, Nat.add_mul]; congr 1 <;> ac_rfl
      _ ≤ (8 ^ n * v) * (16 * z * EB * (g0 * 64 ^ n)) + (8 ^ n * v) * (3 * E0 * (2 * gU * 64 ^ n)) :=
          Nat.add_le_add (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ b0)) (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ cU))
      _ = (16 * z * EB * (g0 * v) + 6 * E0 * (gU * v)) * 512 ^ n := by
          rw [e8, show (6 : Nat) = 3 * 2 from rfl, Nat.add_mul]; congr 1 <;> ac_rfl

/-- A pair of kings, pawn run, with the check of the numbers. -/
theorem P1_pair {DK F R df dr q r0 z E0 e K v : Nat} {L : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat} {E : Nat → Nat → Nat}
    {X U : Nat} (hT : TabP (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) c)
    (h0 : RBA (AP q r0) DK F R df dr valP 64 (R5.PP (eK7 E F R df dr)) (Hv (hF (facL L g (ktyp df dr)) c K)) X)
    (hU : RBA (AP q r0) DK F R df dr (valPU z) (64 * z) (EwB F R df dr e) (Hv (hF (facL L g (ktyp df dr)) c K)) U)
    (hE0 : Nat.beq E0 (R5.PP (eK7 E F R df dr)) = true)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.blt q 8 && (Nat.beq q (df + 1) || Nat.beq df (q + 1)) && Nat.beq dr (r0 + 1) &&
      Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 E0) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * E0 * U) (v * (2 ^ 24 * 2 ^ K * z * E0 * EwB F R df dr e)) = true) :
    CardLE (PosA (AP q r0) DK F R df dr) v := by
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hs
  have hE : 0 < EwB F R df dr e := PP_pos fun f r => by
    unfold eK7; split
    · decide
    · exact Nat.le_of_ble_eq_true h7
  rw [← Nat.eq_of_beq_eq_true hE0] at h0
  exact (pairP (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3)
    (h4.elim (fun h => .inl (Nat.eq_of_beq_eq_true h)) fun h => .inr (Nat.eq_of_beq_eq_true h)) (Nat.eq_of_beq_eq_true h5) hT (Nat.le_of_ble_eq_true h6)
    (Nat.le_of_ble_eq_true h8) hE h0 hU).mono (fun _ h => h) (div_ble hv)

end Chess.R7.W
