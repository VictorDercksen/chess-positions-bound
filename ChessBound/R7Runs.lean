import ChessBound.R7Card3
import ChessBound.R7ShpV
/-!
# Counting with any number of runs

`countS`, `countP`: the counts of `R7Card1` and `R7Card3` for any finite list of runs. A run has a weight `G` of a shape, values at the end `h`, a bound `X` for the
sum over the shapes and a factor `a`. What is left for a table is one inequality for each board.
-/

namespace Chess.R7
open Count R5 R6 DC

/-- `X` bounds the sum of `G` over any selection of shapes. -/
def RunS (F R df dr : Nat) (G : (Nat → Nat → Sh) → Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  ∀ (Q : List (List Sh) → Bool) (g : List (List Sh) → Nat),
    (∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧ g l ≤ G u * H (pst u 8) (Bix u F R 8)) →
    S (pi (List.replicate 8 Cols)) (fun l => if Q l = true then g l else 0) ≤ X

structure Run where
  a : Nat
  G : (Nat → Nat → Sh) → Nat
  h : Nat → Nat → Nat → Nat → Nat
  X : Nat

/-- The number of boards of a pair of kings with at most one checker, from any number of runs. -/
theorem countS {DK F R df dr D : Nat} (hdf : df < 8) (hdr : dr < 8) (rs : List Run) (hD : 0 < D)
    (h1' : ∀ r ∈ rs, RunS F R df dr r.G (Hv r.h) r.X)
    (h2' : ∀ b, PosS DK F R df dr b → NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) * D ≤
      S rs fun r => r.a * (r.G (ub b) * Hv r.h (pst (ub b) 8) (Bix (ub b) F R 8))) :
    CardLE (PosS DK F R df dr) ((S rs fun r => r.a * r.X) / D) := by
  classical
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
  let gR : Run → List (List Sh) → Nat := fun r l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      r.G (ub hl.choose) * Hv r.h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 : ∀ r ∈ rs, S (pi (List.replicate 8 Cols)) (fun l => if valid l = true then gR r l else 0) ≤ r.X := fun r hr =>
    h1' r hr valid (gR r) fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, ?_⟩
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

/-- The same for shapes with a pattern, weighted sum over the patterns. -/
def RunP (DK F R df dr : Nat) (G : DC.Pat → (Nat → Nat → Sh) → Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  ∀ (Q : DC.Pat → List (List Sh) → Bool) (g : DC.Pat → List (List Sh) → Nat),
    (∀ q, ∀ l ∈ pi (List.replicate 8 Cols), Q q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧
      (∀ f < 8, ∀ r < 8, fitC (codeQ (qs df dr) q f r) (u f r)) ∧ g q l ≤ G q u * H (pst u 8) (Bix u F R 8)) →
    S (pats DK (qs df dr)) (fun q => rT q.ty * S (pi (List.replicate 8 Cols)) fun l => if Q q l = true then g q l else 0) ≤ X

structure Run2 where
  a : Nat
  G : DC.Pat → (Nat → Nat → Sh) → Nat
  h : Nat → Nat → Nat → Nat → Nat
  X : Nat

/-- The number of boards of a pair of kings with a double check pattern, from any number of runs. -/
theorem countP {DK F R df dr D : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8) (rs : List Run2) (hD : 0 < D)
    (h1' : ∀ r ∈ rs, RunP DK F R df dr r.G (Hv r.h) r.X)
    (h2' : ∀ b q, PosP DK F R df dr b → Shw DK b (qs df dr) q →
      NN2 (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl62 (ub b) F R df dr ((mkS q).map sfr)) (mkL (qs df dr) q) * D ≤
      S rs fun r => r.a * (rT q.ty * (r.G q (ub b) * Hv r.h (pst (ub b) 8) (Bix (ub b) F R 8)))) :
    CardLE (PosP DK F R df dr) ((S rs fun r => r.a * r.X) / D) := by
  classical
  let K := qs df dr
  -- a pattern for every board
  let qb : Board → DC.Pat := fun b => if hb : PosP DK F R df dr b then (posP_shw hb).choose else ⟨.kO, 0, 0⟩
  have hqb : ∀ b, PosP DK F R df dr b → Shw DK b K (qb b) := by
    intro b hb; simp only [qb, hb, dite_true]; exact (posP_shw hb).choose_spec
  let valid : DC.Pat → List (List Sh) → Bool := fun q l => decide (∃ b, PosP DK F R df dr b ∧ Shw DK b K q ∧ cols (ub b) = l)
  let ol : DC.Pat → List (List Sh) → List Of := fun q l => ofl62 (ofCols l) F R df dr ((mkS q).map sfr)
  let ok : DC.Pat → List (List Sh) → List Piece → List Kind → Bool := fun q l τ κ =>
    okZ (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f
      ((ol q l).zip τ ++ ((mkL K q).zip κ).map fun y => (⟨.n, .n, y.1.2⟩, ⟨.white, y.2⟩))
  let L : List (DC.Pat × List (List Sh) × List Piece × List Kind) := (pats DK K).flatMap fun q => (pi (List.replicate 8 Cols)).flatMap fun l =>
    (pi ((ol q l).map fun _ => Lt)).flatMap fun τ => (pi ((mkL K q).map (·.1))).map fun κ => (q, l, τ, κ)
  have hcols : ∀ (b : Board) (q : DC.Pat), PosP DK F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ol q (cols (ub b)) = ofl62 (ub b) F R df dr ((mkS q).map sfr) := fun b q hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl62_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.2.1.hF hb.2.1.hR _⟩
  have h1 : CardLE (PosP DK F R df dr) (S L fun x => if (valid x.1 x.2.1 && ok x.1 x.2.1 x.2.2.1 x.2.2.2) = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (qb b, cols (ub b), tau2 b (qb b), kap b (qb b))) (fun x => valid x.1 x.2.1 && ok x.1 x.2.1 x.2.2.1 x.2.2.2) ?_ ?_
    · intro x y hx hy hxy
      have e1 : qb x = qb y := congrArg Prod.fst hxy
      have e2 : cols (ub x) = cols (ub y) := congrArg (fun z => z.2.1) hxy
      have e3 : tau2 x (qb x) = tau2 y (qb y) := congrArg (fun z => z.2.2.1) hxy
      have e4 : kap x (qb x) = kap y (qb y) := congrArg (fun z => z.2.2.2) hxy
      have hx' := hqb x hx
      rw [e1] at hx' e3 e4
      exact code_inj2 hx' (hqb y hy) e2 e3 e4
    · intro b hb
      have hs := hqb b hb
      obtain ⟨e1, e2⟩ := hcols b (qb b) hb
      refine ⟨?_, ?_⟩
      · simp only [L, List.mem_flatMap, List.mem_map]
        refine ⟨_, hs.mem, _, cols_mem _, _, ?_, _, ?_, rfl⟩
        · rw [e2]
          unfold tau2 ofl62
          rw [List.map_map]
          exact mem_pi_map _ (fun _ => Lt) _ fun p hp => (pcAt_mem (mem_opos (List.mem_filter.1 hp).1).2.2).2
        · have e : (mkL K (qb b)).map (·.1) = mkK K (qb b) := by unfold mkL mkK mkS; split <;> rfl
          rw [e]
          obtain ⟨kd, k1, k2⟩ := hs.x
          obtain ⟨kd', k3, k4⟩ := hs.y
          have px : (pcAt b (sfr (qb b).x)).kind = kd := by unfold pcAt; rw [qs_sfr, k2]; rfl
          have py : (pcAt b (sfr (qb b).y)).kind = kd' := by unfold pcAt; rw [qs_sfr, k4]; rfl
          unfold mkK kap mkS
          split
          · simp only [List.map_cons, List.map_nil, px]
            exact mem_pi_map [()] (fun _ => (qb b).kx) (fun _ => kd) fun _ _ => k1
          · simp only [List.map_cons, List.map_nil, px, py]
            exact mem_pi_map [true, false] (fun t => if t then (qb b).kx else (qb b).ky K) (fun t => if t then kd else kd')
              (by intro s _; cases s <;> simp [k1, k3])
      · simp only [Bool.and_eq_true, valid, ok, decide_eq_true_eq]
        refine ⟨⟨b, hb, hs, rfl⟩, ?_⟩
        rw [e1, e2]; exact okZ_board hDK hb.1 hb.2.1 hs
  refine h1.mono (fun _ h => h) ?_
  rw [Nat.le_div_iff_mul_le hD]
  have h2 : (S L fun x => if (valid x.1 x.2.1 && ok x.1 x.2.1 x.2.2.1 x.2.2.2) = true then 1 else 0) * D =
      S (pats DK K) fun q => S (pi (List.replicate 8 Cols)) fun l => if valid q l = true then
        NN2 (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol q l) (mkL K q) * D else 0 := by
    rw [← S_mul_right]
    simp only [L]
    rw [S_flatMap]
    apply S_congr; intro q _
    rw [S_flatMap]
    apply S_congr; intro l _
    rw [S_flatMap]
    by_cases hv : valid q l = true
    · simp only [S_map, hv, Bool.true_and, ite_true, S_mul_right]; rfl
    · have hv : valid q l = false := by simpa using hv
      simp [S_map, hv, S_zero]
  rw [h2]
  let gR : Run2 → DC.Pat → List (List Sh) → Nat := fun r q l =>
    if hl : ∃ b, PosP DK F R df dr b ∧ Shw DK b K q ∧ cols (ub b) = l then
      r.G q (ub hl.choose) * Hv r.h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 : ∀ r ∈ rs, S (pats DK K) (fun q => rT q.ty * S (pi (List.replicate 8 Cols)) fun l => if valid q l = true then gR r q l else 0) ≤ r.X := fun r hr =>
    h1' r hr valid (gR r) fun q l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1,
        fun f hf r hr => hl.choose_spec.2.1.fit f r hf hr, ?_⟩
      simp only [gR, hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ q l, (if valid q l = true then NN2 (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ol q l) (mkL K q) * D else 0) ≤
      S rs fun r => r.a * (rT q.ty * (if valid q l = true then gR r q l else 0)) := by
    intro q l
    by_cases hv : valid q l = true
    · rw [ite_eq_left hv]
      have hl := of_decide_eq_true hv
      have hb := hl.choose_spec
      obtain ⟨e1, e2⟩ := hcols _ q hb.1
      have e3 : cols (ub hl.choose) = l := hb.2.2
      rw [e3] at e1 e2
      rw [e1, e2]
      refine Nat.le_trans (h2' _ q hb.1 hb.2.1) (Nat.le_of_eq (S_congr fun r _ => ?_))
      rw [ite_eq_left hv]
      simp only [gR, hl, dite_true]
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun q _ => S_mono fun l _ => h3 q l) ?_
  refine Nat.le_trans (Nat.le_of_eq (S_congr fun q _ => S_comm _ _ _)) ?_
  rw [S_comm]
  refine S_mono fun r hr => ?_
  simp only [S_mul_left]
  exact Nat.mul_le_mul_left _ (s1 r hr)

/-! ## Runs -/

/-- Exact classes at `D`'s king. -/
theorem RunS.ofV {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} (hV : VOK V) {DK F R df dr : Nat} (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK)
    {H : PS → Nat → Nat} {X : Nat} (hX : S (List.range 8) (fun s => VF7 H (fileV E V DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RunS F R df dr (fun u => gAV E V u DK F R df dr) H X := fun Q g h =>
  Nat.le_trans (shapesV hV DK F R df dr hdf hdr hDK H Q g h) hX

/-- One state. -/
theorem RunS.of1 {E : Nat → Nat → Nat} {W : Nat → Nat → Fl → Nat} (hW : ∀ f r, W f r .g = W f r .o) {F R df dr : Nat}
    {H : PS → Nat → Nat} {X : Nat} (hX : S (List.range 8) (fun s => VF7 H (file1 F R df dr E W fun _ _ => 0) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RunS F R df dr (fun u => gA1 u F R E W fun _ _ => 0) H X := fun Q g h =>
  Nat.le_trans (shapes1 F R df dr E W (fun _ _ => 0) hW H Q g fun l h1 h2 => by
    obtain ⟨u, a, b, c⟩ := h l h1 h2
    exact ⟨u, a, b, fun _ _ _ _ => trivial, c⟩) hX

/-- The automaton of the patterns. -/
theorem RunP.ofA {DK F R df dr : Nat} {au : Nat → Au} (hA : AuOK DK df dr au) {H : PS → Nat → Nat} {X : Nat}
    (hX : S (List.range 8) (fun s => VF7 H (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RunP DK F R df dr (fun q u => gA1 u F R (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) q)) H X := fun Q g h => by
  refine Nat.le_trans (S_mono fun q _ => Nat.mul_le_mul_left _ (shapes1 F R df dr (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) q) (fun f r => rfl)
    H (Q q) (g q) fun l h1 h2 => h q l h1 h2)) (Nat.le_trans ?_ hX)
  simp only [← S_mul_left]
  rw [S_comm]
  exact S_mono fun s _ => auto_ge hA H s

/-- One state for all patterns. -/
theorem RunP.of1 {E : Nat → Nat → Nat} {W : Nat → Nat → Fl → Nat} (hW : ∀ f r, W f r .g = W f r .o) {DK F R df dr : Nat}
    {H : PS → Nat → Nat} {ρ Y : Nat} (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hY : S (List.range 8) (fun s => VF7 H (file1 F R df dr E W fun _ _ => 0) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y) :
    RunP DK F R df dr (fun _ u => gA1 u F R E W fun _ _ => 0) H (ρ * Y) := fun Q g h => by
  refine Nat.le_trans (S_mono fun q _ => Nat.mul_le_mul_left _ (Nat.le_trans (shapes1 F R df dr E W (fun _ _ => 0) hW
    H (Q q) (g q) fun l h1 h2 => by
      obtain ⟨u, a, b, _, c⟩ := h q l h1 h2
      exact ⟨u, a, b, fun _ _ _ _ => trivial, c⟩) hY)) ?_
  rw [S_mul_right]
  exact Nat.mul_le_mul_right _ hρ

end Chess.R7
