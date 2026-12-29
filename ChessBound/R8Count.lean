import ChessBound.R7PairB
import ChessBound.R8Lin
/-!
# Counting with the classes `dclV` at `D`'s king, two checkers
-/

namespace Chess.R7.V
open Count R5 R6 DC

/-- The officers that are not marked, with the classes of the lines on the file and the rank to distance `DK`. -/
def ofl8 (DK : Nat) (u : Nat → Nat → Sh) (F R df dr : Nat) (mks : List (Nat × Nat)) : List Of :=
  ((opos u).filter fun p => decide (p ∉ mks)).map fun p => ⟨mcls u F R p.1 p.2, dclV DK u df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩

theorem ofl8_congr {DK F R df dr : Nat} {u v : Nat → Nat → Sh} (e : ∀ f < 8, ∀ r < 8, u f r = v f r) (hF : F < 8) (hR : R < 8) (hdf : df < 8) (hdr : dr < 8)
    (mks : List (Nat × Nat)) : ofl8 DK u F R df dr mks = ofl8 DK v F R df dr mks := by
  unfold ofl8
  rw [opos_congr e]
  apply List.map_congr_left
  intro p hp
  have := mem_opos (List.mem_filter.1 hp).1
  rw [mcls_congr e hF hR this.1 this.2.1]
  unfold dclV dcl6
  rw [mcls_congr e hdf hdr this.1 this.2.1]

theorem dclV_mcls {DK : Nat} {u : Nat → Nat → Sh} {df dr f r : Nat} {c : Fl} (hc : c ≠ .n) (h : dclV DK u df dr f r = c) : mcls u df dr f r = c := by
  unfold dclV at h; split at h
  · exact dcl6_mcls hc h
  · exact dcl6_mcls hc h

theorem within_mono {b : Board} {m n : Nat} (h : m ≤ n) {k x : Sq} (hw : within b m k x = true) : within b n k x = true := by
  unfold within at *
  split at hw
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hw ⊢
    rcases hw with hw | hw
    · exact .inl hw
    · exact .inr (Nat.le_trans hw h)
  · cases hw

theorem within_hits8 {b : Board} {DK df dr f r : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8) (hf : f < 8) (hr : r < 8) {c : Color} {kd : Kind}
    (hp : b (qs f r) = some ⟨c, kd⟩) (h : hits (dclV DK (ub b) df dr f r) kd = true) :
    hits (mcls (ub b) df dr f r) kd = true ∧ within b DK (qs df dr) (qs f r) = true := by
  unfold dclV at h; split at h
  · exact within_hits hdf hdr hf hr hp h
  · obtain ⟨h1, h2⟩ := within_hits hdf hdr hf hr hp h
    exact ⟨h1, within_mono hDK h2⟩

section
variable {DK : Nat} {b : Board} {F R df dr : Nat} {q : DC.Pat}

theorem okZ_board8 (hDK : 1 ≤ DK) (hn : Nrm b) (hk : Kg b F R df dr) (h : Shw DK b (qs df dr) q) :
    okZ (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
      ((ofl8 DK (ub b) F R df dr ((mkS q).map sfr)).zip (tau2 b q) ++
        ((mkL (qs df dr) q).zip (kap b q)).map fun y => (⟨.n, .n, y.1.2⟩, ⟨.white, y.2⟩)) = true := by
  have h0 := okL_board hn hk
  have hz : (ofl (ub b) F R df dr).zip (tau b) = (opos (ub b)).map fun p =>
      ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    unfold ofl tau; rw [List.zip_map']
  have hz2 : (ofl8 DK (ub b) F R df dr ((mkS q).map sfr)).zip (tau2 b q) =
      ((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dclV DK (ub b) df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    unfold ofl8 tau2; rw [List.zip_map']
  have hz3 : (((mkL (qs df dr) q).zip (kap b q)).map fun y => ((⟨.n, .n, y.1.2⟩ : Of), (⟨.white, y.2⟩ : Piece))) =
      (mkS q).map fun s => (⟨.n, .n, drk (sfr s)⟩, ⟨.white, (pcAt b (sfr s)).kind⟩) := by
    unfold mkL mkK kap mkS; split <;> rfl
  have hw : ∀ s ∈ mkS q, (⟨.white, (pcAt b (sfr s)).kind⟩ : Piece) = pcAt b (sfr s) := by
    intro s hs; obtain ⟨_, kd, _, h2⟩ := h.mks_mem s hs; rw [h2]
  have hlen : (ofl (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl; rw [List.length_map, length_opos]
  have hexc : ∀ c, exL c ((((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dclV DK (ub b) df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) ++
        (mkS q).map fun s => (⟨.n, .n, drk (sfr s)⟩, ⟨.white, (pcAt b (sfr s)).kind⟩)) =
      exL c ((opos (ub b)).map fun p => ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) := by
    intro c
    rw [exL_exB, exL_exB]
    apply exB_perm
    have := h.perm.map fun p => (drk p, pcAt b p)
    rw [List.map_append, List.map_map] at this
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    refine (List.Perm.of_eq ?_).trans this
    congr 1
    apply List.map_congr_left; intro s hs
    simp only [Function.comp]; rw [hw s hs]
  unfold okL at h0
  unfold okZ
  dsimp only at h0
  rw [hz] at h0
  rw [hz2, hz3]
  simp only [Bool.and_eq_true] at h0 ⊢
  obtain ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ := h0
  rw [hexc, hexc]
  have hl2 := h.perm.length_eq
  rw [List.length_append, List.length_map] at hl2
  refine ⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, ?_⟩
  · rw [List.all_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true] at h1 ⊢
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      have := h1 _ (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
      exact this
    · rw [List.all_eq_true]; intro y hy
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hy
      simp
  · rw [List.all_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨hp, hpm⟩ := List.mem_filter.1 hp
      have hpm := of_decide_eq_true hpm
      have hm := mem_opos hp
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hc : (pcAt b p).color = .white
      · right
        apply Classical.byContradiction; intro hh
        have hh : hits (dclV DK (ub b) df dr p.1 p.2) (pcAt b p).kind = true := by simpa using hh
        have pc : b (qs p.1 p.2) = some ⟨(pcAt b p).color, (pcAt b p).kind⟩ := (pcAt_mem hm.2.2).1
        have nk : ¬(p.1 = df ∧ p.2 = dr) := by
          rintro ⟨e1, e2⟩; have hm := hm.2.2; rw [e1, e2] at hm; unfold ub at hm; rw [hk.bk] at hm; cases hm
        obtain ⟨w1, w2⟩ := within_hits8 hDK hk.hdf hk.hdr hm.1 hm.2.1 pc hh
        have g1 := mcls_hits (b := b) (c := .white) hk.hdf hk.hdr hm.1 hm.2.1 nk w1
        have g2 := h.only _ (hits_attack (by rw [pc, hc]) g1) w2
        have e : ∀ s, qs p.1 p.2 = s → p = sfr s := fun s hs => by rw [← hs, sfr_qs hm.1 hm.2.1]
        apply hpm
        unfold mkS
        rcases g2 with g2 | g2
        · rw [e _ g2]; split <;> simp
        · split
          · rename_i hty
            -- a pawn is not an officer
            obtain ⟨kd, h6, h7⟩ := h.y
            have : kd = .pawn := by
              obtain ⟨ty, x, y⟩ := q; simp only at hty; subst hty; simpa [Pat.ky] using h6
            exfalso
            have hu := hm.2.2
            unfold ub at hu; rw [g2, h7, this] at hu; cases hu
          · rw [e _ g2]; simp
      · left; exact hc
    · rw [List.all_eq_true]; intro y hy
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hy
      simp [hits]
  · have e : ((((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dclV DK (ub b) df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) ++
        (mkS q).map fun s => ((⟨.n, .n, drk (sfr s)⟩ : Of), (⟨.white, (pcAt b (sfr s)).kind⟩ : Piece))).length = (ofl (ub b) F R df dr).length := by
      rw [List.length_append, List.length_map, List.length_map, hl2, hlen, length_opos]
    rw [e]; exact h5
end

/-- The number of boards of a pair of kings with a double check pattern, from any number of runs. -/
theorem countP8 {DK F R df dr D : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8) (rs : List Run2) (hD : 0 < D)
    (h1' : ∀ r ∈ rs, RunP DK F R df dr r.G (Hv r.h) r.X)
    (h2' : ∀ b q, PosP DK F R df dr b → Shw DK b (qs df dr) q →
      NN2 (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl8 DK (ub b) F R df dr ((mkS q).map sfr)) (mkL (qs df dr) q) * D ≤
      S rs fun r => r.a * (rT q.ty * (r.G q (ub b) * Hv r.h (pst (ub b) 8) (Bix (ub b) F R 8)))) :
    CardLE (PosP DK F R df dr) ((S rs fun r => r.a * r.X) / D) := by
  classical
  let K := qs df dr
  -- a pattern for every board
  let qb : Board → DC.Pat := fun b => if hb : PosP DK F R df dr b then (posP_shw hb).choose else ⟨.kO, 0, 0⟩
  have hqb : ∀ b, PosP DK F R df dr b → Shw DK b K (qb b) := by
    intro b hb; simp only [qb, hb, dite_true]; exact (posP_shw hb).choose_spec
  let valid : DC.Pat → List (List Sh) → Bool := fun q l => decide (∃ b, PosP DK F R df dr b ∧ Shw DK b K q ∧ cols (ub b) = l)
  let ol : DC.Pat → List (List Sh) → List Of := fun q l => ofl8 DK (ofCols l) F R df dr ((mkS q).map sfr)
  let ok : DC.Pat → List (List Sh) → List Piece → List Kind → Bool := fun q l τ κ =>
    okZ (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f
      ((ol q l).zip τ ++ ((mkL K q).zip κ).map fun y => (⟨.n, .n, y.1.2⟩, ⟨.white, y.2⟩))
  let L : List (DC.Pat × List (List Sh) × List Piece × List Kind) := (pats DK K).flatMap fun q => (pi (List.replicate 8 Cols)).flatMap fun l =>
    (pi ((ol q l).map fun _ => Lt)).flatMap fun τ => (pi ((mkL K q).map (·.1))).map fun κ => (q, l, τ, κ)
  have hcols : ∀ (b : Board) (q : DC.Pat), PosP DK F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ol q (cols (ub b)) = ofl8 DK (ub b) F R df dr ((mkS q).map sfr) := fun b q hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl8_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.2.1.hF hb.2.1.hR hdf hdr _⟩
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
          unfold tau2 ofl8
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
        rw [e1, e2]; exact okZ_board8 hDK hb.1 hb.2.1 hs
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


end Chess.R7.V
