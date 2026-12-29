import ChessBound.R8Count
import ChessBound.R8Auto
/-!
# One pair of kings, two checkers, lines on the file and the rank of `D`'s king to distance `DK`
-/

namespace Chess.R7.V
open Count R5 R6 DC

/-! ## Weights -/

/-- Factor of a cell: 64 on a followed line and on the neighbouring squares, 8 on the knight squares. -/
def cE (DK df dr f r : Nat) : Nat := match kpV DK df dr f r with
  | .rt .. => 64 | .lt .. => 64 | _ => match clV df dr f r with | .n => 1 | .h => 8 | _ => 64

/-- Weight of an officer with the factor of its cell, times 8. -/
def Vx (DK df dr f r : Nat) (m d : Fl) : Nat := cE DK df dr f r * (wM m * wD2 d) / 64
/-- The run for the color `X`. -/
def Vc (p q : Nat) (X : Bool) (e f r : Nat) (m d : Fl) : Nat :=
  (e * (wM m * wD2 d * betN p q X ⟨m, d, (f + r) % 2 == 0⟩) + (64 * (p * q) - 1)) / (64 * (p * q))
/-- The run for all bad shapes. -/
def Vb (e z _f _r : Nat) (m d : Fl) : Nat := (e * (wM m * wD2 d * bet7 z m d) + (64 * z - 1)) / (64 * z)

theorem Vx_ok (DK df dr : Nat) : WOK (Vx DK df dr) := fun _ _ _ => rfl
theorem Vc_ok (p q : Nat) (X : Bool) (e : Nat) : WOK (Vc p q X e) := fun _ _ d => by unfold Vc; cases d <;> rfl
theorem Vb_ok (e z : Nat) : WOK (Vb e z) := fun _ _ d => by unfold Vb; cases d <;> rfl

def EwV (DK F R df dr : Nat) : Nat := R5.PP (eK7 (cE DK df dr) F R df dr)

theorem cE_pos (DK df dr f r : Nat) : 0 < cE DK df dr f r := by
  unfold cE; split
  · decide
  · decide
  · split <;> decide

theorem EwV_pos (DK F R df dr : Nat) : 0 < EwV DK F R df dr := PP_pos fun f r => by
  unfold eK7; split
  · decide
  · exact cE_pos _ _ _ _ _

section
variable {u : Nat → Nat → Sh} {DK F R df dr : Nat} {mks : List (Nat × Nat)}

theorem len8 (hm : Mks u mks) : (ofl8 DK u F R df dr mks).length + mks.length = offs u 8 := by
  have := hm.perm.length_eq
  rw [List.length_append] at this
  unfold ofl8; rw [List.length_map, this, length_opos]

theorem Vx_ge (hdr : dr < 8) (hDK : 1 ≤ DK) {f r : Nat} (hf : f < 8) (hr : r < 8) (hne : ¬(f = df ∧ r = dr)) (m : Fl) :
    cE DK df dr f r * (wM m * wD2 (dclV DK u df dr f r)) ≤ Vx DK df dr f r m (dclV DK u df dr f r) * 64 := by
  have key := kd_stepV (u := u) (DK := DK) hdr hDK hf hr hne
  dsimp only at key
  have h64 : ∀ x, 64 * x ≤ 64 * x / 64 * 64 := fun x => by rw [Nat.mul_div_cancel_left _ (by decide)]; omega
  unfold Vx cE
  cases hp : kpV DK df dr f r with
  | rt b nx => exact h64 _
  | lt b nx => exact h64 _
  | kd => rw [hp] at key; exact key.elim
  | no =>
    rw [hp] at key
    rw [key.2]
    dsimp only
    cases clV df dr f r <;> cases m <;> decide

/-- From the weights `w` of the officers that are not marked to the weight of the shape. -/
theorem gC_ge {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {w : Of → Nat} {D : Nat} {K : Sq} {Q : DC.Pat} (h : Shp u F R df dr)
    (hm : Mks u ((mkS Q).map sfr))
    (hw : ∀ f < 8, ∀ r < 8, ¬(f = df ∧ r = dr) → E f r * w ⟨mcls u F R f r, dclV DK u df dr f r, (f + r) % 2 == 0⟩ ≤
      V f r (mcls u F R f r) (dclV DK u df dr f r) * D) :
    R5.PP (eK7 E F R df dr) * (((ofl8 DK u F R df dr ((mkS Q).map sfr)).map w).prod * (8 * D) ^ ((mkS Q).map sfr).length) ≤
      gAC E V (codeQ K Q) u DK F R df dr * D ^ offs u 8 := by
  let w' := fun x : Nat × Nat => if x ∈ (mkS Q).map sfr then 8 * D else w ⟨mcls u F R x.1 x.2, dclV DK u df dr x.1 x.2, (x.1 + x.2) % 2 == 0⟩
  have h1 : R5.PP (eK7 E F R df dr) * ((opos u).map w').prod ≤ gAC E V (codeQ K Q) u DK F R df dr * D ^ offs u 8 := by
    refine PP_ge (g := gwC E V (codeQ K Q) u DK F R df dr) fun f hf r hr => ?_
    by_cases hc : codeQ K Q f r = 1
    · have hmem := (code_one hf hr).1 hc
      have hu : u f r = .m := by
        have : (f, r) ∈ opos u := hm.perm.subset (List.mem_append_right _ hmem)
        exact (mem_opos this).2.2
      have e0 : gwC E V (codeQ K Q) u DK F R df dr f r = 8 * E f r := by unfold gwC; exact ite_eq_left hc
      have hk : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
        rintro (h1 | h1)
        · rw [(h.king f hf r hr).2 h1] at hu; cases hu
        · rw [(h.other f hf r hr).2 h1] at hu; cases hu
      rw [e0]
      unfold eK7
      simp only [w']
      rw [ite_eq_right hk, ite_eq_left hu, ite_eq_left hmem]
      simp only [R5.mm, hu, ite_true, Nat.pow_one]
      exact Nat.le_of_eq (by ac_rfl)
    · have e0 : gwC E V (codeQ K Q) u DK F R df dr f r = gwt u F R f r (E f r) fun m => V f r m (dclV DK u df dr f r) := by
        unfold gwC; exact ite_eq_right hc
      rw [e0]
      refine gwt_ge h hf hr fun hu => ?_
      simp only [w']
      rw [ite_eq_right fun h => hc ((code_one hf hr).2 h)]
      refine hw f hf r hr fun hd => ?_
      rw [(h.other f hf r hr).2 hd] at hu; cases hu
  have h2 : ((opos u).map w').prod = ((ofl8 DK u F R df dr ((mkS Q).map sfr)).map w).prod * (8 * D) ^ ((mkS Q).map sfr).length := by
    rw [← prod_perm (hm.perm.map w'), List.map_append, List.prod_append]
    congr 1
    · unfold ofl8
      rw [List.map_map]
      congr 1
      apply List.map_congr_left; intro x hx
      simp only [w']
      exact ite_eq_right (of_decide_eq_true (List.mem_filter.1 hx).2)
    · exact prod_const _ _ _ fun x hx => ite_eq_left hx
  rw [← h2]; exact h1

theorem gx8_ge {K : Sq} {Q : DC.Pat} (h : Shp u F R df dr) (hdr : dr < 8) (hDK : 1 ≤ DK) (hm : Mks u ((mkS Q).map sfr)) :
    EwV DK F R df dr * (wt62 (ofl8 DK u F R df dr ((mkS Q).map sfr)) * 512 ^ ((mkS Q).map sfr).length) ≤
      gAC (cE DK df dr) (Vx DK df dr) (codeQ K Q) u DK F R df dr * 64 ^ offs u 8 :=
  gC_ge (w := fun x => wM x.m * wD2 x.d) (D := 64) h hm fun _ hf _ hr hne => Vx_ge hdr hDK hf hr hne _

theorem prod_mul2 (l : List Of) (a b : Of → Nat) : (l.map fun x => a x * b x).prod = (l.map a).prod * (l.map b).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

theorem gc8_ge {e p q : Nat} {K : Sq} {Q : DC.Pat} (X : Bool) (h : Shp u F R df dr) (hm : Mks u ((mkS Q).map sfr)) (hq : 0 < q) (hpq : q ≤ p) :
    EwB F R df dr e * (wt62 (ofl8 DK u F R df dr ((mkS Q).map sfr)) * 512 ^ ((mkS Q).map sfr).length) * ind X (ofl8 DK u F R df dr ((mkS Q).map sfr)) * p ≤
      q * gAC (fun _ _ => e) (Vc p q X e) (codeQ K Q) u DK F R df dr * 64 ^ offs u 8 := by
  have hpq0 : 0 < p * q := Nat.mul_pos (by omega) hq
  have h1 := gC_ge (DK := DK) (E := fun _ _ => e) (V := Vc p q X e) (w := fun x => wM x.m * wD2 x.d * betN p q X x) (D := 64 * (p * q)) (K := K) h hm
    fun f _ r _ _ => ceil_ge _ (by omega : 0 < 64 * (p * q))
  rw [prod_mul2 _ (fun x => wM x.m * wD2 x.d) (betN p q X)] at h1
  have h3 := ind_le X hq hpq (ofl8 DK u F R df dr ((mkS Q).map sfr))
  have h4 := len8 (DK := DK) (F := F) (R := R) (df := df) (dr := dr) hm
  change EwB F R df dr e * (wt62 (ofl8 DK u F R df dr ((mkS Q).map sfr)) * _ * _) ≤ _ at h1
  generalize gAC (fun _ _ => e) (Vc p q X e) (codeQ K Q) u DK F R df dr = G at h1 ⊢
  generalize ((ofl8 DK u F R df dr ((mkS Q).map sfr)).map (betN p q X)).prod = A at h1 h3
  generalize ind X (ofl8 DK u F R df dr ((mkS Q).map sfr)) = j at h3 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  generalize wt62 (ofl8 DK u F R df dr ((mkS Q).map sfr)) = W at h1 ⊢
  generalize (ofl8 DK u F R df dr ((mkS Q).map sfr)).length = m at h3 h4
  generalize ((mkS Q).map sfr).length = k at h1 h4 ⊢
  rw [← h4] at h1 ⊢
  apply Nat.le_of_mul_le_mul_right (c := (p * q) ^ (m + k)) _ (Nat.pow_pos hpq0)
  have e8 : (8 * (64 * (p * q))) ^ k = 512 ^ k * (p * q) ^ k := by rw [← Nat.mul_pow, ← Nat.mul_assoc]
  calc E * (W * 512 ^ k) * j * p * (p * q) ^ (m + k) = E * W * (512 ^ k * (p * q) ^ k) * (j * p * (p * q) ^ m) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ E * W * (512 ^ k * (p * q) ^ k) * (q * A) := Nat.mul_le_mul_left _ h3
    _ = q * (E * (W * A * (8 * (64 * (p * q))) ^ k)) := by rw [e8]; ac_rfl
    _ ≤ q * (G * (64 * (p * q)) ^ (m + k)) := Nat.mul_le_mul_left _ h1
    _ = q * G * 64 ^ (m + k) * (p * q) ^ (m + k) := by rw [Nat.mul_pow 64]; ac_rfl

theorem gb8_ge {e z : Nat} (h : Shp u F R df dr) (hm : Mks u mks) (hl : mks.length ≤ 2) (hz : 2 ≤ z) :
    EwB F R df dr e * (wt62 (ofl8 DK u F R df dr mks) * 512 ^ mks.length) * bad6 (ofl8 DK u F R df dr mks) * z ≤
      2 * z ^ 2 * gAC (fun _ _ => e) (Vb e z) (fun _ _ => 0) u DK F R df dr * 64 ^ offs u 8 := by
  let w := fun p : Nat × Nat => wM (mcls u F R p.1 p.2) * wD2 (dclV DK u df dr p.1 p.2) * bet7 z (mcls u F R p.1 p.2) (dclV DK u df dr p.1 p.2)
  have h1 : EwB F R df dr e * ((opos u).map w).prod ≤ gAC (fun _ _ => e) (Vb e z) (fun _ _ => 0) u DK F R df dr * (64 * z) ^ offs u 8 := by
    refine PP_ge (g := gwC (fun _ _ => e) (Vb e z) (fun _ _ => 0) u DK F R df dr) fun f hf r hr => ?_
    have e0 : gwC (fun _ _ => e) (Vb e z) (fun _ _ => 0) u DK F R df dr f r = gwt u F R f r e fun m => Vb e z f r m (dclV DK u df dr f r) := by
      unfold gwC; exact ite_eq_right (fun h => by cases h)
    rw [e0]
    exact gwt_ge h (E := fun _ _ => e) hf hr fun _ => ceil_ge _ (by omega : 0 < 64 * z)
  have h2 : (wt62 (ofl8 DK u F R df dr mks) * 512 ^ mks.length) * ((ofl8 DK u F R df dr mks).map fun x => bet7 z x.m x.d).prod ≤ ((opos u).map w).prod := by
    rw [← prod_perm (hm.perm.map w), List.map_append, List.prod_append]
    have a : wt62 (ofl8 DK u F R df dr mks) * ((ofl8 DK u F R df dr mks).map fun x => bet7 z x.m x.d).prod =
        (((opos u).filter fun p => decide (p ∉ mks)).map w).prod := by
      unfold wt62
      rw [← prod_mul2]
      unfold ofl8
      rw [List.map_map]; rfl
    have b : 512 ^ mks.length ≤ (mks.map w).prod := by
      rw [← prod_const mks (fun _ => 512) 512 fun _ _ => rfl]
      refine prod_le _ _ _ fun p _ => ?_
      simp only [w]
      have hzz : 4 ≤ z * z := Nat.mul_le_mul hz hz
      generalize mcls u F R p.1 p.2 = m
      generalize dclV DK u df dr p.1 p.2 = d
      cases m <;> cases d <;> simp only [wM, wD2, bet7] <;> omega
    calc _ = wt62 (ofl8 DK u F R df dr mks) * ((ofl8 DK u F R df dr mks).map fun x => bet7 z x.m x.d).prod * 512 ^ mks.length := by ac_rfl
      _ ≤ _ := by rw [a]; exact Nat.mul_le_mul_left _ b
  have h3 := bad_le hz (ofl8 DK u F R df dr mks)
  have h4 := len8 (DK := DK) (F := F) (R := R) (df := df) (dr := dr) hm
  generalize gAC (fun _ _ => e) (Vb e z) (fun _ _ => 0) u DK F R df dr = G at h1 ⊢
  generalize ((ofl8 DK u F R df dr mks).map fun x => bet7 z x.m x.d).prod = A at h2 h3
  generalize bad6 (ofl8 DK u F R df dr mks) = B at h3 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  generalize wt62 (ofl8 DK u F R df dr mks) * 512 ^ mks.length = W at h2 ⊢
  generalize ((opos u).map w).prod = Z at h1 h2
  generalize (ofl8 DK u F R df dr mks).length = k at h3 h4
  have hz0 : 0 < z ^ k := Nat.pow_pos (by omega)
  have h5 : z ^ offs u 8 ≤ z ^ k * z ^ 2 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := z ^ k) _ hz0
  calc E * W * B * z * z ^ k = E * W * (B * z ^ (k + 1)) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ E * W * (2 * A) := Nat.mul_le_mul_left _ h3
    _ = 2 * (E * (W * A)) := by ac_rfl
    _ ≤ 2 * (E * Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ ≤ 2 * (G * (64 * z) ^ offs u 8) := Nat.mul_le_mul_left _ h1
    _ = 2 * G * 64 ^ offs u 8 * z ^ offs u 8 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 2 * G * 64 ^ offs u 8 * (z ^ k * z ^ 2) := Nat.mul_le_mul_left _ h5
    _ = 2 * z ^ 2 * G * 64 ^ offs u 8 * z ^ k := by ac_rfl
end

/-! ## One pair of kings -/

theorem pair8 {DK F R df dr p q z e K : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabN2 (ktyp F R) (ktyp df dr) Fa B c) (hq : 0 < q) (hpq : q ≤ p) (hz : 2 ≤ z) (he : 0 < e) {au : Nat → Au} (hA : AuOK DK df dr au) {X YT YF U ρ : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF Fa c K)) (fun f => fileQV (cE DK df dr) (Vx DK df dr) DK F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hYT : S (List.range 8) (fun s => VF7 (Hv (hF (fun n => B n - Fa n) c K)) (fun f => fileQV (fun _ _ => e) (Vc p q true e) DK F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YT)
    (hYF : S (List.range 8) (fun s => VF7 (Hv (hF (fun n => B n - Fa n) c K)) (fun f => fileQV (fun _ _ => e) (Vc p q false e) DK F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF B c K)) (fileL (fun _ _ => e) (Vb e z) DK F R df dr fun _ _ => 0) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun Q0 => rT Q0.ty) ≤ ρ) :
    CardLE (PosP DK F R df dr) ((16 * p * z * EwB F R df dr e * X + 16 * q * z * EwV DK F R df dr * YT + 16 * q * z * EwV DK F R df dr * YF +
      6 * p * z ^ 2 * EwV DK F R df dr * (ρ * U)) / (1600 * 2 ^ 20 * 2 ^ K * p * z * EwV DK F R df dr * EwB F R df dr e)) := by
  have hE : 0 < EwB F R df dr e := PP_pos fun f r => by
    unfold eK7; split
    · decide
    · exact he
  have hEP := EwV_pos DK F R df dr
  have hD : 0 < 1600 * 2 ^ 20 * 2 ^ K * p * z * EwV DK F R df dr * EwB F R df dr e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos K)) (by omega)) (by omega)) hEP) hE
  have key := countP8 (DK := DK) (F := F) (R := R) hDK hdf hdr
    [⟨16 * p * z * EwB F R df dr e, fun Q0 u => gAC (cE DK df dr) (Vx DK df dr) (codeQ (qs df dr) Q0) u DK F R df dr, hF Fa c K, X⟩,
      ⟨16 * q * z * EwV DK F R df dr, fun Q0 u => gAC (fun _ _ => e) (Vc p q true e) (codeQ (qs df dr) Q0) u DK F R df dr, hF (fun n => B n - Fa n) c K, YT⟩,
      ⟨16 * q * z * EwV DK F R df dr, fun Q0 u => gAC (fun _ _ => e) (Vc p q false e) (codeQ (qs df dr) Q0) u DK F R df dr, hF (fun n => B n - Fa n) c K, YF⟩,
      ⟨6 * p * z ^ 2 * EwV DK F R df dr, fun _ u => gAC (fun _ _ => e) (Vb e z) (fun _ _ => 0) u DK F R df dr, hF B c K, ρ * U⟩] hD ?_ ?_
  · simp only [S_cons, S_nil, Nat.add_zero, ← Nat.add_assoc] at key; exact key
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact RunP.ofQV (Vx_ok _ _ _) hdr hDK hA hX
    · exact RunP.ofQV (Vc_ok _ _ _ _) hdr hDK hA hYT
    · exact RunP.ofQV (Vc_ok _ _ _ _) hdr hDK hA hYF
    · exact RunP.ofL (Vb_ok _ _) hdr hDK hρ hU
  · intro b qq hb hqq
    obtain ⟨hn, hk, _⟩ := hb
    have hs := shp_board hn hk
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
    have hmk : Mks (ub b) ((mkS qq).map sfr) := ⟨hqq.perm⟩
    have hlen := len8 (DK := DK) (F := F) (R := R) (df := df) (dr := dr) hmk
    have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 ((opos (ub b)).filter fun q => decide (q ∉ (mkS qq).map sfr)) List.filter_sublist
      (fun q => dclV DK (ub b) df dr q.1 q.2) fun q _ c hc h => dclV_mcls hc h
    have hce : Col6E ((df + dr) % 2 == 0) (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)) := by
      refine ⟨⟨(F + R) % 2 == 0, fun x hx => ?_⟩, hfc.2.d⟩
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨fun h => col_g h, fun h => col_h (mcls_h h)⟩
    have hcol := mk_ok hqq.mem
    rw [sfr_qs hk.hdf hk.hdr] at hcol
    have hlen' : (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)).length + (mkL (qs df dr) qq).length = offs (ub b) 8 := by rw [mkL_len]; exact hlen
    have ht := hT qq.ty _ (mkL (qs df dr) qq) _ _ _ _ hfc.1 hce hcol
      (by show (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)).length + _ + _ + _ ≤ 30; rw [hlen']; exact d1) d2 d3 d4 d5
    change NN2 _ _ _ (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)) _ * 16 * 100 * 2 ^ 20 * 512 ^ (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)).length ≤
      (if badC (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)) = true then B ((ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)).length + _)
        else Fa ((ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)).length + _)) *
      c ((ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)).length + _) _ _ _ * rT qq.ty * wt62 (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr)) *
        (16 + 3 * bad6 (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr))) at ht
    rw [hlen'] at ht
    simp only [S_cons, S_nil, Nat.add_zero]
    rw [d8, d8, d8]
    have b0 := gx8_ge (K := qs df dr) hs hk.hdr hDK hmk
    have cT := gc8_ge (DK := DK) (K := qs df dr) (e := e) (p := p) (q := q) true hs hmk hq hpq
    have cF := gc8_ge (DK := DK) (K := qs df dr) (e := e) (p := p) (q := q) false hs hmk hq hpq
    have cU := gb8_ge (DK := DK) (e := e) hs hmk (mkS_len qq) hz
    have hfb := facB_le2 (Fa (offs (ub b) 8)) (B (offs (ub b) 8)) (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr))
    have e0 : ∀ φ : Nat → Nat, φ (offs (ub b) 8) * c (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f * 2 ^ K ≤
        8 ^ offs (ub b) 8 * hF φ c K (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := fun φ => hF_ok φ c K _ _ _ _
    have h0 := e0 Fa; have h1 := e0 fun n => B n - Fa n; have h3 := e0 B
    generalize ((mkS qq).map sfr).length = kk at b0 cT cF cU hlen
    generalize ofl8 DK (ub b) F R df dr ((mkS qq).map sfr) = l at ht b0 cT cF cU hfb hlen ⊢
    generalize hw : wt62 l = w at ht b0 cT cF cU
    generalize ind true l = jT at cT hfb
    generalize ind false l = jF at cF hfb
    generalize bad6 l = y at ht cU hfb
    generalize (if badC l = true then B (offs (ub b) 8) else Fa (offs (ub b) 8)) = φ at ht hfb
    generalize Fa (offs (ub b) 8) = f0 at h0 h1 hfb
    generalize B (offs (ub b) 8) = f3 at h1 h3 hfb
    generalize f3 - f0 = f1 at h1 hfb
    generalize NN2 _ _ _ _ _ = x at ht ⊢
    generalize hF Fa c K _ _ _ _ = v0 at h0 ⊢
    generalize hF (fun n => B n - Fa n) c K _ _ _ _ = v1 at h1 ⊢
    generalize hF B c K _ _ _ _ = v3 at h3 ⊢
    generalize c _ _ _ _ = k at ht h0 h1 h3
    generalize gAC (cE DK df dr) (Vx DK df dr) (codeQ (qs df dr) qq) (ub b) DK F R df dr = g0 at b0 ⊢
    generalize gAC (fun _ _ => e) (Vc p q true e) (codeQ (qs df dr) qq) (ub b) DK F R df dr = gT at cT ⊢
    generalize gAC (fun _ _ => e) (Vc p q false e) (codeQ (qs df dr) qq) (ub b) DK F R df dr = gF at cF ⊢
    generalize gAC (fun _ _ => e) (Vb e z) (fun _ _ => 0) (ub b) DK F R df dr = gU at cU ⊢
    generalize EwV DK F R df dr = E0 at b0 ⊢
    generalize EwB F R df dr e = EB at cT cF cU ⊢
    generalize rT qq.ty = ρ' at ht ⊢
    generalize offs (ub b) 8 = n at b0 cT cF cU h0 h1 h3 hlen
    generalize l.length = m at ht hlen
    have hW : 512 ^ m * 512 ^ kk = 512 ^ n := by rw [← Nat.pow_add, hlen]
    have e8 : (512 : Nat) ^ n = 8 ^ n * 64 ^ n := by rw [← Nat.mul_pow]
    apply Nat.le_of_mul_le_mul_right (c := 512 ^ n) _ (Nat.pow_pos (by decide))
    calc x * (1600 * 2 ^ 20 * 2 ^ K * p * z * E0 * EB) * 512 ^ n = (x * 16 * 100 * 2 ^ 20 * 512 ^ m) * (512 ^ kk * 2 ^ K * p * z * E0 * EB) := by
          rw [← hW, show (1600 : Nat) = 16 * 100 from rfl]; ac_rfl
      _ ≤ (φ * k * ρ' * w * (16 + 3 * y)) * (512 ^ kk * 2 ^ K * p * z * E0 * EB) := Nat.mul_le_mul_right _ ht
      _ = (φ * (16 + 3 * y)) * (k * ρ' * w * (512 ^ kk * 2 ^ K * p * z * E0 * EB)) := by ac_rfl
      _ ≤ (16 * f0 + 16 * (f1 * jT) + 16 * (f1 * jF) + 3 * (f3 * y)) * (k * ρ' * w * (512 ^ kk * 2 ^ K * p * z * E0 * EB)) := Nat.mul_le_mul_right _ hfb
      _ = (f0 * k * 2 ^ K) * (16 * p * z * EB * ρ' * (E0 * (w * 512 ^ kk))) + (f1 * k * 2 ^ K) * (16 * z * E0 * ρ' * (EB * (w * 512 ^ kk) * jT * p)) +
          (f1 * k * 2 ^ K) * (16 * z * E0 * ρ' * (EB * (w * 512 ^ kk) * jF * p)) + (f3 * k * 2 ^ K) * (3 * p * E0 * ρ' * (EB * (w * 512 ^ kk) * y * z)) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl
      _ ≤ (8 ^ n * v0) * (16 * p * z * EB * ρ' * (g0 * 64 ^ n)) + (8 ^ n * v1) * (16 * z * E0 * ρ' * (q * gT * 64 ^ n)) +
          (8 ^ n * v1) * (16 * z * E0 * ρ' * (q * gF * 64 ^ n)) + (8 ^ n * v3) * (3 * p * E0 * ρ' * (2 * z ^ 2 * gU * 64 ^ n)) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h0 (Nat.mul_le_mul_left _ b0)) (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cT)))
            (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cF))) (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ cU))
      _ = (16 * p * z * EB * (ρ' * (g0 * v0)) + (16 * q * z * E0 * (ρ' * (gT * v1)) + (16 * q * z * E0 * (ρ' * (gF * v1)) +
          6 * p * z ^ 2 * E0 * (ρ' * (gU * v3))))) * 512 ^ n := by
          rw [e8, show (6 : Nat) = 3 * 2 from rfl, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl


/-- Three factors: good shapes, surplus of the shapes bad in one color, bad shapes. -/
theorem V3_pair {DK F R df dr p q z e K v ρ : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat} {au : Nat → Au}
    {X YT YF U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c) (hA : AuOK DK df dr au)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF (facL L g (ktyp df dr)) c K)) (fun f => fileQV (cE DK df dr) (Vx DK df dr) DK F R df dr f (au f))
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hYT : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fun f => fileQV (fun _ _ => e) (Vc p q true e) DK F R df dr f (au f))
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YT)
    (hYF : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fun f => fileQV (fun _ _ => e) (Vc p q false e) DK F R df dr f (au f))
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fileL (fun _ _ => e) (Vb e z) DK F R df dr fun _ _ => 0)
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * p * z * EwB F R df dr e * X + 16 * q * z * EwV DK F R df dr * YT + 16 * q * z * EwV DK F R df dr * YF +
      6 * p * z ^ 2 * EwV DK F R df dr * (ρ * U)) (v * (1600 * 2 ^ 20 * 2 ^ K * p * z * EwV DK F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  exact (pair8 (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hX hYT hYF hU hρ).mono (fun _ h => h) (div_ble hv)

/-- The larger factor for all shapes. -/
theorem V2_pair {DK F R df dr z e K v ρ : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat} {au : Nat → Au}
    {X U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c) (hA : AuOK DK df dr au)
    (hL : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true)
    (hB : ((List.range 28).all fun n => Nat.ble (facL L g (ktyp df dr) n) (facL LB g (ktyp df dr) n)) = true)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fun f => fileQV (cE DK df dr) (Vx DK df dr) DK F R df dr f (au f))
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fileL (fun _ _ => e) (Vb e z) DK F R df dr fun _ _ => 0)
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * z ^ 2 * EwV DK F R df dr * (ρ * U))
      (v * (1600 * 2 ^ 20 * 2 ^ K * z * EwV DK F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h7⟩ := hs
  have h0 : ∀ fl : Nat → Fr, S (List.range 8) (fun s => VF7 (Hv (hF (fun n => facL LB g (ktyp df dr) n - facL LB g (ktyp df dr) n) c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ 0 := by
    intro fl
    rw [Hv_zero, S_congr (g := fun _ => 0) fun s _ => VF7_zero fl 8 _ 0 s, S_zero]; exact Nat.le_refl _
  exact (pair8 (p := 1) (q := 1) (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (hT.big (facL_le hL hB)) (by decide) (by decide)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hX (h0 _) (h0 _) hU hρ).mono (fun _ h => h) (div_ble (by
      simpa only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] using hv))

end Chess.R7.V
