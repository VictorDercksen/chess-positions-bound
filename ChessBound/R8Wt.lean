import ChessBound.R8Count
import ChessBound.R8Auto
/-!
# Weights of the officers, two checkers, lines on the file and the rank of `D`'s king to distance `DK`
-/

namespace Chess.R7.V
open Count R5 R6 DC

/-! ## Weights -/

/-- Factor of a cell: 32 on a followed line and on the neighbouring squares, 8 on the knight squares. Then almost all weights are whole numbers. -/
def cE (DK df dr f r : Nat) : Nat := match kpV DK df dr f r with
  | .rt .. => 32 | .lt .. => 32 | _ => match clV df dr f r with | .n => 1 | .h => 8 | _ => 32

/-- Weight of an officer with the factor of its cell, times 8. -/
def Vx (DK df dr f r : Nat) (m d : Fl) : Nat := (cE DK df dr f r * (wM m * wD2 d) + (64 - 1)) / 64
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

theorem Vx_ge (f r : Nat) (m d : Fl) : cE DK df dr f r * (wM m * wD2 d) ≤ Vx DK df dr f r m d * 64 := ceil_ge _ (by decide)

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

theorem gx8_ge {K : Sq} {Q : DC.Pat} (h : Shp u F R df dr) (hm : Mks u ((mkS Q).map sfr)) :
    EwV DK F R df dr * (wt62 (ofl8 DK u F R df dr ((mkS Q).map sfr)) * 512 ^ ((mkS Q).map sfr).length) ≤
      gAC (cE DK df dr) (Vx DK df dr) (codeQ K Q) u DK F R df dr * 64 ^ offs u 8 :=
  gC_ge (w := fun x => wM x.m * wD2 x.d) (D := 64) h hm fun _ _ _ _ _ => Vx_ge _ _ _ _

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

/-- The run for the color `X` without the bit of the rank: on a followed line the larger weight of the two classes. -/
def Wc (p q : Nat) (X : Bool) (DK df dr e f r : Nat) (m : Fl) : Nat := match kpV DK df dr f r with
  | .rt .. => max (Vc p q X e f r m .o) (Vc p q X e f r m .n)
  | .lt .. => max (Vc p q X e f r m .o) (Vc p q X e f r m .n)
  | _ => Vc p q X e f r m (clV df dr f r)

omit u F R mks in
theorem Wc_g (p q : Nat) (X : Bool) (e f r : Nat) : Wc p q X DK df dr e f r .g = Wc p q X DK df dr e f r .o := by
  unfold Wc; simp only [Vc_ok p q X e f r]

omit F R mks in
theorem Wc_ge (p q : Nat) (X : Bool) (e : Nat) (hdr : dr < 8) (hDK : 1 ≤ DK) {f r : Nat} (hf : f < 8) (hr : r < 8) (hne : ¬(f = df ∧ r = dr)) (m : Fl) :
    Vc p q X e f r m (dclV DK u df dr f r) ≤ Wc p q X DK df dr e f r m := by
  have key := kd_stepV (u := u) (DK := DK) hdr hDK hf hr hne
  dsimp only at key
  unfold Wc
  cases hp : kpV DK df dr f r with
  | no => rw [hp] at key; rw [key.2]; exact Nat.le_refl _
  | kd => rw [hp] at key; exact key.elim
  | rt b nx =>
    rw [hp] at key; obtain ⟨o, _, h, _⟩ := key; rw [h]
    cases o
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _
  | lt b nx =>
    rw [hp] at key; obtain ⟨o, _, h, _⟩ := key; rw [h]
    cases o
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _

theorem gd8_ge {e p q : Nat} {K : Sq} {Q : DC.Pat} (X : Bool) (h : Shp u F R df dr) (hdr : dr < 8) (hDK : 1 ≤ DK) (hm : Mks u ((mkS Q).map sfr))
    (hq : 0 < q) (hpq : q ≤ p) :
    EwB F R df dr e * (wt62 (ofl8 DK u F R df dr ((mkS Q).map sfr)) * 512 ^ ((mkS Q).map sfr).length) * ind X (ofl8 DK u F R df dr ((mkS Q).map sfr)) * p ≤
      q * gA1 u F R (fun _ _ => e) (Wc p q X DK df dr e) (codeQ K Q) * 64 ^ offs u 8 := by
  refine Nat.le_trans (gc8_ge (DK := DK) (K := K) (e := e) X h hm hq hpq) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  refine PP_mono (g := gwC (fun _ _ => e) (Vc p q X e) (codeQ K Q) u DK F R df dr) (h := gw1 u F R (fun _ _ => e) (Wc p q X DK df dr e) (codeQ K Q)) fun f hf r hr => ?_
  unfold gwC gw1
  split
  · exact Nat.le_refl _
  · unfold gwt
    cases hu : u f r <;> dsimp only <;> try exact Nat.le_refl _
    exact Wc_ge p q X e hdr hDK hf hr (fun hd => by rw [(h.other f hf r hr).2 hd] at hu; cases hu) _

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

end Chess.R7.V
