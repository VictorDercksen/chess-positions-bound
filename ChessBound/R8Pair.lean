import ChessBound.R8Wt
import ChessBound.R8Prune
/-!
# One pair of kings, two checkers, lines on the file and the rank of `D`'s king to distance `DK`
-/

namespace Chess.R7.V
open Count R5 R6 DC

/-! ## One pair of kings -/

theorem pair8 {DK F R df dr p q z e K : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabN2 (ktyp F R) (ktyp df dr) Fa B c) {hx hy hu : Nat → Nat → Nat → Nat → Nat}
    (kx : ∀ n a b f, Fa n * c n a b f * 2 ^ K ≤ 8 ^ n * hx n a b f) (ky : ∀ n a b f, (B n - Fa n) * c n a b f * 2 ^ K ≤ 8 ^ n * hy n a b f)
    (ku : ∀ n a b f, B n * c n a b f * 2 ^ K ≤ 8 ^ n * hu n a b f) (hq : 0 < q) (hpq : q ≤ p) (hz : 2 ≤ z) (he : 0 < e) {J : List Nat} {au : Nat → Au} (hA : AuJ DK df dr J au) {D T : List (List Nat)} (hP : prA DK df dr J au D T = true) {X YT YF U ρ : Nat}
    (hX : S J (fun j => S (List.range 8) fun s => VF7 (Hv hx) (fun f => fileQP (cE DK df dr) (Vx DK df dr) DK F R df dr f (au f) (T.getD f [])) 8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ X)
    (hYT : S J (fun j => S (List.range 8) fun s => VF7 (Hv hy) (fun f => fileQP (fun _ _ => e) (Vc p q true e) DK F R df dr f (au f) (T.getD f [])) 8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ YT)
    (hYF : S J (fun j => S (List.range 8) fun s => VF7 (Hv hy) (fun f => fileQP (fun _ _ => e) (Vc p q false e) DK F R df dr f (au f) (T.getD f [])) 8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv hu) (fileL (fun _ _ => e) (Vb e z) DK F R df dr fun _ _ => 0) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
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
    [⟨16 * p * z * EwB F R df dr e, fun Q0 u => gAC (cE DK df dr) (Vx DK df dr) (codeQ (qs df dr) Q0) u DK F R df dr, hx, X⟩,
      ⟨16 * q * z * EwV DK F R df dr, fun Q0 u => gAC (fun _ _ => e) (Vc p q true e) (codeQ (qs df dr) Q0) u DK F R df dr, hy, YT⟩,
      ⟨16 * q * z * EwV DK F R df dr, fun Q0 u => gAC (fun _ _ => e) (Vc p q false e) (codeQ (qs df dr) Q0) u DK F R df dr, hy, YF⟩,
      ⟨6 * p * z ^ 2 * EwV DK F R df dr, fun _ u => gAC (fun _ _ => e) (Vb e z) (fun _ _ => 0) u DK F R df dr, hu, ρ * U⟩] hD ?_ ?_
  · simp only [S_cons, S_nil, Nat.add_zero, ← Nat.add_assoc] at key; exact key
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact RunP.ofQP (Vx_ok _ _ _) hdr hDK hA hP hX
    · exact RunP.ofQP (Vc_ok _ _ _ _) hdr hDK hA hP hYT
    · exact RunP.ofQP (Vc_ok _ _ _ _) hdr hDK hA hP hYF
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
    have b0 := gx8_ge (DK := DK) (K := qs df dr) hs hmk
    have cT := gc8_ge (DK := DK) (K := qs df dr) (e := e) (p := p) (q := q) true hs hmk hq hpq
    have cF := gc8_ge (DK := DK) (K := qs df dr) (e := e) (p := p) (q := q) false hs hmk hq hpq
    have cU := gb8_ge (DK := DK) (e := e) hs hmk (mkS_len qq) hz
    have hfb := facB_le2 (Fa (offs (ub b) 8)) (B (offs (ub b) 8)) (ofl8 DK (ub b) F R df dr ((mkS qq).map sfr))
    have h0 := kx (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
    have h1 := ky (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
    have h3 := ku (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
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
    generalize hx _ _ _ _ = v0 at h0 ⊢
    generalize hy _ _ _ _ = v1 at h1 ⊢
    generalize hu _ _ _ _ = v3 at h3 ⊢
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


/-- Another function at the end: larger constants, other factors. -/
theorem hF_le {φ φ' : Nat → Nat} {c c' : Nat → Nat → Nat → Nat → Nat} (K : Nat) (h : ∀ n a b f, φ n * c n a b f ≤ φ' n * c' n a b f) (n a b f : Nat) :
    φ n * c n a b f * 2 ^ K ≤ 8 ^ n * hF φ' c' K n a b f :=
  Nat.le_trans (Nat.mul_le_mul_right _ (h n a b f)) (hF_ok φ' c' K n a b f)

/-- Three factors: good shapes, surplus of the shapes bad in one color, bad shapes; the last two with the constants `c'` of another machine. -/
theorem V3_pair {DK F R df dr p q z e K v ρ : Nat} {Fa B φy φu : Nat → Nat} {c c' : Nat → Nat → Nat → Nat → Nat} {J : List Nat} {au : Nat → Au}
    {X YT YF U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) Fa B c)
    (hy : ∀ n a b f, (B n - Fa n) * c n a b f ≤ φy n * c' n a b f) (hu : ∀ n a b f, B n * c n a b f ≤ φu n * c' n a b f) (hA : AuJ DK df dr J au) {D T : List (List Nat)} (hP : prA DK df dr J au D T = true)
    (hX : S J (fun j => S (List.range 8) fun s => VF7 (Hv (hF Fa c K)) (fun f => fileQP (cE DK df dr) (Vx DK df dr) DK F R df dr f (au f) (T.getD f []))
      8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ X)
    (hYT : S J (fun j => S (List.range 8) fun s => VF7 (Hv (hF φy c' K)) (fun f => fileQP (fun _ _ => e) (Vc p q true e) DK F R df dr f (au f) (T.getD f []))
      8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ YT)
    (hYF : S J (fun j => S (List.range 8) fun s => VF7 (Hv (hF φy c' K)) (fun f => fileQP (fun _ _ => e) (Vc p q false e) DK F R df dr f (au f) (T.getD f []))
      8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF φu c' K)) (fileL (fun _ _ => e) (Vb e z) DK F R df dr fun _ _ => 0)
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * p * z * EwB F R df dr e * X + 16 * q * z * EwV DK F R df dr * YT + 16 * q * z * EwV DK F R df dr * YF +
      6 * p * z ^ 2 * EwV DK F R df dr * (ρ * U)) (v * (1600 * 2 ^ 20 * 2 ^ K * p * z * EwV DK F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  exact (pair8 (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (hF_ok Fa c K) (hF_le K hy) (hF_le K hu)
    (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hP hX hYT hYF hU hρ).mono (fun _ h => h) (div_ble hv)

/-- The larger factor for all shapes. -/
theorem V2_pair {DK F R df dr z e K v ρ : Nat} {Fa B φu : Nat → Nat} {c c' : Nat → Nat → Nat → Nat → Nat} {J : List Nat} {au : Nat → Au}
    {X U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) Fa B c) (hB : ∀ n, Fa n ≤ B n)
    (hu : ∀ n a b f, B n * c n a b f ≤ φu n * c' n a b f) (hA : AuJ DK df dr J au) {D T : List (List Nat)} (hP : prA DK df dr J au D T = true)
    (hX : S J (fun j => S (List.range 8) fun s => VF7 (Hv (hF B c K)) (fun f => fileQP (cE DK df dr) (Vx DK df dr) DK F R df dr f (au f) (T.getD f []))
      8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ X)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF φu c' K)) (fileL (fun _ _ => e) (Vb e z) DK F R df dr fun _ _ => 0)
      8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * z ^ 2 * EwV DK F R df dr * (ρ * U))
      (v * (1600 * 2 ^ 20 * 2 ^ K * z * EwV DK F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h7⟩ := hs
  have h0 : ∀ fl : Nat → Fr, S J (fun j => S (List.range 8) fun s => VF7 (Hv (hF (fun n => B n - B n) c K)) fl 8 ⟨0, 0, 0, 0⟩ (2 * j) s) ≤ 0 := by
    intro fl
    rw [Hv_zero]
    exact Nat.le_of_eq ((S_congr fun j _ => (S_congr fun s _ => VF7_zero fl 8 _ (2 * j) s).trans (S_zero _)).trans (S_zero _))
  exact (pair8 (p := 1) (q := 1) (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (hT.big hB)
    (hF_ok B c K) (hF_ok (fun n => B n - B n) c K) (hF_le K hu) (by decide) (by decide)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hP hX (h0 _) (h0 _) hU hρ).mono (fun _ h => h) (div_ble (by
      simpa only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] using hv))

end Chess.R7.V
