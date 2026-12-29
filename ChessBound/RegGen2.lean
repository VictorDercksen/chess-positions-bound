import ChessBound.RegGen

/-!
# Bishops, colours and occupied squares
-/

namespace Chess.Reg
open Chess.Low

theorem Nc2 {c : Abs} {x1 x2 k k1 k2 : Nat} (hk : k < 12) {L1 L2 : List Sq} (hn : (L1 ++ L2).Nodup)
    (h : ∀ s, s ∈ L1 ++ L2 → cls (c s) (dk s) = 99) (h1 : ∀ s, s ∈ L1 → cls x1 (dk s) = k1)
    (h2 : ∀ s, s ∈ L2 → cls x2 (dk s) = k2) :
    Nc (pset (pset c L1 x1) L2 x2) k = Nc c k + (if k1 = k then L1.length else 0) +
      (if k2 = k then L2.length else 0) := by
  rw [List.nodup_append] at hn
  rw [Nc_pset hk hn.2.1 ?_ h2, Nc_pset hk hn.1 (fun s hs => h s (by simp [hs])) h1]
  intro s hs
  rw [pset_out fun h => hn.2.2 s h s hs rfl]; exact h s (by simp [hs])

theorem Nc_congr {c c' : Abs} (h : ∀ s, cls (c s) (dk s) = cls (c' s) (dk s)) (k : Nat) :
    Nc c k = Nc c' k := by
  apply List.countP_congr
  intro s _; rw [h s]

theorem ch_zero : ∀ {n k : Nat}, n < k → ch n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by rw [ch, ch_zero (by omega), ch_zero (by omega)]

/-- The result of the last stages. -/
def Rs (d : Nd) (c : Abs) (n4 n5 n10 n11 w bl : Nat) (b : Board) : Prop :=
  Mem c b ∧ cg b (fun j => j == 3) allSq = n4 ∧ cg b (fun j => j == 19) allSq = n5 ∧
  cg b (fun j => j == 9) allSq = n10 ∧ cg b (fun j => j == 25) allSq = n11 ∧
  cg b gWn allSq = w ∧ cg b gBn allSq = bl ∧ Kd d b

/-- The occupied squares `Od` (dark) and `Ol` (light) get bishops, white and black men. -/
theorem stage2 {c : Abs} {Od Ol : List Sq} (hn : (Od ++ Ol).Nodup) (hd : ∀ s, s ∈ Od → dk s = true)
    (hl : ∀ s, s ∈ Ol → dk s = false) (hO : ∀ s, s ∈ Od ++ Ol → c s = 3900)
    (hD : ∀ s, s ∉ Od ++ Ol → Dn (c s) (dk s)) (d : Nd) {dw db lw lb x y : Nat}
    (h1 : Od.length + Ol.length = dw + db + lw + lb + x + y) :
    Mny (Rs d c (Nc c 4 + dw) (Nc c 5 + lw) (Nc c 10 + db) (Nc c 11 + lb)
        (Nc c 0 + Nc c 1 + Nc c 2 + (Nc c 3 + x) + (Nc c 4 + dw) + (Nc c 5 + lw))
        (Nc c 6 + Nc c 7 + Nc c 8 + (Nc c 9 + y) + (Nc c 10 + db) + (Nc c 11 + lb)))
      (ch Od.length dw * (ch (Od.length - dw) db * (ch Ol.length lw * (ch (Ol.length - lw) lb *
        (ch (x + y) x * (fk (Nc c 0) (Nc c 3 + x) d.qw (d.rw - Nc c 2) (d.nw - Nc c 1) (d.tw - Nc c 2) *
          fk (Nc c 6) (Nc c 9 + y) d.qb (d.rb - Nc c 8) (d.nb - Nc c 7) (d.tb - Nc c 8))))))) := by
  -- impossible numbers give nothing
  by_cases hdw : dw ≤ Od.length
  case neg =>
    simp only [ch_zero (show Od.length < dw by omega), Nat.zero_mul, Nat.mul_zero]
    exact Mny.zero _
  by_cases hdb : db ≤ Od.length - dw
  case neg =>
    simp only [ch_zero (show Od.length - dw < db by omega), Nat.zero_mul, Nat.mul_zero]
    exact Mny.zero _
  by_cases hlw : lw ≤ Ol.length
  case neg =>
    simp only [ch_zero (show Ol.length < lw by omega), Nat.zero_mul, Nat.mul_zero]
    exact Mny.zero _
  by_cases hlb : lb ≤ Ol.length - lw
  case neg =>
    simp only [ch_zero (show Ol.length - lw < lb by omega), Nat.zero_mul, Nat.mul_zero]
    exact Mny.zero _
  have hnd := (List.nodup_append.mp hn).1
  have hnl := (List.nodup_append.mp hn).2.1
  have hdl := (List.nodup_append.mp hn).2.2
  let Qf : Board → Prop := fun b => cg b (fun j => j == 3) allSq = Nc c 4 + dw ∧
    cg b (fun j => j == 19) allSq = Nc c 5 + lw ∧ cg b (fun j => j == 9) allSq = Nc c 10 + db ∧
    cg b (fun j => j == 25) allSq = Nc c 11 + lb ∧
    cg b gWn allSq = Nc c 0 + Nc c 1 + Nc c 2 + (Nc c 3 + x) + (Nc c 4 + dw) + (Nc c 5 + lw) ∧
    cg b gBn allSq = Nc c 6 + Nc c 7 + Nc c 8 + (Nc c 9 + y) + (Nc c 10 + db) + (Nc c 11 + lb) ∧ Kd d b
  -- white bishops on dark squares
  refine (choose (m1 := 8) (m2 := 3892) (by decide) _ Qf Od dw c hnd
    (fun s hs => by rw [hO s (by simp [hs])]; exact ⟨SubM.of (by decide), SubM.of (by decide)⟩)
    fun A1 A2 hA hAl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2⟩)
  have lA : A1.length + A2.length = Od.length := by have := hA.length_eq; simpa using this
  have nA : (A1 ++ A2).Nodup := hA.nodup_iff.mpr hnd
  have mA : ∀ s, s ∈ A1 ++ A2 ↔ s ∈ Od := fun s => hA.mem_iff
  generalize hc1 : pset (pset c A1 8) A2 3892 = c1
  have c1A1 : ∀ s, s ∈ A1 → c1 s = 8 := fun s hs => by
    rw [← hc1, pset_out fun h => (List.nodup_append.mp nA).2.2 s hs s h rfl, pset_in hs]
  have c1A2 : ∀ s, s ∈ A2 → c1 s = 3892 := fun s hs => by rw [← hc1, pset_in hs]
  have c1o : ∀ s, s ∉ Od → c1 s = c s := fun s hs => by
    rw [← mA, List.mem_append, not_or] at hs
    rw [← hc1, pset_out hs.2, pset_out hs.1]
  have N1 : ∀ k, k < 12 → Nc c1 k = Nc c k + if 4 = k then dw else 0 := by
    intro k hk
    have := Nc2 (c := c) (x1 := 8) (x2 := 3892) (k1 := 4) (k2 := 99) hk nA
      (fun s hs => by rw [hO s (by rw [mA] at hs; simp [hs])]; cases dk s <;> rfl)
      (fun s hs => by rw [hd s ((mA s).mp (by simp [hs]))]; rfl) (fun s _ => by cases dk s <;> rfl)
    rw [hc1, hAl] at this
    rw [this]; have : ¬ 99 = k := by omega
    simp [this]
  -- black bishops on dark squares
  have e2 : Od.length - dw = A2.length := by omega
  rw [e2]
  refine (choose (m1 := 512) (m2 := 3380) (by decide) _ Qf A2 db c1 (List.nodup_append.mp nA).2.1
    (fun s hs => by rw [c1A2 s hs]; exact ⟨SubM.of (by decide), SubM.of (by decide)⟩)
    fun B1 B2 hB hBl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2⟩)
  have lB : B1.length + B2.length = A2.length := by have := hB.length_eq; simpa using this
  have nB : (B1 ++ B2).Nodup := hB.nodup_iff.mpr (List.nodup_append.mp nA).2.1
  have mB : ∀ s, s ∈ B1 ++ B2 ↔ s ∈ A2 := fun s => hB.mem_iff
  generalize hc2 : pset (pset c1 B1 512) B2 3380 = c2
  have c2B1 : ∀ s, s ∈ B1 → c2 s = 512 := fun s hs => by
    rw [← hc2, pset_out fun h => (List.nodup_append.mp nB).2.2 s hs s h rfl, pset_in hs]
  have c2B2 : ∀ s, s ∈ B2 → c2 s = 3380 := fun s hs => by rw [← hc2, pset_in hs]
  have c2o : ∀ s, s ∉ A2 → c2 s = c1 s := fun s hs => by
    rw [← mB, List.mem_append, not_or] at hs
    rw [← hc2, pset_out hs.2, pset_out hs.1]
  have hA2d : ∀ s, s ∈ A2 → s ∈ Od := fun s hs => (mA s).mp (by simp [hs])
  have N2 : ∀ k, k < 12 → Nc c2 k = Nc c1 k + if 10 = k then db else 0 := by
    intro k hk
    have := Nc2 (c := c1) (x1 := 512) (x2 := 3380) (k1 := 10) (k2 := 99) hk nB
      (fun s hs => by rw [c1A2 s ((mB s).mp hs)]; cases dk s <;> rfl)
      (fun s hs => by rw [hd s (hA2d s ((mB s).mp (by simp [hs])))]; rfl) (fun s _ => by cases dk s <;> rfl)
    rw [hc2, hBl] at this
    rw [this]; have : ¬ 99 = k := by omega
    simp [this]
  -- white bishops on light squares
  have hOlO : ∀ s, s ∈ Ol → s ∉ Od := fun s hs h => hdl s h s hs rfl
  have hOlc : ∀ s, s ∈ Ol → c2 s = 3900 := fun s hs => by
    rw [c2o s fun h => hOlO s hs (hA2d s h), c1o s (hOlO s hs)]; exact hO s (by simp [hs])
  refine (choose (m1 := 8) (m2 := 3892) (by decide) _ Qf Ol lw c2 hnl
    (fun s hs => by rw [hOlc s hs]; exact ⟨SubM.of (by decide), SubM.of (by decide)⟩)
    fun C1 C2 hC hCl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2⟩)
  have lC : C1.length + C2.length = Ol.length := by have := hC.length_eq; simpa using this
  have nC : (C1 ++ C2).Nodup := hC.nodup_iff.mpr hnl
  have mC : ∀ s, s ∈ C1 ++ C2 ↔ s ∈ Ol := fun s => hC.mem_iff
  generalize hc3 : pset (pset c2 C1 8) C2 3892 = c3
  have c3C1 : ∀ s, s ∈ C1 → c3 s = 8 := fun s hs => by
    rw [← hc3, pset_out fun h => (List.nodup_append.mp nC).2.2 s hs s h rfl, pset_in hs]
  have c3C2 : ∀ s, s ∈ C2 → c3 s = 3892 := fun s hs => by rw [← hc3, pset_in hs]
  have c3o : ∀ s, s ∉ Ol → c3 s = c2 s := fun s hs => by
    rw [← mC, List.mem_append, not_or] at hs
    rw [← hc3, pset_out hs.2, pset_out hs.1]
  have N3 : ∀ k, k < 12 → Nc c3 k = Nc c2 k + if 5 = k then lw else 0 := by
    intro k hk
    have := Nc2 (c := c2) (x1 := 8) (x2 := 3892) (k1 := 5) (k2 := 99) hk nC
      (fun s hs => by rw [hOlc s ((mC s).mp hs)]; cases dk s <;> rfl)
      (fun s hs => by rw [hl s ((mC s).mp (by simp [hs]))]; rfl) (fun s _ => by cases dk s <;> rfl)
    rw [hc3, hCl] at this
    rw [this]; have : ¬ 99 = k := by omega
    simp [this]
  -- black bishops on light squares
  have e3 : Ol.length - lw = C2.length := by omega
  rw [e3]
  refine (choose (m1 := 512) (m2 := 3380) (by decide) _ Qf C2 lb c3 (List.nodup_append.mp nC).2.1
    (fun s hs => by rw [c3C2 s hs]; exact ⟨SubM.of (by decide), SubM.of (by decide)⟩)
    fun D1 D2 hE hDl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2⟩)
  have lD : D1.length + D2.length = C2.length := by have := hE.length_eq; simpa using this
  have nD : (D1 ++ D2).Nodup := hE.nodup_iff.mpr (List.nodup_append.mp nC).2.1
  have mD : ∀ s, s ∈ D1 ++ D2 ↔ s ∈ C2 := fun s => hE.mem_iff
  generalize hc4 : pset (pset c3 D1 512) D2 3380 = c4
  have c4D1 : ∀ s, s ∈ D1 → c4 s = 512 := fun s hs => by
    rw [← hc4, pset_out fun h => (List.nodup_append.mp nD).2.2 s hs s h rfl, pset_in hs]
  have c4D2 : ∀ s, s ∈ D2 → c4 s = 3380 := fun s hs => by rw [← hc4, pset_in hs]
  have c4o : ∀ s, s ∉ C2 → c4 s = c3 s := fun s hs => by
    rw [← mD, List.mem_append, not_or] at hs
    rw [← hc4, pset_out hs.2, pset_out hs.1]
  have hC2l : ∀ s, s ∈ C2 → s ∈ Ol := fun s hs => (mC s).mp (by simp [hs])
  have N4 : ∀ k, k < 12 → Nc c4 k = Nc c3 k + if 11 = k then lb else 0 := by
    intro k hk
    have := Nc2 (c := c3) (x1 := 512) (x2 := 3380) (k1 := 11) (k2 := 99) hk nD
      (fun s hs => by rw [c3C2 s ((mD s).mp hs)]; cases dk s <;> rfl)
      (fun s hs => by rw [hl s (hC2l s ((mD s).mp (by simp [hs])))]; rfl) (fun s _ => by cases dk s <;> rfl)
    rw [hc4, hDl] at this
    rw [this]; have : ¬ 99 = k := by omega
    simp [this]
  -- the colours of the other men
  have hB2 : ∀ s, s ∈ B2 → s ∈ Od := fun s hs => hA2d s ((mB s).mp (by simp [hs]))
  have hD2 : ∀ s, s ∈ D2 → s ∈ Ol := fun s hs => hC2l s ((mD s).mp (by simp [hs]))
  have nX : (B2 ++ D2).Nodup := by
    rw [List.nodup_append]
    exact ⟨(List.nodup_append.mp nB).2.1, (List.nodup_append.mp nD).2.1,
      fun a ha b hb => hdl a (hB2 a ha) b (hD2 b hb)⟩
  have c4X : ∀ s, s ∈ B2 ++ D2 → c4 s = 3380 := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · have h5 : s ∉ Ol := fun h => hOlO s h (hB2 s hs)
      rw [c4o s fun h => h5 (hC2l s h), c3o s h5]; exact c2B2 s hs
    · exact c4D2 s hs
  have e4 : x + y = (B2 ++ D2).length := by rw [List.length_append]; omega
  rw [e4]
  refine (choose (m1 := 52) (m2 := 3328) (by decide) _ Qf (B2 ++ D2) x c4 nX
    (fun s hs => by rw [c4X s hs]; exact ⟨SubM.of (by decide), SubM.of (by decide)⟩)
    fun E1 E2 hF hEl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2⟩)
  have lE : E1.length + E2.length = (B2 ++ D2).length := by have := hF.length_eq; simpa using this
  have nE : (E1 ++ E2).Nodup := hF.nodup_iff.mpr nX
  have mE : ∀ s, s ∈ E1 ++ E2 ↔ s ∈ B2 ++ D2 := fun s => hF.mem_iff
  generalize hc5 : pset (pset c4 E1 52) E2 3328 = c5
  have c5E1 : ∀ s, s ∈ E1 → c5 s = 52 := fun s hs => by
    rw [← hc5, pset_out fun h => (List.nodup_append.mp nE).2.2 s hs s h rfl, pset_in hs]
  have c5E2 : ∀ s, s ∈ E2 → c5 s = 3328 := fun s hs => by rw [← hc5, pset_in hs]
  have c5o : ∀ s, s ∉ B2 ++ D2 → c5 s = c4 s := fun s hs => by
    rw [← mE, List.mem_append, not_or] at hs
    rw [← hc5, pset_out hs.2, pset_out hs.1]
  have N5 : ∀ k, k < 12 → Nc c5 k = Nc c4 k + (if 3 = k then x else 0) + if 9 = k then y else 0 := by
    intro k hk
    have := Nc2 (c := c4) (x1 := 52) (x2 := 3328) (k1 := 3) (k2 := 9) hk nE
      (fun s hs => by rw [c4X s ((mE s).mp hs)]; cases dk s <;> rfl)
      (fun s _ => by cases dk s <;> rfl) (fun s _ => by cases dk s <;> rfl)
    rw [hc5, hEl, show E2.length = y by omega] at this
    exact this
  -- nothing but the kinds is open
  have hdone : ∀ s, Dn (c5 s) (dk s) := by
    intro s
    by_cases h5 : s ∈ B2 ++ D2
    · rcases List.mem_append.mp ((mE s).mpr h5) with h6 | h6
      · rw [c5E1 s h6]; exact .inr (.inl (by cases dk s <;> decide))
      · rw [c5E2 s h6]; exact .inr (.inl (by cases dk s <;> decide))
    · rw [c5o s h5]
      rw [List.mem_append, not_or] at h5
      by_cases h6 : s ∈ Ol
      · rcases List.mem_append.mp ((mC s).mpr h6) with h7 | h7
        · have : s ∉ C2 := fun h => (List.nodup_append.mp nC).2.2 s h7 s h rfl
          rw [c4o s this, c3C1 s h7]; exact .inr (.inl (by cases dk s <;> decide))
        · rcases List.mem_append.mp ((mD s).mpr h7) with h8 | h8
          · rw [c4D1 s h8]; exact .inr (.inl (by cases dk s <;> decide))
          · exact absurd h8 h5.2
      · rw [c4o s fun h => h6 (hC2l s h), c3o s h6]
        by_cases h7 : s ∈ Od
        · rcases List.mem_append.mp ((mA s).mpr h7) with h8 | h8
          · have : s ∉ A2 := fun h => (List.nodup_append.mp nA).2.2 s h8 s h rfl
            rw [c2o s this, c1A1 s h8]; exact .inr (.inl (by cases dk s <;> decide))
          · rcases List.mem_append.mp ((mB s).mpr h8) with h9 | h9
            · rw [c2B1 s h9]; exact .inr (.inl (by cases dk s <;> decide))
            · exact absurd h9 h5.1
        · rw [c2o s fun h => h7 (hA2d s h), c1o s h7]
          exact hD s (by simp [h6, h7])
  have M : ∀ k, k < 12 → Nc c5 k = Nc c k + (if 4 = k then dw else 0) + (if 10 = k then db else 0) +
      (if 5 = k then lw else 0) + (if 11 = k then lb else 0) + (if 3 = k then x else 0) +
      if 9 = k then y else 0 := by
    intro k hk; rw [N5 k hk, N4 k hk, N3 k hk, N2 k hk, N1 k hk]
  have q0 := M 0 (by decide); have q1 := M 1 (by decide); have q2 := M 2 (by decide)
  have q3 := M 3 (by decide); have q4 := M 4 (by decide); have q5 := M 5 (by decide)
  have q6 := M 6 (by decide); have q7 := M 7 (by decide); have q8 := M 8 (by decide)
  have q9 := M 9 (by decide); have q10 := M 10 (by decide); have q11 := M 11 (by decide)
  simp only [Nat.reduceEqDiff, ite_true, ite_false, Nat.add_zero] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
  have fin := stage3 hdone d
  rw [q0, q1, q2, q3, q6, q7, q8, q9] at fin
  refine fin.mono (Nat.le_refl _) ?_
  rintro b ⟨h5, h6, h7⟩
  refine ⟨h5, h6.wd.trans q4, h6.wl.trans q5, h6.bd.trans q10, h6.bl.trans q11, ?_, ?_, h7⟩
  · rw [h6.w, q0, q1, q2, q3, q4, q5]
  · rw [h6.b, q6, q7, q8, q9, q10, q11]

end Chess.Reg
