import ChessBound.RegGen2

/-!
# The value of a state

The squares away from the kings are two lists of 16 squares (dark and light) in two windows and
two lists of 8 other squares. In the two windows together stand at most `U` men.
-/

namespace Chess.Reg
open Chess.Low

structure Pm where
  U : Nat
  /-- The possible numbers of white and black bishops on the squares of one colour. -/
  prs : List (Nat × Nat)
  NW : Nat
  NB : Nat
  d : Nd

/-- Places for `i` men on dark and `j` men on light squares. -/
noncomputable def Occ (U i j : Nat) : Nat := sumR 17 fun ud => sumR 17 fun ul =>
  bif Nat.ble (Nat.add ud ul) U && Nat.ble ud i && Nat.ble ul j then
    Nat.mul (ch 16 ud) (Nat.mul (ch 16 ul) (Nat.mul (ch 8 (Nat.sub i ud)) (ch 8 (Nat.sub j ul)))) else 0

noncomputable def Zz (U dw db lw lb n : Nat) : Nat := sumR 25 fun i =>
  bif Nat.ble i n then Nat.mul (Occ U i (Nat.sub n i))
    (Nat.mul (ch i dw) (Nat.mul (ch (Nat.sub i dw) db) (Nat.mul (ch (Nat.sub n i) lw)
      (ch (Nat.sub (Nat.sub n i) lw) lb)))) else 0

/-- The boards with given numbers of bishops. -/
noncomputable def tmH (p : Pm) (st : Nat) (D L : Nat × Nat) : Nat :=
  force (Nat.add (Nat.add (Nat.add (dgS st 0) (dgS st 1)) (Nat.add (dgS st 2) (dgS st 3))) (Nat.add D.1 L.1)) fun sw =>
  force (Nat.add (Nat.add (Nat.add (dgS st 6) (dgS st 7)) (Nat.add (dgS st 8) (dgS st 9))) (Nat.add D.2 L.2)) fun sb =>
  bif Nat.ble (dgS st 4) D.1 && Nat.ble (dgS st 10) D.2 && Nat.ble (dgS st 5) L.1 && Nat.ble (dgS st 11) L.2 &&
      Nat.ble sw p.NW && Nat.ble sb p.NB then
    force (Nat.sub p.NW sw) fun x => force (Nat.sub p.NB sb) fun y =>
    force (Nat.sub D.1 (dgS st 4)) fun dw => force (Nat.sub D.2 (dgS st 10)) fun db =>
    force (Nat.sub L.1 (dgS st 5)) fun lw => force (Nat.sub L.2 (dgS st 11)) fun lb =>
    Nat.mul (Zz p.U dw db lw lb (Nat.add (Nat.add (Nat.add dw db) (Nat.add lw lb)) (Nat.add x y)))
      (Nat.mul (ch (Nat.add x y) x)
        (Nat.mul (fk (dgS st 0) (Nat.add (dgS st 3) x) p.d.qw (Nat.sub p.d.rw (dgS st 2)) (Nat.sub p.d.nw (dgS st 1)) (Nat.sub p.d.tw (dgS st 2)))
          (fk (dgS st 6) (Nat.add (dgS st 9) y) p.d.qb (Nat.sub p.d.rb (dgS st 8)) (Nat.sub p.d.nb (dgS st 7)) (Nat.sub p.d.tb (dgS st 8)))))
  else 0

noncomputable def Hh (p : Pm) (st : Nat) : Nat :=
  (p.prs.map fun D => (p.prs.map fun L => tmH p st D L).sum).sum

theorem sumR_mul (f : Nat → Nat) (r : Nat) : ∀ n, sumR n f * r = sumR n fun k => f k * r
  | 0 => Nat.zero_mul _
  | n + 1 => by rw [sumR_succ, sumR_succ, Nat.add_mul, sumR_mul f r n]

/-- The lists of the squares away from the kings. -/
structure Gs where
  a : List Sq
  b : List Sq
  a' : List Sq
  b' : List Sq

structure Gs.Ok (g : Gs) (A0 : Abs) (D : List Sq) : Prop where
  nd : ((g.a ++ g.a') ++ (g.b ++ g.b')).Nodup
  la : g.a.length = 16
  lb : g.b.length = 16
  la' : g.a'.length = 8
  lb' : g.b'.length = 8
  dkA : ∀ s, s ∈ g.a ++ g.a' → dk s = true
  dkB : ∀ s, s ∈ g.b ++ g.b' → dk s = false
  ful : ∀ s, s ∈ (g.a ++ g.a') ++ (g.b ++ g.b') → A0 s = 3901 ∧ s ∉ D
  oth : ∀ s, s ∉ (g.a ++ g.a') ++ (g.b ++ g.b') → s ∈ D ∨ A0 s = 64 ∨ A0 s = 4096

theorem occ_bit {p : Option Piece} (h : (Nat.testBit 3900 (cod p) || Nat.testBit 1 (cod p)) = true) :
    Nat.testBit 3900 (cod p) = p.isSome := by
  have key : ∀ j, j < 13 → (Nat.testBit 3900 j || Nat.testBit 1 j) = true →
      Nat.testBit 3900 j = decide (j ≠ 0) := by decide
  rw [key _ (cod_lt p) h]
  rcases p with _ | ⟨c, k⟩
  · rfl
  · cases c <;> cases k <;> rfl

theorem men_occ {b : Board} {L : List Sq}
    (h : ∀ s, s ∈ L → (Nat.testBit 3900 (cod (b s)) || Nat.testBit 1 (cod (b s))) = true) :
    men b L = L.countP fun s => Nat.testBit 3900 (cod (b s)) := by
  apply List.countP_congr
  intro s hs; rw [occ_bit (h s hs)]

/-- The numbers of men, bishops and kinds. -/
def FinH (p : Pm) (g : Gs) (b : Board) : Prop :=
  (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq) ∈ p.prs ∧
  (cg b (fun j => j == 19) allSq, cg b (fun j => j == 25) allSq) ∈ p.prs ∧
  cg b gWn allSq = p.NW ∧ cg b gBn allSq = p.NB ∧ Kd p.d b ∧ men b g.a + men b g.b ≤ p.U

theorem stage1 {A0 : Abs} {D : List Sq} {c : Abs} {st : Nat} (hI : InvS A0 D c st) {g : Gs}
    (hg : g.Ok A0 D) (p : Pm) (hp : p.prs.Nodup) : Mny (fun b => Mem c b ∧ FinH p g b) (Hh p st) := by
  have hdg : ∀ k, k < 12 → dgS st k = Nc c k := fun k hk => by rw [hI.st]; exact dgS_Sn c k hk
  have hcG : ∀ s, s ∈ (g.a ++ g.a') ++ (g.b ++ g.b') → c s = 3901 := fun s hs => by
    rw [hI.out s (hg.ful s hs).2]; exact (hg.ful s hs).1
  have hcO : ∀ s, s ∉ (g.a ++ g.a') ++ (g.b ++ g.b') → Dn (c s) (dk s) := by
    intro s hs
    rcases hg.oth s hs with h | h
    · rcases hI.inn s h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · by_cases hD : s ∈ D
      · rcases hI.inn s hD with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · rw [hI.out s hD]; exact .inr (.inr h)
  have nab := List.nodup_append.mp hg.nd
  have na := List.nodup_append.mp nab.1
  have nb := List.nodup_append.mp nab.2.1
  -- fixed numbers of bishops and of occupied squares
  have main : ∀ (dw db lw lb x y ud rd ul rl : Nat), ud + rd + (ul + rl) = dw + db + lw + lb + x + y →
      Mny (fun b => (Mem c b ∧ (cg b (fun j => j == 3) allSq = Nc c 4 + dw ∧
        cg b (fun j => j == 19) allSq = Nc c 5 + lw ∧ cg b (fun j => j == 9) allSq = Nc c 10 + db ∧
        cg b (fun j => j == 25) allSq = Nc c 11 + lb ∧
        cg b gWn allSq = Nc c 0 + Nc c 1 + Nc c 2 + (Nc c 3 + x) + (Nc c 4 + dw) + (Nc c 5 + lw) ∧
        cg b gBn allSq = Nc c 6 + Nc c 7 + Nc c 8 + (Nc c 9 + y) + (Nc c 10 + db) + (Nc c 11 + lb) ∧
        Kd p.d b)) ∧ men b g.a = ud ∧ men b g.a' = rd ∧ men b g.b = ul ∧ men b g.b' = rl)
      (ch 16 ud * (ch 8 rd * (ch 16 ul * (ch 8 rl *
        (ch (ud + rd) dw * (ch (ud + rd - dw) db * (ch (ul + rl) lw * (ch (ul + rl - lw) lb *
        (ch (x + y) x * (fk (Nc c 0) (Nc c 3 + x) p.d.qw (p.d.rw - Nc c 2) (p.d.nw - Nc c 1) (p.d.tw - Nc c 2) *
          fk (Nc c 6) (Nc c 9 + y) p.d.qb (p.d.rb - Nc c 8) (p.d.nb - Nc c 7) (p.d.tb - Nc c 8))))))))))) := by
    intro dw db lw lb x y ud rd ul rl hsum
    let Qf : Board → Prop := fun b => cg b (fun j => j == 3) allSq = Nc c 4 + dw ∧
        cg b (fun j => j == 19) allSq = Nc c 5 + lw ∧ cg b (fun j => j == 9) allSq = Nc c 10 + db ∧
        cg b (fun j => j == 25) allSq = Nc c 11 + lb ∧
        cg b gWn allSq = Nc c 0 + Nc c 1 + Nc c 2 + (Nc c 3 + x) + (Nc c 4 + dw) + (Nc c 5 + lw) ∧
        cg b gBn allSq = Nc c 6 + Nc c 7 + Nc c 8 + (Nc c 9 + y) + (Nc c 10 + db) + (Nc c 11 + lb) ∧
        Kd p.d b
    have S1 : SubM 3900 3901 := SubM.of (by decide)
    have S2 : SubM 1 3901 := SubM.of (by decide)
    rw [show ch 16 ud = ch g.a.length ud by rw [hg.la], show ch 8 rd = ch g.a'.length rd by rw [hg.la'],
      show ch 16 ul = ch g.b.length ul by rw [hg.lb], show ch 8 rl = ch g.b'.length rl by rw [hg.lb']]
    -- first list
    refine (choose (m1 := 3900) (m2 := 1) (by decide) _ (fun b => Qf b ∧ men b g.a' = rd ∧ men b g.b = ul ∧
      men b g.b' = rl) g.a ud c na.1 (fun s hs => by rw [hcG s (by simp [hs])]; exact ⟨S1, S2⟩)
      fun A1 A2 hA hAl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨⟨hb.1.1, hb.1.2.1⟩,
        by rw [men_occ hb.2.2]; exact hb.2.1, hb.1.2.2⟩)
    have mA : ∀ s, s ∈ A1 ++ A2 ↔ s ∈ g.a := fun s => hA.mem_iff
    have nA : (A1 ++ A2).Nodup := hA.nodup_iff.mpr na.1
    generalize hc1 : pset (pset c A1 3900) A2 1 = c1
    have c1A1 : ∀ s, s ∈ A1 → c1 s = 3900 := fun s hs => by
      rw [← hc1, pset_out fun h => (List.nodup_append.mp nA).2.2 s hs s h rfl, pset_in hs]
    have c1A2 : ∀ s, s ∈ A2 → c1 s = 1 := fun s hs => by rw [← hc1, pset_in hs]
    have c1o : ∀ s, s ∉ g.a → c1 s = c s := fun s hs => by
      rw [← mA, List.mem_append, not_or] at hs
      rw [← hc1, pset_out hs.2, pset_out hs.1]
    -- second list
    have d2 : ∀ s, s ∈ g.a' → s ∉ g.a := fun s hs h => na.2.2 s h s hs rfl
    refine (choose (m1 := 3900) (m2 := 1) (by decide) _ (fun b => Qf b ∧ men b g.b = ul ∧
      men b g.b' = rl) g.a' rd c1 na.2.1 (fun s hs => by
        rw [c1o s (d2 s hs), hcG s (by simp [hs])]; exact ⟨S1, S2⟩)
      fun B1 B2 hB hBl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2.1,
        by rw [men_occ hb.2.2]; exact hb.2.1, hb.1.2.2⟩)
    have mB : ∀ s, s ∈ B1 ++ B2 ↔ s ∈ g.a' := fun s => hB.mem_iff
    have nB : (B1 ++ B2).Nodup := hB.nodup_iff.mpr na.2.1
    generalize hc2 : pset (pset c1 B1 3900) B2 1 = c2
    have c2B1 : ∀ s, s ∈ B1 → c2 s = 3900 := fun s hs => by
      rw [← hc2, pset_out fun h => (List.nodup_append.mp nB).2.2 s hs s h rfl, pset_in hs]
    have c2B2 : ∀ s, s ∈ B2 → c2 s = 1 := fun s hs => by rw [← hc2, pset_in hs]
    have c2o : ∀ s, s ∉ g.a' → c2 s = c1 s := fun s hs => by
      rw [← mB, List.mem_append, not_or] at hs
      rw [← hc2, pset_out hs.2, pset_out hs.1]
    -- third list
    have d3 : ∀ s, s ∈ g.b → s ∉ g.a ∧ s ∉ g.a' := fun s hs =>
      ⟨fun h => nab.2.2 s (by simp [h]) s (by simp [hs]) rfl, fun h => nab.2.2 s (by simp [h]) s (by simp [hs]) rfl⟩
    refine (choose (m1 := 3900) (m2 := 1) (by decide) _ (fun b => Qf b ∧
      men b g.b' = rl) g.b ul c2 nb.1 (fun s hs => by
        rw [c2o s (d3 s hs).2, c1o s (d3 s hs).1, hcG s (by simp [hs])]; exact ⟨S1, S2⟩)
      fun C1 C2 hC hCl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2.1,
        by rw [men_occ hb.2.2]; exact hb.2.1, hb.1.2.2⟩)
    have mC : ∀ s, s ∈ C1 ++ C2 ↔ s ∈ g.b := fun s => hC.mem_iff
    have nC : (C1 ++ C2).Nodup := hC.nodup_iff.mpr nb.1
    generalize hc3 : pset (pset c2 C1 3900) C2 1 = c3
    have c3C1 : ∀ s, s ∈ C1 → c3 s = 3900 := fun s hs => by
      rw [← hc3, pset_out fun h => (List.nodup_append.mp nC).2.2 s hs s h rfl, pset_in hs]
    have c3C2 : ∀ s, s ∈ C2 → c3 s = 1 := fun s hs => by rw [← hc3, pset_in hs]
    have c3o : ∀ s, s ∉ g.b → c3 s = c2 s := fun s hs => by
      rw [← mC, List.mem_append, not_or] at hs
      rw [← hc3, pset_out hs.2, pset_out hs.1]
    -- fourth list
    have d4 : ∀ s, s ∈ g.b' → s ∉ g.a ∧ s ∉ g.a' ∧ s ∉ g.b := fun s hs =>
      ⟨fun h => nab.2.2 s (by simp [h]) s (by simp [hs]) rfl, fun h => nab.2.2 s (by simp [h]) s (by simp [hs]) rfl,
        fun h => nb.2.2 s h s hs rfl⟩
    refine (choose (m1 := 3900) (m2 := 1) (by decide) _ Qf g.b' rl c3 nb.2.1 (fun s hs => by
        rw [c3o s (d4 s hs).2.2, c2o s (d4 s hs).2.1, c1o s (d4 s hs).1, hcG s (by simp [hs])]; exact ⟨S1, S2⟩)
      fun D1 D2 hD hDl => ?_).mono (Nat.le_refl _) (fun b hb => ⟨hb.1.1, hb.1.2,
        by rw [men_occ hb.2.2]; exact hb.2.1⟩)
    have mD : ∀ s, s ∈ D1 ++ D2 ↔ s ∈ g.b' := fun s => hD.mem_iff
    have nD : (D1 ++ D2).Nodup := hD.nodup_iff.mpr nb.2.1
    generalize hc4 : pset (pset c3 D1 3900) D2 1 = c4
    have c4D1 : ∀ s, s ∈ D1 → c4 s = 3900 := fun s hs => by
      rw [← hc4, pset_out fun h => (List.nodup_append.mp nD).2.2 s hs s h rfl, pset_in hs]
    have c4D2 : ∀ s, s ∈ D2 → c4 s = 1 := fun s hs => by rw [← hc4, pset_in hs]
    have c4o : ∀ s, s ∉ g.b' → c4 s = c3 s := fun s hs => by
      rw [← mD, List.mem_append, not_or] at hs
      rw [← hc4, pset_out hs.2, pset_out hs.1]
    -- values of the last board
    have iA : ∀ s, s ∈ A1 → s ∈ g.a := fun s hs => (mA s).mp (by simp [hs])
    have iB : ∀ s, s ∈ B1 → s ∈ g.a' := fun s hs => (mB s).mp (by simp [hs])
    have iC : ∀ s, s ∈ C1 → s ∈ g.b := fun s hs => (mC s).mp (by simp [hs])
    have iD : ∀ s, s ∈ D1 → s ∈ g.b' := fun s hs => (mD s).mp (by simp [hs])
    have va : ∀ s, s ∈ g.a → c4 s = c1 s := fun s hs => by
      rw [c4o s fun h => (d4 s h).1 hs, c3o s fun h => (d3 s h).1 hs, c2o s fun h => d2 s h hs]
    have vb : ∀ s, s ∈ g.a' → c4 s = c2 s := fun s hs => by
      rw [c4o s fun h => (d4 s h).2.1 hs, c3o s fun h => (d3 s h).2 hs]
    have vc : ∀ s, s ∈ g.b → c4 s = c3 s := fun s hs => by rw [c4o s fun h => (d4 s h).2.2 hs]
    have vo : ∀ s, s ∉ (g.a ++ g.a') ++ (g.b ++ g.b') → c4 s = c s := fun s hs => by
      simp only [List.mem_append, not_or] at hs
      rw [c4o s hs.2.2, c3o s hs.2.1, c2o s hs.1.2, c1o s hs.1.1]
    have hN : ∀ k, Nc c4 k = Nc c k := by
      refine Nc_congr fun s => ?_
      have k1 : ∀ e, cls 3901 e = 99 := by intro e; cases e <;> rfl
      have k2 : ∀ e, cls 3900 e = 99 := by intro e; cases e <;> rfl
      have k3 : ∀ e, cls 1 e = 99 := by intro e; cases e <;> rfl
      by_cases hs : s ∈ (g.a ++ g.a') ++ (g.b ++ g.b')
      · rw [hcG s hs, k1]
        simp only [List.mem_append] at hs
        rcases hs with (hs | hs) | (hs | hs)
        · rw [va s hs]
          rcases List.mem_append.mp ((mA s).mpr hs) with h | h
          · rw [c1A1 s h, k2]
          · rw [c1A2 s h, k3]
        · rw [vb s hs]
          rcases List.mem_append.mp ((mB s).mpr hs) with h | h
          · rw [c2B1 s h, k2]
          · rw [c2B2 s h, k3]
        · rw [vc s hs]
          rcases List.mem_append.mp ((mC s).mpr hs) with h | h
          · rw [c3C1 s h, k2]
          · rw [c3C2 s h, k3]
        · rcases List.mem_append.mp ((mD s).mpr hs) with h | h
          · rw [c4D1 s h, k2]
          · rw [c4D2 s h, k3]
      · rw [vo s hs]
    have nO : ((A1 ++ B1) ++ (C1 ++ D1)).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨(List.nodup_append.mp nA).1, (List.nodup_append.mp nB).1,
          fun a ha b hb => na.2.2 a (iA a ha) b (iB b hb)⟩
      · rw [List.nodup_append]
        exact ⟨(List.nodup_append.mp nC).1, (List.nodup_append.mp nD).1,
          fun a ha b hb => nb.2.2 a (iC a ha) b (iD b hb)⟩
      · intro a ha b hb
        refine nab.2.2 a ?_ b ?_
        · rcases List.mem_append.mp ha with h | h
          · simp [iA a h]
          · simp [iB a h]
        · rcases List.mem_append.mp hb with h | h
          · simp [iC b h]
          · simp [iD b h]
    have st2 := stage2 (c := c4) (Od := A1 ++ B1) (Ol := C1 ++ D1) nO
      (fun s hs => hg.dkA s (by
        rcases List.mem_append.mp hs with h | h
        · simp [iA s h]
        · simp [iB s h]))
      (fun s hs => hg.dkB s (by
        rcases List.mem_append.mp hs with h | h
        · simp [iC s h]
        · simp [iD s h]))
      (fun s hs => by
        rcases List.mem_append.mp hs with h | h <;> rcases List.mem_append.mp h with h | h
        · rw [va s (iA s h)]; exact c1A1 s h
        · rw [vb s (iB s h)]; exact c2B1 s h
        · rw [vc s (iC s h)]; exact c3C1 s h
        · exact c4D1 s h)
      (fun s hs => by
        simp only [List.mem_append, not_or] at hs
        by_cases hs' : s ∈ (g.a ++ g.a') ++ (g.b ++ g.b')
        · simp only [List.mem_append] at hs'
          rcases hs' with (h | h) | (h | h)
          · rw [va s h, c1A2 s ((List.mem_append.mp ((mA s).mpr h)).resolve_left hs.1.1)]; exact .inl rfl
          · rw [vb s h, c2B2 s ((List.mem_append.mp ((mB s).mpr h)).resolve_left hs.1.2)]; exact .inl rfl
          · rw [vc s h, c3C2 s ((List.mem_append.mp ((mC s).mpr h)).resolve_left hs.2.1)]; exact .inl rfl
          · rw [c4D2 s ((List.mem_append.mp ((mD s).mpr h)).resolve_left hs.2.2)]; exact .inl rfl
        · rw [vo s hs']; exact hcO s hs') p.d
      (dw := dw) (db := db) (lw := lw) (lb := lb) (x := x) (y := y)
      (by rw [List.length_append, List.length_append, hAl, hBl, hCl, hDl]; exact hsum)
    simp only [hN, List.length_append, hAl, hBl, hCl, hDl] at st2
    exact st2
  -- sum over all numbers
  have two : ∀ D, D ∈ p.prs → ∀ L, L ∈ p.prs → Mny (fun b => Mem c b ∧
      (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq) = D ∧
      (cg b (fun j => j == 19) allSq, cg b (fun j => j == 25) allSq) = L ∧
      cg b gWn allSq = p.NW ∧ cg b gBn allSq = p.NB ∧ Kd p.d b ∧ men b g.a + men b g.b ≤ p.U)
      (tmH p st D L) := by
    rintro ⟨D1, D2⟩ - ⟨L1, L2⟩ -
    simp only [tmH, force_eq]
    simp only [hdg 0 (by decide), hdg 1 (by decide), hdg 2 (by decide), hdg 3 (by decide), hdg 4 (by decide),
      hdg 5 (by decide), hdg 6 (by decide), hdg 7 (by decide), hdg 8 (by decide), hdg 9 (by decide),
      hdg 10 (by decide), hdg 11 (by decide)]
    rw [Bool.cond_eq_ite]
    split
    case isFalse => exact Mny.zero _
    rename_i hc
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    generalize hx : p.NW - (Nc c 0 + Nc c 1 + (Nc c 2 + Nc c 3) + (D1 + L1)) = x
    generalize hy : p.NB - (Nc c 6 + Nc c 7 + (Nc c 8 + Nc c 9) + (D2 + L2)) = y
    generalize hdw : D1 - Nc c 4 = dw
    generalize hdb : D2 - Nc c 10 = db
    generalize hlw : L1 - Nc c 5 = lw
    generalize hlb : L2 - Nc c 11 = lb
    generalize hR : ch (x + y) x * (fk (Nc c 0) (Nc c 3 + x) p.d.qw (p.d.rw - Nc c 2) (p.d.nw - Nc c 1) (p.d.tw - Nc c 2) *
      fk (Nc c 6) (Nc c 9 + y) p.d.qb (p.d.rb - Nc c 8) (p.d.nb - Nc c 7) (p.d.tb - Nc c 8)) = R
    generalize hn : dw + db + (lw + lb) + (x + y) = n
    rw [Zz, sumR_mul]
    refine (Mny.sumR (fun b => men b g.a + men b g.a') _ (fun i b => (Mem c b ∧
      (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq) = (D1, D2) ∧
      (cg b (fun j => j == 19) allSq, cg b (fun j => j == 25) allSq) = (L1, L2) ∧
      cg b gWn allSq = p.NW ∧ cg b gBn allSq = p.NB ∧ Kd p.d b ∧ men b g.a + men b g.b ≤ p.U) ∧
      men b g.a + men b g.a' = i) 25 (fun i _ => ?_) (fun i _ b hb => hb.2)).mono (Nat.le_refl _)
      (fun b ⟨i, _, hb⟩ => hb.1)
    rw [Bool.cond_eq_ite]
    split
    case isFalse => rw [Nat.zero_mul]; exact Mny.zero _
    rename_i hin
    simp only [Nat.ble_eq] at hin
    simp only [Nat.mul_eq, Nat.sub_eq]
    rw [Occ, Nat.mul_assoc, sumR_mul]
    refine (Mny.sumR (fun b => men b g.a) _ (fun ud b => ((Mem c b ∧
      (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq) = (D1, D2) ∧
      (cg b (fun j => j == 19) allSq, cg b (fun j => j == 25) allSq) = (L1, L2) ∧
      cg b gWn allSq = p.NW ∧ cg b gBn allSq = p.NB ∧ Kd p.d b ∧ men b g.a + men b g.b ≤ p.U) ∧
      men b g.a + men b g.a' = i) ∧ men b g.a = ud) 17 (fun ud _ => ?_) (fun i _ b hb => hb.2)).mono
      (Nat.le_refl _) (fun b ⟨i, _, hb⟩ => hb.1)
    rw [sumR_mul]
    refine (Mny.sumR (fun b => men b g.b) _ (fun ul b => (((Mem c b ∧
      (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq) = (D1, D2) ∧
      (cg b (fun j => j == 19) allSq, cg b (fun j => j == 25) allSq) = (L1, L2) ∧
      cg b gWn allSq = p.NW ∧ cg b gBn allSq = p.NB ∧ Kd p.d b ∧ men b g.a + men b g.b ≤ p.U) ∧
      men b g.a + men b g.a' = i) ∧ men b g.a = ud) ∧ men b g.b = ul) 17 (fun ul _ => ?_)
      (fun i _ b hb => hb.2)).mono (Nat.le_refl _) (fun b ⟨i, _, hb⟩ => hb.1)
    rw [Bool.cond_eq_ite]
    split
    case isFalse => rw [Nat.zero_mul]; exact Mny.zero _
    rename_i hu
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at hu
    obtain ⟨⟨u1, u2⟩, u3⟩ := hu
    simp only [Nat.mul_eq, Nat.sub_eq]
    have k := main dw db lw lb x y ud (i - ud) ul (n - i - ul) (by omega)
    rw [show ud + (i - ud) = i by omega, show ul + (n - i - ul) = n - i by omega, hR] at k
    refine k.mono (Nat.le_of_eq (by ac_rfl)) ?_
    rintro b ⟨⟨g0, g1, g2, g3, g4, g5, g6, g7⟩, g8, g9, g10, g11⟩
    refine ⟨⟨⟨⟨g0, ?_, ?_, ?_, ?_, g7, by omega⟩, by omega⟩, g8⟩, g10⟩
    · rw [g1, g3]; simp only [Prod.mk.injEq]; omega
    · rw [g2, g4]; simp only [Prod.mk.injEq]; omega
    · rw [g5]; omega
    · rw [g6]; omega
  refine (Mny.sum (fun b => (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq)) _
    (fun D b => (Mem c b ∧ FinH p g b) ∧ (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq) = D)
    p.prs hp (fun D hD => ?_) (fun D _ b hb => hb.2)).mono (Nat.le_refl _) (fun b ⟨_, _, hb⟩ => hb.1)
  refine (Mny.sum (fun b => (cg b (fun j => j == 19) allSq, cg b (fun j => j == 25) allSq)) _ _
    p.prs hp (fun L hL => two D hD L hL) (fun L _ b hb => hb.2.2.1)).mono (Nat.le_refl _) ?_
  rintro b ⟨L, hL, h0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨⟨h0, by rw [h1]; exact hD, by rw [h2]; exact hL, h3, h4, h5, h6⟩, h1⟩

end Chess.Reg
