import ChessSolve.Won.Region.RegFull

/-!
# Exchange of a man next to a king

The new man `J` stands as a shield on a line of the king, the old man leaves, and the new man
takes his square.
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {T : Tm} {c m : Nat}

/-- `y`: a square of the window `v` for the new man; `Z`: squares that have to be empty;
`p1`: from `y` to the place of the shield; `p2 j`: the way out of the old man with number `j`;
`p3`: from the place of the shield to the king. -/
structure Exd where
  v : Nat
  y : Sq
  Z : List Sq
  p1 : List Sq
  p2 : Nat → List Sq
  p3 : List Sq

def exB (G : Geo) (T : Tm) (Em : List Sq) (s : Sq) (J : Piece) (d : Exd) : Bool :=
  let st := lastD d.y d.p1
  let A := Az (AT G.A0 T) (d.y :: (Em ++ d.Z))
  let As := Az (AT G.A0 T) (s :: d.y :: (Em ++ d.Z))
  zB G.ns d.v (d.y :: d.Z) && !T.sq s && !T.sq st && !(reg G.ns).contains s && !Em.contains s &&
  (st == d.y || Em.contains st) && okK J.kind && (G.A0 s).testBit (cod (some J)) &&
  (!isB (some J) || (dk d.y == dk st && dk st == dk s)) && lastD st d.p3 == s &&
  goB T A J d.y d.p1 && safeT T (aset A st (2 ^ cod (some J))) &&
  (List.range 13).all fun j => !(G.A0 s).testBit j || j == cod (some J) ||
    (j != 0 && okK (pce j).kind && let l := lastD s (d.p2 j)
      (d.y :: d.Z).contains l && l != st && (!isB (some (pce j)) || dk s == dk l) &&
      goB T (aset As st (2 ^ cod (some J))) (pce j) s (d.p2 j) &&
      safeT T (aset (aset As st (2 ^ cod (some J))) l (2 ^ j)) &&
      goB T (aset (Az (AT G.A0 T) (st :: s :: d.y :: (Em ++ d.Z))) l (2 ^ j)) J st d.p3)

theorem swOK_of {b : Board} {x y : Sq} {p : Piece} (hx : b x = some p) (hy : b y = none)
    (h : isB (some p) = true → dk x = dk y) : swOK b x y := by
  cases hB : isB (some p) with
  | true => exact .inl (h hB)
  | false => exact .inr ⟨by rw [hx, hB], by rw [hy]; rfl⟩

theorem bit_self (n : Nat) : (2 ^ n).testBit n = true := by simp [Nat.testBit_two_pow_self]

theorem exch {G : Geo} (S : Setting G c m) (hP : QC P) (hT : tmB G T = true) {F : Board}
    (h : Adm G c m T F) {Em : List Sq} (hE : ∀ s, s ∈ Em → s ∉ reg G.ns ∧ F s = none) {s : Sq}
    {J : Piece} {d : Exd} (hB : exB G T Em s J d = true)
    (hJ : F s = some J ∨ ∃ q, q ∈ reg G.ns ∧ F q = some J ∧ (isB (some J) = true → dk q = dk d.y)) :
    ∃ F1, Cf P F F1 ∧ Adm G c m T F1 ∧ Tot F F1 ∧ F1 s = some J ∧
      ∀ t, t ∉ reg G.ns → t ≠ s → F1 t = F t := by
  by_cases hsJ : F s = some J
  · exact ⟨F, Cf.rfl, h, fun _ => rfl, hsJ, fun _ _ _ => rfl⟩
  obtain ⟨q, hq, hFq, hqd⟩ := hJ.resolve_left hsJ
  have E := tm_env S hP hT
  simp only [exB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, beq_iff_eq, List.all_eq_true, List.mem_range] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩ := hB
  obtain ⟨hv, hZ1, hZ2, hZ3⟩ := zB_sound k1
  generalize hst : lastD d.y d.p1 = st at *
  have k6 : st = d.y ∨ st ∈ Em := by simpa using k6
  -- the old man
  have hbs := h.mem s
  cases hFs : F s with
  | none =>
    rw [hFs] at hbs
    have := k13 0 (by decide)
    have e0 : cod (some J) ≠ 0 := by obtain ⟨c, k⟩ := J; cases c <;> cases k <;> decide
    simp only [cod] at hbs
    simp [hbs, Ne.symm e0] at this
  | some y0 =>
  rw [hFs] at hbs
  have k14 := k13 (cod (some y0)) (cod_lt _)
  have hne : cod (some y0) ≠ cod (some J) := fun e => hsJ (by rw [hFs, cod_inj e])
  simp only [hbs, hne, pce_cod, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    Bool.false_eq_true, false_or, Bool.and_eq_true, bne_iff_ne] at k14
  obtain ⟨⟨-, l1⟩, ⟨⟨⟨⟨⟨l2, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩⟩ := k14
  generalize hl : lastD s (d.p2 (cod (some y0))) = l at *
  have hl2 : l ∈ d.y :: d.Z := by simpa using l2
  -- the arrangement of the region
  have hyr : d.y ∈ reg G.ns := win_reg S.hN hv (hZ2 _ (by simp))
  have hlr : l ∈ reg G.ns := win_reg S.hN hv (hZ2 l hl2)
  have hsq : ∀ t, t ∈ reg G.ns → strip T F t = F t := fun t ht => strip_reg hT F ht
  obtain ⟨b1, c1, r1, s1, y1, z1⟩ := setup E S.h7 S.hN (fun s hs => (tm_full hT hs).1) (h.room S hT)
    hv hZ1 hZ2 hZ3 hq (by rw [hsq q hq, hFq]; rfl) (by rw [hsq q hq, hFq]; exact hqd)
  rw [hsq q hq, hFq] at y1
  obtain ⟨F1, c2, a1, t1, e1, off1, on1⟩ := lift S hP hT h r1 ⟨d.v, hv, s1⟩ c1
  -- different squares
  have n1 : s ≠ d.y := by rintro rfl; exact k4 hyr
  have n2 : s ≠ l := by rintro rfl; exact k4 hlr
  have n3 : s ≠ st := by
    rintro rfl
    rcases k6 with k6 | k6
    · exact n1 k6
    · exact k5 k6
  have hstc : st = d.y ∨ (st ∈ Em ∧ st ∉ reg G.ns ∧ F st = none) := by
    rcases k6 with k6 | k6
    · exact .inl k6
    · exact .inr ⟨k6, hE st k6⟩
  have hTr : ∀ t, t ∈ reg G.ns → T.sq t = false := fun t ht => (tm_full hT ht).2.2
  have f1y : F1 d.y = some J := by rw [on1 _ hyr, y1]
  have f1s : F1 s = some y0 := by rw [off1 s k4, hFs]
  have f1Z : ∀ t, t ∈ d.Z → F1 t = none := fun t ht => by
    rw [on1 t (win_reg S.hN hv (hZ2 t (by simp [ht]))), z1 t ht]
  have f1E : ∀ t, t ∈ Em → F1 t = none := fun t ht => by rw [off1 t (hE t ht).1, (hE t ht).2]
  have f1st : st ≠ d.y → F1 st = none := fun hn => f1E st (hstc.resolve_left hn).1
  -- first move
  let F2 := sw F1 d.y st
  have f2st : F2 st = some J := by show sw F1 d.y st st = _; rw [sw_right, f1y]
  have f2y : st ≠ d.y → F2 d.y = none := fun hn => by
    show sw F1 d.y st d.y = _; rw [sw_left, f1st hn]
  have f2o : ∀ t, t ≠ d.y → t ≠ st → F2 t = F1 t := fun t h1 h2 => sw_off h1 h2
  have f2s : F2 s = some y0 := by rw [f2o s n1 n3, f1s]
  have f2l : F2 l = none := by
    rcases List.mem_cons.mp hl2 with hl3 | hl3
    · rw [hl3]; exact f2y fun e => l3 (by rw [hl3, e])
    · have h5 : l ≠ d.y := by rintro rfl; exact (List.nodup_cons.mp hZ1).1 hl3
      rw [f2o l h5 l3, f1Z l hl3]
  have sw1 : swOK F1 d.y st := by
    by_cases hn : st = d.y
    · exact .inl (by rw [hn])
    · refine swOK_of f1y (f1st hn) fun hj => ?_
      rw [hj] at k9; simp at k9; exact k9.1
  have hTy := hTr _ hyr
  have hTl := hTr _ hlr
  have e2 : strip T F2 = sw b1 d.y st := by show strip T (sw F1 d.y st) = _; rw [strip_sw hTy k3, e1]
  have h2has : Has T F2 := a1.has.sw hTy k3
  have fz2 : ∀ t, t ∈ d.y :: (Em ++ d.Z) → t ≠ st → F2 t = none := by
    intro t ht hts
    by_cases h5 : t = d.y
    · rw [h5]; exact f2y fun e => hts (by rw [h5, e])
    · rw [f2o t h5 hts]
      rcases List.mem_cons.mp ht with h6 | h6
      · exact absurd h6 h5
      · rcases List.mem_append.mp h6 with h6 | h6
        · exact f1E t h6
        · exact f1Z t h6
  -- boards known in part
  have hstrip0 : ∀ (F' : Board) t, F' t = none → strip T F' t = none := by
    intro F' t ht
    simp only [strip, setSq]; split
    · rfl
    · split
      · rfl
      · exact ht
  have m1 : Mem (AT G.A0 T) (strip T F1) := strip_mem a1.mem a1.has
  have m2o : ∀ t, t ≠ st → (AT G.A0 T t).testBit (cod (strip T F2 t)) = true := by
    intro t hts
    by_cases h5 : t = d.y
    · rw [h5, hstrip0 _ _ (f2y fun e => hts (by rw [h5, e])), (tm_full hT hyr).1]; decide
    · have : strip T F2 t = strip T F1 t := by rw [e2, ← e1, sw_off h5 hts]
      rw [this]; exact m1 t
  have m2 : Mem (aset (Az (AT G.A0 T) (d.y :: (Em ++ d.Z))) st (2 ^ cod (some J))) (strip T F2) := by
    intro t
    simp only [aset]; split
    · subst_vars; rw [strip_not k3, f2st]; exact bit_self _
    · rename_i h5
      simp only [Az]; split
      · rename_i h6; rw [hstrip0 _ _ (fz2 t (by simpa using h6) h5)]; decide
      · exact m2o t h5
  have g1 : Cn P T (strip T F1) (strip T F2) := by
    rw [e2, e1]
    have hb1y : b1 d.y = some J := y1
    have hAz : Mem (Az (AT G.A0 T) (d.y :: (Em ++ d.Z))) (setSq b1 d.y none) := by
      have hm : Mem (AT G.A0 T) (setSq b1 d.y none) := by
        intro t; simp only [setSq]; split
        · subst_vars; rw [(tm_full hT hyr).1]; decide
        · exact r1.mem t
      refine Az_mem hm fun t ht => ?_
      simp only [setSq]; split
      · rfl
      · rename_i h5
        have := (List.mem_cons.mp ht).resolve_left h5
        rcases List.mem_append.mp this with h6 | h6
        · rw [← e1]; exact hstrip0 _ _ (f1E t h6)
        · exact z1 t h6
    have g := goB_sound hP E.hT hb1y hAz (safeT_ks E.hA r1.mem) (safeT_free E.hA r1.mem) hTy
      (by simp [Az]) k11
    rw [hst] at g
    by_cases hn : st = d.y
    · have : sw b1 d.y st = b1 := by rw [hn]; funext t; simp only [sw]; split <;> simp_all
      rw [this]; exact Cn.rfl
    · rwa [mv_sw hb1y (by rw [← e1]; exact hstrip0 _ _ (f1st hn))] at g
  -- second move
  let F3 := sw F2 s l
  have f3l : F3 l = some y0 := by show sw F2 s l l = _; rw [sw_right, f2s]
  have f3s : F3 s = none := by show sw F2 s l s = _; rw [sw_left, f2l]
  have f3o : ∀ t, t ≠ s → t ≠ l → F3 t = F2 t := fun t h1 h2 => sw_off h1 h2
  have f3st : F3 st = some J := by rw [f3o st n3.symm (Ne.symm l3), f2st]
  have sw2 : swOK F2 s l := swOK_of f2s f2l fun hj => by simpa [hj] using l4
  have e3 : strip T F3 = sw (strip T F2) s l := strip_sw k2 hTl
  have h3has : Has T F3 := h2has.sw k2 hTl
  have m2' : Mem (aset (Az (AT G.A0 T) (s :: d.y :: (Em ++ d.Z))) st (2 ^ cod (some J)))
      (setSq (strip T F2) s none) := by
    intro t
    simp only [aset, setSq]
    by_cases h5 : t = st
    · rw [ite_eq_left h5, ite_eq_right (by rintro rfl; exact n3 h5), h5, strip_not k3, f2st]
      exact bit_self _
    · rw [ite_eq_right h5]
      by_cases h6 : t = s
      · subst h6; simp [Az, cod]
      · rw [ite_eq_right h6]
        simp only [Az]; split
        · rename_i h7
          have h7 : t ∈ s :: d.y :: (Em ++ d.Z) := by simpa using h7
          rw [hstrip0 _ _ (fz2 t ((List.mem_cons.mp h7).resolve_left h6) h5)]; decide
        · exact m2o t h5
  have g2 : Cn P T (strip T F2) (strip T F3) := by
    have hb : strip T F2 s = some y0 := by rw [strip_not k2, f2s]
    have hAs : aset (Az (AT G.A0 T) (s :: d.y :: (Em ++ d.Z))) st (2 ^ cod (some J)) s = 1 := by
      simp [aset, n3, Az]
    have g := goB_sound hP E.hT hb m2' (safeT_ks k12 m2) (safeT_free k12 m2) k2 hAs l5
    rwa [hl, mv_sw hb (hstrip0 _ _ f2l), ← e3] at g
  have m3o : ∀ t, t ≠ st → t ≠ l → (Az (AT G.A0 T) (s :: d.y :: (Em ++ d.Z)) t).testBit
      (cod (strip T F3 t)) = true := by
    intro t h5 h6
    by_cases h7 : t = s
    · subst h7; rw [hstrip0 _ _ f3s]; simp [Az, cod]
    · have h8 := m2' t
      simp only [aset, setSq, h5, h7, ite_false] at h8
      rw [e3, sw_off h7 h6]; exact h8
  have m3 : Mem (aset (aset (Az (AT G.A0 T) (s :: d.y :: (Em ++ d.Z))) st (2 ^ cod (some J))) l
      (2 ^ cod (some y0))) (strip T F3) := by
    intro t
    simp only [aset]
    by_cases h5 : t = l
    · rw [ite_eq_left h5, h5, strip_not hTl, f3l]; exact bit_self _
    · rw [ite_eq_right h5]
      by_cases h6 : t = st
      · rw [ite_eq_left h6, h6, strip_not k3, f3st]; exact bit_self _
      · rw [ite_eq_right h6]; exact m3o t h6 h5
  -- third move
  let F4 := sw F3 st s
  have f4s : F4 s = some J := by show sw F3 st s s = _; rw [sw_right, f3st]
  have f4st : F4 st = none := by show sw F3 st s st = _; rw [sw_left, f3s]
  have f4o : ∀ t, t ≠ st → t ≠ s → F4 t = F3 t := fun t h1 h2 => sw_off h1 h2
  have sw3 : swOK F3 st s := swOK_of f3st f3s fun hj => by
    rw [hj] at k9; simp at k9; exact k9.2
  have e4 : strip T F4 = sw (strip T F3) st s := strip_sw k3 k2
  have h4has : Has T F4 := h3has.sw k3 k2
  have g3 : Cn P T (strip T F3) (strip T F4) := by
    have hb : strip T F3 st = some J := by rw [strip_not k3, f3st]
    have hm : Mem (aset (Az (AT G.A0 T) (st :: s :: d.y :: (Em ++ d.Z))) l (2 ^ cod (some y0)))
        (setSq (strip T F3) st none) := by
      intro t
      simp only [aset, setSq]
      by_cases h5 : t = l
      · rw [ite_eq_left h5, ite_eq_right (fun h6 => l3 (h5.symm.trans h6)), h5, strip_not hTl, f3l]
        exact bit_self _
      · rw [ite_eq_right h5]
        by_cases h6 : t = st
        · subst h6; simp [Az, cod]
        · rw [ite_eq_right h6]
          have h7 := m3o t h6 h5
          simp only [Az, List.contains_eq_mem, decide_eq_true_eq] at h7 ⊢
          by_cases h8 : t ∈ s :: d.y :: (Em ++ d.Z)
          · rw [ite_eq_left h8] at h7; rw [ite_eq_left (List.mem_cons_of_mem _ h8)]; exact h7
          · rw [ite_eq_right h8] at h7
            rw [ite_eq_right (fun h => h8 ((List.mem_cons.mp h).resolve_left h6))]; exact h7
    have hA1 : aset (Az (AT G.A0 T) (st :: s :: d.y :: (Em ++ d.Z))) l (2 ^ cod (some y0)) st = 1 := by
      simp [aset, Ne.symm l3, Az]
    have g := goB_sound hP E.hT hb hm (safeT_ks l6 m3) (safeT_free l6 m3) k3 hA1 l7
    rwa [k10, mv_sw hb (hstrip0 _ _ f3s), ← e4] at g
  -- the final board
  have f4o' : ∀ t, t ≠ s → t ≠ st → t ≠ l → t ≠ d.y → F4 t = F1 t := fun t h1 h2 h3 h4 => by
    rw [f4o t h2 h1, f3o t h1 h3, f2o t h4 h2]
  have f4l : F4 l = some y0 := by rw [f4o l l3 n2.symm, f3l]
  have f4y : d.y ≠ l → F4 d.y = none := by
    intro h5
    by_cases h6 : st = d.y
    · rw [← h6]; exact f4st
    · rw [f4o _ (Ne.symm h6) n1.symm, f3o _ n1.symm h5, f2y h6]
  have hout : ∀ t, t ∉ reg G.ns → t ≠ s → F4 t = F t := by
    intro t ht hts
    by_cases h5 : t = st
    · rw [h5, f4st]
      rcases hstc with h6 | h6
      · rw [h5, h6] at ht; exact absurd hyr ht
      · exact h6.2.2.symm
    · rw [f4o' t hts h5 (by rintro rfl; exact ht hlr) (by rintro rfl; exact ht hyr), off1 t ht]
  have hmem : Mem G.A0 F4 := by
    intro t
    by_cases hts : t = s
    · rw [hts, f4s]; exact k8
    · by_cases ht : t ∈ reg G.ns
      · by_cases h5 : t = l
        · rw [h5, f4l, (tm_full hT hlr).2.1]; obtain ⟨c, k⟩ := y0; rw [full_ok]; exact l1
        · by_cases h6 : t = d.y
          · rw [h6, f4y (by rw [← h6]; exact h5), (tm_full hT hyr).2.1]; decide
          · by_cases h7 : t = st
            · rw [h7, f4st, ← h7, (tm_full hT ht).2.1]; decide
            · rw [f4o' t hts h7 h5 h6]; exact a1.mem t
      · rw [hout t ht hts]; exact h.mem t
  have htot : Tot F F4 := t1.trans ((Tot.sw sw1).trans ((Tot.sw sw2).trans (Tot.sw sw3)))
  have hwn := nodup_cells ((okN_tree S.hN).wd _ hv).org
  have hsp : men F4 (cells d.v) ≤ c := by
    have h5 : men F4 (cells d.v) ≤
        (cells d.v).countP (fun t => (F1 t).isSome && decide (t ≠ d.y)) + 1 := by
      refine countP_but_one (q := l) hwn fun t ht htl hbt => ?_
      have htr := win_reg S.hN hv ht
      have hts : t ≠ s := by rintro rfl; exact k4 htr
      have h6 : t ≠ d.y := by
        rintro rfl; rw [f4y htl] at hbt; cases hbt
      have h7 : t ≠ st := by
        rintro rfl; rw [f4st] at hbt; cases hbt
      rw [f4o' t hts h7 htl h6] at hbt
      simp [hbt, h6]
    have h6 : men F1 (cells d.v) =
        (cells d.v).countP (fun t => (F1 t).isSome && decide (t ≠ d.y)) + 1 := by
      refine countP_new hwn (hZ2 d.y (by simp)) (by simp) (by rw [f1y]; rfl) ?_
      intro t _ hty; simp [hty]
    have h7 : men F1 (cells d.v) = men b1 (cells d.v) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => on1 s (win_reg S.hN hv hs)
    omega
  refine ⟨F4, c2.trans ?_, h.of_tot htot hmem h4has ⟨d.v, hv, hsp⟩, htot, f4s, hout⟩
  exact Cf.of hP E.hT E.hA a1.has h4has m1 (strip_mem hmem h4has) (g1.trans (g2.trans g3))

/-- Another pair of tempo men. -/
theorem Adm.switch {G : Geo} {T' : Tm} {F : Board} (h : Adm G c m T F) (h' : Has T' F) :
    Adm G c m T' F := ⟨h.mem, h', h.bis, h.num, h.sp⟩

/-- Two boards that agree outside the region. -/
theorem same_reg {G : Geo} (S : Setting G c m) (hP : QC P) (hT : tmB G T = true) {F F' : Board}
    (h : Adm G c m T F) (h' : Adm G c m T F') (ht : Tot F F')
    (ho : ∀ s, s ∉ reg G.ns → F' s = F s) : Cf P F F' := by
  have E := tm_env S hP hT
  have hn := (okN_tree S.hN).nodup
  have r := h.room S hT
  have r' := h'.room S hT
  refine Cf.of hP E.hT E.hA h.has h'.has r.mem r'.mem ?_
  refine region E S.hN (fun s hs => (tm_full hT hs).1) ⟨⟨r.mem, r.bis, by simp⟩,
    ⟨r'.mem, r'.bis, by simp⟩, r.sp, r'.sp, by simp, fun s hs => ?_, fun g => ?_⟩
  · simp only [strip, setSq]; split
    · rfl
    · split
      · rfl
      · exact (ho s hs).symm
  · rw [cg_congr fun s hs => strip_reg hT F hs, cg_congr fun s hs => strip_reg hT F' hs]
    show cg F g _ = cg F' g _
    have h3 := cg_split F g allSq fun s => (reg G.ns).contains s
    have h4 := cg_split F' g allSq fun s => (reg G.ns).contains s
    have hp := filter_perm hn nodup_all fun s _ => mem_all s
    have h5 : ∀ F : Board, cg F g (allSq.filter fun s => (reg G.ns).contains s) = cg F g (reg G.ns) :=
      fun F => hp.countP_eq _
    have h7 : cg F' g (allSq.filter fun s => !(reg G.ns).contains s) =
        cg F g (allSq.filter fun s => !(reg G.ns).contains s) := by
      refine cg_congr fun s hs => ho s ?_
      simpa using (List.mem_filter.mp hs).2
    have h8 := ht g
    rw [h5] at h3 h4
    omega

end Chess.WonRegion
