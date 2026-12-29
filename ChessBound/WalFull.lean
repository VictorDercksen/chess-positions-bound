import ChessBound.WalTidy
import ChessBound.RegExch

/-! # Boards of a family with walls -/

namespace Chess.RegW
open Chess.Low Chess.Reg

variable {wl : Sq → Bool} {P : Position → Prop} {T : Tm} {c m : Nat}

/-- The walls are the squares with a fixed pawn. -/
def wlG (G : Geo) (s : Sq) : Bool := G.A0 s == 2 || G.A0 s == 128

/-- The finite conditions for one choice of the tempo men. -/
def tmB (G : Geo) (T : Tm) : Bool :=
  T.ok && safeT T (AT G.A0 T) && (allSq.all fun s => !wlG G s || !T.sq s) && (reg G.ns).all fun s => AT G.A0 T s == FULL && G.A0 s == FULL

structure Setting (G : Geo) (c m : Nat) : Prop where
  hN : okN (wlG G) G.ns = true
  hc : HWw c m
  hm : c = m + 4
  h2 : 2 ≤ m
  h7 : c ≤ 7

theorem tm_env {G : Geo} (S : Setting G c m) (hP : QC P) (h : tmB G T = true) :
    Env (wlG G) P T (AT G.A0 T) c m := by
  simp only [tmB, Bool.and_eq_true] at h
  refine ⟨hP, h.1.1.1, h.1.1.2, S.hc, S.hm, S.h2, fun s hs => ?_⟩
  have h1 := List.all_eq_true.mp h.1.2 s (mem_all s)
  rw [hs, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
  simp only [AT, h1]
  simpa [wlG] using hs

theorem tm_full {G : Geo} (h : tmB G T = true) {s : Sq} (hs : s ∈ reg G.ns) :
    AT G.A0 T s = FULL ∧ G.A0 s = FULL ∧ T.sq s = false := by
  simp only [tmB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have := h.2 s hs
  refine ⟨this.1, this.2, ?_⟩
  cases h3 : T.sq s with
  | false => rfl
  | true => have h4 := this.1; simp [AT, h3, FULL] at h4

/-- A board of the family. -/
structure Adm (G : Geo) (c m : Nat) (T : Tm) (F : Board) : Prop where
  mem : Mem G.A0 F
  has : Has T F
  bis : ∀ e, bis F e allSq ≤ m
  num : men F allSq + 17 ≤ (reg G.ns).length + c
  sp : ∃ o, o ∈ wins G.ns ∧ men F (cw (wlG G) o) ≤ cap (wlG G) c o

theorem strip_reg {G : Geo} (hT : tmB G T = true) (F : Board) {s : Sq} (hs : s ∈ reg G.ns) :
    strip T F s = F s := by
  have := (tm_full hT hs).2.2
  simp only [Tm.sq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
  simp [strip, setSq, this.1.1.1, this.1.2]

theorem win_reg {ns : List Node} (hN : okN wl ns = true) {o : Nat} (ho : o ∈ wins ns) {s : Sq}
    (hs : s ∈ cw wl o) : s ∈ reg ns := ((okN_tree hN).wd o ho).sub s hs

theorem Adm.room {G : Geo} (S : Setting G c m) (hT : tmB G T = true) {F : Board}
    (h : Adm G c m T F) : Room (wlG G) (AT G.A0 T) c m G.ns (strip T F) := by
  have hn := (okN_tree S.hN).nodup
  have e : ∀ g, cg (strip T F) g (reg G.ns) = cg F g (reg G.ns) := fun g =>
    cg_congr fun s hs => strip_reg hT F hs
  refine ⟨strip_mem h.mem h.has, fun e' => ?_, ?_, ?_⟩
  · rw [bis_cg, e, ← bis_cg]
    exact Nat.le_trans (countP_sub _ hn fun s _ => mem_all s) (h.bis e')
  · rw [men_cg, e, ← men_cg]
    have := men_sub F hn fun s _ => mem_all s
    have := h.num
    omega
  · obtain ⟨o, ho, h1⟩ := h.sp
    refine ⟨o, ho, ?_⟩
    have : men (strip T F) (cw (wlG G) o) = men F (cw (wlG G) o) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => strip_reg hT F (win_reg S.hN ho hs)
    omega

theorem Adm.of_tot {G : Geo} {F F' : Board} {T' : Tm} (h : Adm G c m T F) (ht : Tot F F')
    (hm : Mem G.A0 F') (hh : Has T' F') (hs : ∃ o, o ∈ wins G.ns ∧ men F' (cw (wlG G) o) ≤ cap (wlG G) c o) :
    Adm G c m T' F' :=
  ⟨hm, hh, fun e => by rw [bis_cg, ht, ← bis_cg]; exact h.bis e,
    by rw [men_cg, ht, ← men_cg]; exact h.num, hs⟩

/-- A new arrangement of the region. -/
theorem lift {G : Geo} (S : Setting G c m) (hP : QC P) (hT : tmB G T = true) {F : Board}
    (h : Adm G c m T F) {b1 : Board} (r : Same (AT G.A0 T) (reg G.ns) (strip T F) b1)
    (hs : ∃ o, o ∈ wins G.ns ∧ men b1 (cw (wlG G) o) ≤ cap (wlG G) c o) (hc : Cn P T (strip T F) b1) :
    ∃ F1, Cf P F F1 ∧ Adm G c m T F1 ∧ Tot F F1 ∧ strip T F1 = b1 ∧
      (∀ s, s ∉ reg G.ns → F1 s = F s) ∧ ∀ s, s ∈ reg G.ns → F1 s = b1 s := by
  have E := tm_env S hP hT
  have hne := (T.facts E.hT).1.2.2.1
  have hf := safeT_free E.hA r.mem
  have hn := (okN_tree S.hN).nodup
  have hh := Has.put hf E.hT
  have h2 : ∀ s, s ∈ reg G.ns → put T b1 false false s = b1 s := by
    intro s hs
    have := (tm_full hT hs).2.2
    simp only [Tm.sq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    simp [put, setSq, Tm.w, Tm.b, this.1.1.1, this.1.2]
  have h1 : ∀ s, s ∉ reg G.ns → put T b1 false false s = F s := by
    intro s hs
    have h3 := r.off s hs
    simp only [strip, setSq] at h3
    simp only [put, setSq, Tm.w, Tm.b, Bool.false_eq_true, ite_false]
    split
    · subst_vars; exact h.has.c.symm
    · rename_i h4
      split
      · subst_vars; exact h.has.a.symm
      · rename_i h5; simpa [h4, h5] using h3
  have ht : Tot F (put T b1 false false) := by
    intro g
    have h3 := cg_split (put T b1 false false) g allSq fun s => (reg G.ns).contains s
    have h4 := cg_split F g allSq fun s => (reg G.ns).contains s
    have hp := filter_perm hn nodup_all fun s _ => mem_all s
    have h5 : ∀ F : Board, cg F g (allSq.filter fun s => (reg G.ns).contains s) = cg F g (reg G.ns) :=
      fun F => hp.countP_eq _
    have h6 : cg (put T b1 false false) g (reg G.ns) = cg F g (reg G.ns) := by
      rw [cg_congr h2, r.cg g _ hn fun _ h => h]
      exact cg_congr fun s hs => strip_reg hT F hs
    have h7 : cg (put T b1 false false) g (allSq.filter fun s => !(reg G.ns).contains s) =
        cg F g (allSq.filter fun s => !(reg G.ns).contains s) := by
      refine cg_congr fun s hs => h1 s ?_
      simpa using (List.mem_filter.mp hs).2
    rw [h3, h4, h5, h5, h6, h7]
  have hm : Mem G.A0 (put T b1 false false) := by
    intro s
    by_cases hs : s ∈ reg G.ns
    · rw [h2 s hs, (tm_full hT hs).2.1, ← (tm_full hT hs).1]; exact r.mem s
    · rw [h1 s hs]; exact h.mem s
  have hst := strip_put hf hne
  refine ⟨put T b1 false false, ?_, h.of_tot ht hm hh ?_, ht, hst, h1, h2⟩
  · exact Cf.of hP E.hT E.hA h.has hh (strip_mem h.mem h.has) (by rw [hst]; exact r.mem)
      (by rw [hst]; exact hc)
  · obtain ⟨o, ho, h3⟩ := hs
    refine ⟨o, ho, ?_⟩
    have : men (put T b1 false false) (cw (wlG G) o) = men b1 (cw (wlG G) o) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => h2 s (win_reg S.hN ho hs)
    omega

def zB (wl : Sq → Bool) (ns : List Node) (v : Nat) (Z : List Sq) : Bool :=
  (wins ns).contains v && decide Z.Nodup && Z.all (cw wl v).contains &&
  [true, false].all fun e => decide (Z.countP (fun s => dk s == e) ≤ 2)

theorem zB_sound {ns : List Node} {v : Nat} {Z : List Sq} (h : zB wl ns v Z = true) :
    v ∈ wins ns ∧ Z.Nodup ∧ (∀ s, s ∈ Z → s ∈ cw wl v) ∧
      ∀ e, Z.countP (fun s => dk s == e) ≤ 2 := by
  simp only [zB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun e => h.2 e (by cases e <;> simp)⟩

/-- The man `p` on `e` can go into the region if the squares `Em` are empty. -/
def outB (G : Geo) (T : Tm) (Em : List Sq) (e : Sq) (p : Piece) (o : Out) : Bool :=
  zB (wlG G) G.ns o.v o.Z && o.Z.contains (lastD e o.path) &&
  (!isB (some p) || dk e == dk (lastD e o.path)) &&
  goB T (Az (AT G.A0 T) (e :: (Em ++ o.Z))) p e o.path

theorem absorb1 {G : Geo} (S : Setting G c m) (hP : QC P) (hT : tmB G T = true) {F : Board}
    (h : Adm G c m T F) {Em : List Sq} (hE : ∀ s, s ∈ Em → s ∉ reg G.ns ∧ F s = none) {e : Sq}
    (he : e ∉ reg G.ns) (heT : T.sq e = false) (he0 : (G.A0 e).testBit 0 = true) {p : Piece}
    (hp : okK p.kind = true) (hFe : F e = some p) {o : Out} (ho : outB G T Em e p o = true) :
    ∃ F1, Cf P F F1 ∧ Adm G c m T F1 ∧ Tot F F1 ∧ F1 e = none ∧
      ∀ s, s ∉ reg G.ns → s ≠ e → F1 s = F s := by
  have E := tm_env S hP hT
  simp only [outB, Bool.and_eq_true] at ho
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ho
  obtain ⟨hv, hZ1, hZ2, hZ3⟩ := zB_sound h1
  have hz : lastD e o.path ∈ o.Z := by simpa using h2
  generalize hzz : lastD e o.path = z at hz h3
  obtain ⟨b1, c1, r1, s1, z1⟩ := tidy E S.h7 S.hN (fun s hs => (tm_full hT hs).1) (h.room S hT)
    hv hZ1 hZ2 hZ3
  obtain ⟨F1, c2, a1, t1, e1, off1, on1⟩ := lift S hP hT h r1 ⟨o.v, hv, by omega⟩ c1
  have hzr : z ∈ reg G.ns := win_reg S.hN hv (hZ2 z hz)
  have hzT := (tm_full hT hzr).2.2
  have hne : e ≠ z := by rintro rfl; exact he hzr
  have hbe : b1 e = some p := by rw [r1.off e he, strip_not heT, hFe]
  have hbz : b1 z = none := z1 z hz
  have hFz : F1 z = none := by rw [on1 z hzr, hbz]
  have hF1e : F1 e = some p := by rw [off1 e he, hFe]
  have hsw : swOK F1 e z := by
    rw [swOK, hFz, hF1e]
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
    rcases h3 with h3 | h3
    · exact .inr ⟨h3, rfl⟩
    · exact .inl h3
  have hAz : Mem (Az (AT G.A0 T) (e :: (Em ++ o.Z))) (setSq b1 e none) := by
    have : Mem (AT G.A0 T) (setSq b1 e none) := by
      intro s
      simp only [setSq]; split
      · subst_vars; simp only [AT, heT]; exact he0
      · exact r1.mem s
    refine Az_mem this fun s hs => ?_
    simp only [setSq]; split
    · rfl
    · rename_i h5
      rcases List.mem_cons.mp hs with h6 | h6
      · exact absurd h6 h5
      · rcases List.mem_append.mp h6 with h6 | h6
        · rw [r1.off s (hE s h6).1]
          simp only [strip, setSq]; split
          · rfl
          · split
            · rfl
            · exact (hE s h6).2
        · exact z1 s h6
  have g := goB_sound hP E.hT hbe hAz (safeT_ks E.hA r1.mem) (safeT_free E.hA r1.mem) heT
    (by simp [Az]) h4
  rw [hzz, mv_sw hbe hbz, ← e1, ← strip_sw heT hzT] at g
  have hmem : Mem G.A0 (sw F1 e z) := by
    intro s
    by_cases h5 : s = e
    · subst h5; rw [sw_left, hFz]; exact he0
    · by_cases h6 : s = z
      · subst h6; rw [sw_right, hF1e, (tm_full hT hzr).2.1]
        obtain ⟨c, k⟩ := p; rw [full_ok]; exact hp
      · rw [sw_off h5 h6]; exact a1.mem s
  have hhas := a1.has.sw heT hzT
  refine ⟨sw F1 e z, c2.trans (Cf.of hP E.hT E.hA a1.has hhas (strip_mem a1.mem a1.has)
    (strip_mem hmem hhas) g), a1.of_tot (Tot.sw hsw) hmem hhas ⟨o.v, hv, ?_⟩, t1.trans (Tot.sw hsw),
    by rw [sw_left, hFz], fun s hs hse => ?_⟩
  · have h5 : men (sw F1 e z) (cw (wlG G) o.v) ≤ (cw (wlG G) o.v).countP (fun s => (F1 s).isSome) + 1 := by
      refine countP_but_one (q := z) (nodup_cw ((okN_tree S.hN).wd _ hv).org) fun t ht htz hbt => ?_
      have : t ≠ e := by rintro rfl; exact he (win_reg S.hN hv ht)
      rw [sw_off this htz] at hbt; exact hbt
    have h6 : men F1 (cw (wlG G) o.v) = men b1 (cw (wlG G) o.v) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => on1 s (win_reg S.hN hv hs)
    have h7 : (cw (wlG G) o.v).countP (fun s => (F1 s).isSome) = men F1 (cw (wlG G) o.v) := rfl
    omega
  · have : s ≠ z := by rintro rfl; exact hs hzr
    rw [sw_off hse this, off1 s hs]

/-- All men outside the region, in the order of the list. -/
def absB (G : Geo) (T : Tm) (tb : Sq → Nat → Out) : List Sq → List Sq → Bool
  | _, [] => true
  | Em, e :: es => !(reg G.ns).contains e && (e == T.a' || e == T.c' ||
      (!T.sq e && G.A0 e % 2 == 1 && (List.range 13).all fun j => j == 0 || !(G.A0 e).testBit j ||
        (okK (pce j).kind && outB G T Em e (pce j) (tb e j)))) && absB G T tb (e :: Em) es

theorem absorb {G : Geo} (S : Setting G c m) (hP : QC P) (hT : tmB G T = true)
    {tb : Sq → Nat → Out} : ∀ (es Em : List Sq) (F : Board), absB G T tb Em es = true →
      Adm G c m T F → (∀ s, s ∈ Em → s ∉ reg G.ns ∧ F s = none) →
      ∃ F1, Cf P F F1 ∧ Adm G c m T F1 ∧ Tot F F1 ∧ (∀ s, s ∈ es → F1 s = none) ∧
        (∀ s, s ∈ Em → F1 s = none) ∧ ∀ s, s ∉ reg G.ns → s ∉ es → F1 s = F s
  | [], Em, F, _, h, hE => ⟨F, Cf.rfl, h, fun _ => rfl, by simp, fun s hs => (hE s hs).2, fun _ _ _ => rfl⟩
  | e :: es, Em, F, hB, h, hE => by
    simp only [absB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hB
    obtain ⟨⟨h1, h2⟩, h3⟩ := hB
    have step : ∃ F1, Cf P F F1 ∧ Adm G c m T F1 ∧ Tot F F1 ∧ F1 e = none ∧
        ∀ s, s ∉ reg G.ns → s ≠ e → F1 s = F s := by
      cases hFe : F e with
      | none => exact ⟨F, Cf.rfl, h, fun _ => rfl, hFe, fun _ _ _ => rfl⟩
      | some p =>
        simp only [Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with (h2 | h2) | h2
        · rw [h2, h.has.a'] at hFe; cases hFe
        · rw [h2, h.has.c'] at hFe; cases hFe
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
            List.mem_range] at h2
          obtain ⟨⟨h4, h5⟩, h6⟩ := h2
          have h7 := h6 (cod (some p)) (cod_lt _)
          have h8 := h.mem e
          rw [hFe] at h8
          have h9 : cod (some p) ≠ 0 := by obtain ⟨c, k⟩ := p; cases c <;> cases k <;> decide
          simp only [h8, h9, pce_cod, Bool.or_eq_true, Bool.not_true, Bool.false_eq_true, beq_iff_eq,
            false_or, Bool.and_eq_true] at h7
          exact absorb1 S hP hT h hE h1 h4 (by rw [Nat.testBit_zero, h5]; rfl) h7.1 hFe h7.2
    obtain ⟨F1, c1, a1, t1, n1, o1⟩ := step
    have hE1 : ∀ s, s ∈ e :: Em → s ∉ reg G.ns ∧ F1 s = none := by
      intro s hs
      by_cases hse : s = e
      · subst hse; exact ⟨h1, n1⟩
      · have hs := (List.mem_cons.mp hs).resolve_left hse
        exact ⟨(hE s hs).1, by rw [o1 s (hE s hs).1 hse]; exact (hE s hs).2⟩
    obtain ⟨F2, c2, a2, t2, n2, k2, o2⟩ := absorb S hP hT es (e :: Em) F1 h3 a1 hE1
    refine ⟨F2, c1.trans c2, a2, t1.trans t2, fun s hs => ?_, fun s hs => k2 s (by simp [hs]),
      fun s hs hs' => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact k2 _ (by simp)
      · exact n2 s hs
    · rw [o2 s hs fun h => hs' (by simp [h]), o1 s hs fun h => hs' (by simp [h])]


end Chess.RegW
