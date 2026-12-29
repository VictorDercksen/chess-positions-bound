import ChessSolve.Won.Region.RegTidy

/-!
# Whole boards

The tempo men belong to the board now. A position is described by the whole board; the choice
of the tempo men is a tool that may change during the argument.
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {T : Tm} {c m : Nat}

/-- The board occurs with either side to move. -/
def RP (P : Position → Prop) (F : Board) : Prop := ∀ t, P ⟨F, t, noC, none⟩

/-- The tempo men stand on their first squares, and their second squares are empty. -/
structure Has (T : Tm) (F : Board) : Prop where
  a : F T.a = some ⟨.white, T.ka⟩
  c : F T.c = some ⟨.black, T.kc⟩
  a' : F T.a' = none
  c' : F T.c' = none

def strip (T : Tm) (F : Board) : Board := setSq (setSq F T.a none) T.c none

/-- The set of contents of the squares of a tempo man is replaced by "empty". -/
def AT (A0 : Abs) (T : Tm) : Abs := fun s => if T.sq s then 1 else A0 s

def Az (A : Abs) (Z : List Sq) : Abs := fun s => if Z.contains s then 1 else A s

theorem put_strip {F : Board} (h : Has T F) (hne : T.a ≠ T.c) : put T (strip T F) false false = F := by
  funext s
  simp only [put, strip, setSq, Tm.w, Tm.b, Bool.false_eq_true, ite_false]
  by_cases h1 : s = T.c
  · subst h1; simp [h.c]
  · by_cases h2 : s = T.a
    · subst h2; simp [hne, h.a]
    · simp [h1, h2]

theorem strip_put {b : Board} (hf : Free T b) (hne : T.a ≠ T.c) :
    strip T (put T b false false) = b := by
  funext s
  simp only [put, strip, setSq, Tm.w, Tm.b, Bool.false_eq_true, ite_false]
  by_cases h1 : s = T.c
  · subst h1; simp [hf _ (show T.sq T.c = true by simp [Tm.sq])]
  · by_cases h2 : s = T.a
    · subst h2; simp [hf _ (show T.sq T.a = true by simp [Tm.sq])]
    · simp [h1, h2]

theorem Has.put {b : Board} (hf : Free T b) (hT : T.ok = true) : Has T (put T b false false) := by
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, -⟩ := T.facts hT
  have h1 := hf _ (show T.sq T.a' = true by simp [Tm.sq])
  have h2 := hf _ (show T.sq T.c' = true by simp [Tm.sq])
  constructor <;> simp [WonRegion.put, setSq, Tm.w, Tm.b, n3, n5, h1, h2, n1.symm, n2.symm, n4.symm]

theorem strip_mem {A0 : Abs} {F : Board} (hF : Mem A0 F) (h : Has T F) :
    Mem (AT A0 T) (strip T F) := by
  intro s
  simp only [AT, strip, setSq]
  by_cases h1 : s = T.c
  · subst h1; simp [Tm.sq, cod]
  · by_cases h2 : s = T.a
    · subst h2; simp [Tm.sq, cod]
    · by_cases h3 : s = T.a'
      · subst h3; simp [Tm.sq, h1, h2, h.a', cod]
      · by_cases h4 : s = T.c'
        · subst h4; simp [Tm.sq, h1, h2, h.c', cod]
        · simp [Tm.sq, h1, h2, h3, h4, hF s]

theorem RP_iff (hP : QC P) (hT : T.ok = true) {F : Board} (h : Has T F) (hk : KS T (strip T F))
    (hf : Free T (strip T F)) : RP P F ↔ R P T (strip T F) := by
  have hne := (T.facts hT).1.2.2.1
  constructor
  · intro hr
    have h1 := hr .white
    have h2 := hr .black
    rw [← put_strip h hne] at h1 h2
    refine R.of_two hP hT hk hf h1 ?_
    have g1 := flip_b hP hT hk hf h2
    have g2 := flip_w hP hT hk hf g1
    exact flip_b hP hT hk hf g2
  · intro hr t
    have := hr false false t
    rwa [put_strip h hne] at this

/-- The two boards occur together. -/
def Cf (P : Position → Prop) (F F' : Board) : Prop := RP P F ↔ RP P F'

theorem Cf.trans {F F' F'' : Board} (h : Cf P F F') (h' : Cf P F' F'') : Cf P F F'' := Iff.trans h h'
theorem Cf.symm {F F' : Board} (h : Cf P F F') : Cf P F' F := Iff.symm h
theorem Cf.rfl {F : Board} : Cf P F F := Iff.rfl

theorem Cf.of (hP : QC P) (hT : T.ok = true) {A : Abs} (hA : safeT T A = true) {F F' : Board}
    (h : Has T F) (h' : Has T F') (hm : Mem A (strip T F)) (hm' : Mem A (strip T F'))
    (hc : Cn P T (strip T F) (strip T F')) : Cf P F F' :=
  (RP_iff hP hT h (safeT_ks hA hm) (safeT_free hA hm)).trans (Iff.trans hc
    (RP_iff hP hT h' (safeT_ks hA hm') (safeT_free hA hm')).symm)

/-! ## The setting -/

/-- What may stand on each square, the region, the other squares that will be emptied, and the
possible tempo men. -/
structure Geo where
  A0 : Abs
  ns : List Node
  ex : List Sq

/-- The finite conditions for one choice of the tempo men. -/
def tmB (G : Geo) (T : Tm) : Bool :=
  T.ok && safeT T (AT G.A0 T) && (reg G.ns).all fun s => AT G.A0 T s == FULL && G.A0 s == FULL

structure Setting (G : Geo) (c m : Nat) : Prop where
  hN : okN G.ns = true
  hc : HW c m
  hm : c = m + 3
  h2 : 2 ≤ m
  h7 : c ≤ 7

theorem tm_env {G : Geo} (S : Setting G c m) (hP : QC P) (h : tmB G T = true) :
    Env P T (AT G.A0 T) c m := by
  simp only [tmB, Bool.and_eq_true] at h
  exact ⟨hP, h.1.1, h.1.2, S.hc, S.hm, S.h2⟩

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
  sp : ∃ o, o ∈ wins G.ns ∧ men F (cells o) ≤ c

theorem nodup_all : allSq.Nodup := List.nodup_finRange 64
theorem mem_all (s : Sq) : s ∈ allSq := by simp [allSq]

theorem strip_reg {G : Geo} (hT : tmB G T = true) (F : Board) {s : Sq} (hs : s ∈ reg G.ns) :
    strip T F s = F s := by
  have := (tm_full hT hs).2.2
  simp only [Tm.sq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
  simp [strip, setSq, this.1.1.1, this.1.2]

theorem strip_not {F : Board} {s : Sq} (h : T.sq s = false) : strip T F s = F s := by
  simp only [Tm.sq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  simp [strip, setSq, h.1.1.1, h.1.2]

theorem win_reg {ns : List Node} (hN : okN ns = true) {o : Nat} (ho : o ∈ wins ns) {s : Sq}
    (hs : s ∈ cells o) : s ∈ reg ns := ((okN_tree hN).wd o ho).sub s hs

theorem Adm.room {G : Geo} (S : Setting G c m) (hT : tmB G T = true) {F : Board}
    (h : Adm G c m T F) : Room (AT G.A0 T) c m G.ns (strip T F) := by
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
    have : men (strip T F) (cells o) = men F (cells o) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => strip_reg hT F (win_reg S.hN ho hs)
    omega

/-- The same men on the whole board. -/
def Tot (F F' : Board) : Prop := ∀ g, cg F' g allSq = cg F g allSq

theorem Tot.trans {F F' F'' : Board} (h : Tot F F') (h' : Tot F' F'') : Tot F F'' :=
  fun g => (h' g).trans (h g)

theorem Adm.of_tot {G : Geo} {F F' : Board} {T' : Tm} (h : Adm G c m T F) (ht : Tot F F')
    (hm : Mem G.A0 F') (hh : Has T' F') (hs : ∃ o, o ∈ wins G.ns ∧ men F' (cells o) ≤ c) :
    Adm G c m T' F' :=
  ⟨hm, hh, fun e => by rw [bis_cg, ht, ← bis_cg]; exact h.bis e,
    by rw [men_cg, ht, ← men_cg]; exact h.num, hs⟩

/-- A new arrangement of the region. -/
theorem lift {G : Geo} (S : Setting G c m) (hP : QC P) (hT : tmB G T = true) {F : Board}
    (h : Adm G c m T F) {b1 : Board} (r : Same (AT G.A0 T) (reg G.ns) (strip T F) b1)
    (hs : ∃ o, o ∈ wins G.ns ∧ men b1 (cells o) ≤ c) (hc : Cn P T (strip T F) b1) :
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
    have : men (put T b1 false false) (cells o) = men b1 (cells o) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => h2 s (win_reg S.hN ho hs)
    omega

theorem mv_sw {b : Board} {x y : Sq} {p : Piece} (hx : b x = some p) (hy : b y = none) :
    mv b x y p = sw b x y := by
  have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
  funext s
  simp only [mv, setSq, sw]
  by_cases h1 : s = y
  · subst h1; simp [Ne.symm hxy, hx]
  · by_cases h2 : s = x
    · subst h2; simp [h1, hy]
    · simp [h1, h2]

theorem strip_sw {F : Board} {x y : Sq} (hx : T.sq x = false) (hy : T.sq y = false) :
    strip T (sw F x y) = sw (strip T F) x y := by
  have := @strip_not T F
  simp only [Tm.sq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx hy
  funext s
  simp only [strip, setSq, sw]
  by_cases h1 : s = x
  · subst h1; simp [hx.1.1.1, hx.1.2, Ne.symm hx.1.1.1, Ne.symm hx.1.2, hy.1.1.1, hy.1.2]
  · by_cases h2 : s = y
    · subst h2; simp [h1, hx.1.1.1, hx.1.2, hy.1.1.1, hy.1.2]
    · simp [h1, h2]

theorem Has.sw {F : Board} (h : Has T F) {x y : Sq} (hx : T.sq x = false) (hy : T.sq y = false) :
    Has T (sw F x y) := by
  simp only [Tm.sq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx hy
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := hx
  obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := hy
  exact ⟨by rw [sw_off x1.symm y1.symm]; exact h.a, by rw [sw_off x3.symm y3.symm]; exact h.c,
    by rw [sw_off x2.symm y2.symm]; exact h.a', by rw [sw_off x4.symm y4.symm]; exact h.c'⟩

theorem Tot.sw {F : Board} {x y : Sq} (h : swOK F x y) : Tot F (sw F x y) := fun g =>
  cg_sw h g nodup_all (mem_all x) (mem_all y)

/-! ## A man outside the region goes into it -/

/-- A path, the window where it ends, and the squares of the region that have to be empty. -/
structure Out where
  path : List Sq
  v : Nat
  Z : List Sq

/-- The man with the number `j`. -/
def pce : Nat → Piece
  | 1 => ⟨.white, .pawn⟩ | 2 => ⟨.white, .knight⟩ | 3 => ⟨.white, .bishop⟩ | 4 => ⟨.white, .rook⟩
  | 5 => ⟨.white, .queen⟩ | 6 => ⟨.white, .king⟩ | 7 => ⟨.black, .pawn⟩ | 8 => ⟨.black, .knight⟩
  | 9 => ⟨.black, .bishop⟩ | 10 => ⟨.black, .rook⟩ | 11 => ⟨.black, .queen⟩ | _ => ⟨.black, .king⟩

theorem pce_cod (p : Piece) : pce (cod (some p)) = p := by
  obtain ⟨c, k⟩ := p; cases c <;> cases k <;> rfl

def zB (ns : List Node) (v : Nat) (Z : List Sq) : Bool :=
  (wins ns).contains v && decide Z.Nodup && Z.all (cells v).contains &&
  [true, false].all fun e => decide (Z.countP (fun s => dk s == e) ≤ 2)

theorem zB_sound {ns : List Node} {v : Nat} {Z : List Sq} (h : zB ns v Z = true) :
    v ∈ wins ns ∧ Z.Nodup ∧ (∀ s, s ∈ Z → s ∈ cells v) ∧
      ∀ e, Z.countP (fun s => dk s == e) ≤ 2 := by
  simp only [zB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun e => h.2 e (by cases e <;> simp)⟩

/-- The man `p` on `e` can go into the region if the squares `Em` are empty. -/
def outB (G : Geo) (T : Tm) (Em : List Sq) (e : Sq) (p : Piece) (o : Out) : Bool :=
  zB G.ns o.v o.Z && o.Z.contains (lastD e o.path) &&
  (!isB (some p) || dk e == dk (lastD e o.path)) &&
  goB T (Az (AT G.A0 T) (e :: (Em ++ o.Z))) p e o.path

theorem Az_mem {A : Abs} {b : Board} (h : Mem A b) {Z : List Sq} (hZ : ∀ s, s ∈ Z → b s = none) :
    Mem (Az A Z) b := by
  intro s
  simp only [Az]; split
  · rename_i h1
    rw [hZ s (by simpa using h1)]; decide
  · exact h s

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
  · have h5 : men (sw F1 e z) (cells o.v) ≤ (cells o.v).countP (fun s => (F1 s).isSome) + 1 := by
      refine countP_but_one (q := z) (nodup_cells ((okN_tree S.hN).wd _ hv).org) fun t ht htz hbt => ?_
      have : t ≠ e := by rintro rfl; exact he (win_reg S.hN hv ht)
      rw [sw_off this htz] at hbt; exact hbt
    have h6 : men F1 (cells o.v) = men b1 (cells o.v) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => on1 s (win_reg S.hN hv hs)
    have h7 : (cells o.v).countP (fun s => (F1 s).isSome) = men F1 (cells o.v) := rfl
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

end Chess.WonRegion
