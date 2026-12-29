import ChessSolve.Won.Region.RegProm

/-!
# From an opening to a family

The boards after the promotions belong to the family, so all boards of the family with the same
men occur.
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {T : Tm} {c m : Nat}

theorem strip_cg {F : Board} (h : Has T F) (hne : T.a ≠ T.c) (g : Nat → Bool) (h0 : g 0 = false) :
    cg F g allSq = cg (strip T F) g allSq + (if g (pc .white T.ka + (if isB (some ⟨.white, T.ka⟩) && !dk T.a then 16 else 0)) then 1 else 0) +
      (if g (pc .black T.kc + (if isB (some ⟨.black, T.kc⟩) && !dk T.c then 16 else 0)) then 1 else 0) := by
  have e0 : ∀ s, ccod none s = 0 := fun s => by simp [ccod, cod, isB]
  have one : ∀ (F : Board) (x : Sq) (p : Piece), F x = some p →
      cg F g allSq = cg (setSq F x none) g allSq + (if g (ccod (some p) x) then 1 else 0) := by
    intro F x p hx
    split
    · rename_i h
      refine countP_new nodup_all (mem_all x) ?_ ?_ ?_
      · simp [setSq, e0, h0]
      · rw [hx]; exact h
      · intro t _ ht; simp [setSq, ht]
    · rename_i h
      rw [Nat.add_zero]
      apply List.countP_congr
      intro t _
      by_cases ht : t = x
      · subst ht; simp [setSq, hx, e0, h0, h]
      · simp [setSq, ht]
  have h1 := one F T.a _ h.a
  have h2 := one (setSq F T.a none) T.c ⟨.black, T.kc⟩ (by simp [setSq, Ne.symm hne, h.c])
  rw [h1, h2]
  exact Nat.add_right_comm _ _ _

/-- No pawns. -/
def NoP (F : Board) : Prop := ∀ s, ccod (F s) s ≠ 1 ∧ ccod (F s) s ≠ 7

theorem nop_of {A : Abs} {F : Board} (h : Mem A F)
    (hA : (allSq.all fun s => !(A s).testBit 1 && !(A s).testBit 7) = true) : NoP F := by
  intro s
  have h1 := List.all_eq_true.mp hA s (mem_all s)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have h2 := h s
  constructor
  · intro e
    have : F s = some ⟨.white, .pawn⟩ := ccod_inj (s := s) (e.trans (by simp [ccod, cod, isB]))
    rw [this] at h2
    rw [show cod (some ⟨.white, .pawn⟩) = 1 from rfl, h1.1] at h2; cases h2
  · intro e
    have : F s = some ⟨.black, .pawn⟩ := ccod_inj (s := s) (e.trans (by simp [ccod, cod, isB]))
    rw [this] at h2
    rw [show cod (some ⟨.black, .pawn⟩) = 7 from rfl, h1.2] at h2; cases h2

/-- It is enough to compare men that are no pawns. -/
theorem tot_of {F F' : Board} (h : NoP F) (h' : NoP F')
    (hg : ∀ g : Nat → Bool, g 0 = false → g 1 = false → g 7 = false → cg F' g allSq = cg F g allSq) :
    Tot F F' := by
  have k1 : ∀ g : Nat → Bool, g 0 = false → cg F' g allSq = cg F g allSq := by
    intro g h0
    have e : ∀ F, NoP F → cg F g allSq = cg F (fun j => g j && j != 1 && j != 7) allSq := by
      intro F h
      apply List.countP_congr
      intro s _
      have := h s
      simp [this.1, this.2]
    rw [e F h, e F' h']
    exact hg _ (by simp [h0]) (by simp) (by simp)
  intro g
  cases h0 : g 0 with
  | false => exact k1 g h0
  | true =>
    have e : ∀ F, cg F g allSq + cg F (fun j => !g j) allSq = allSq.length := by
      intro F
      have := len_split (l := allSq) fun s => g (ccod (F s) s)
      rw [this, cg, cg, List.countP_eq_length_filter, List.countP_eq_length_filter]
    have h1 := e F
    have h2 := e F'
    have h3 := k1 (fun j => !g j) (by simp [h0])
    omega

/-- The number of squares of a window that may be occupied. -/
noncomputable def cntN (N : Nat) (o : Nat) : Nat := (cells o).countP fun s => !Nat.beq (fldN N s.val) 1

theorem cntN_men {N : Nat} {b : Board} (h : Mem (ofN N) b) (o : Nat) : men b (cells o) ≤ cntN N o := by
  refine List.countP_mono_left fun s _ hs => ?_
  cases h1 : Nat.beq (fldN N s.val) 1 with
  | false => rfl
  | true =>
    have : b s = none := h.none (Nat.eq_of_beq_eq_true h1)
    rw [this] at hs; cases hs

/-- An opening for a frame. -/
structure Opn (P : Position → Prop) (f : Frame) (c : Nat) (K : Ks) (N0 N9 : Nat) (ps : List Pro)
    (F0 : Board) (codes : List Nat) (i j : Bool) : Prop where
  has : Has (f.tm i .rook j .rook) F0
  kn : Kn P (f.tm i .rook j .rook) N0 (strip (f.tm i .rook j .rook) F0)
  codes : (allSq.map fun s => ccod (F0 s) s) = codes
  pros : prosOK K (f.tm i .rook j .rook) N0 ps = true
  last : lastN N0 ps = N9
  mask : (allSq.all fun s => (Nat.beq (Nat.land (fldN N9 s.val) (f.G.A0 s)) (fldN N9 s.val)) ||
    (f.tm i .rook j .rook).sq s) = true
  tmask : ((f.G.A0 (f.tm i .rook j .rook).a).testBit 4 && (f.G.A0 (f.tm i .rook j .rook).c).testBit 10 &&
    (f.G.A0 (f.tm i .rook j .rook).a').testBit 0 && (f.G.A0 (f.tm i .rook j .rook).c').testBit 0) = true
  nop : (allSq.all fun s => !(f.G.A0 s).testBit 1 && !(f.G.A0 s).testBit 7) = true
  sp : ((wins f.G.ns).any fun o => decide (cntN N9 o ≤ c) &&
    (cells o).all fun s => !(f.tm i .rook j .rook).sq s) = true

/-- **All boards of the family with the men of the opening occur.** -/
theorem Opn.reach {f : Frame} {t : Tabs} (S : Setting f.G c m) (hP : QC P) (hf : f.Ok t) {K : Ks}
    {N0 N9 : Nat} {ps : List Pro} {F0 : Board} {codes : List Nat} {i j : Bool}
    (O : Opn P f c K N0 N9 ps F0 codes i j) {i' j' : Bool} {kw kb : Kind}
    (hkw : kw = .rook ∨ kw = .queen) (hkb : kb = .rook ∨ kb = .queen) {F : Board}
    (h : Adm f.G c m (f.tm i' kw j' kb) F) (hM : Mat f F) {ks : List Kind}
    (hl : ks.length = ps.length) (hk : ∀ k, k ∈ ks → okK k = true)
    (hc : ∀ g : Nat → Bool, g 0 = false → g 1 = false → g 7 = false →
      cg F g allSq = codes.countP g + (newC ps ks).countP g) : RP P F := by
  have hT := hf.ckT i .rook (.inl rfl) j .rook (.inl rfl)
  simp only [Frame.ckT, Bool.and_eq_true] at hT
  have hT := hT.1.1.1.1.1
  have E := tm_env S hP hT
  have hne := (Tm.facts E.hT).1.2.2.1
  obtain ⟨b9, h9, c9⟩ := WonRegion.pros hP E.hT O.pros hl hk O.kn
  rw [O.last] at h9
  have hh := Has.put h9.free E.hT
  have hst := strip_put h9.free hne
  generalize hF9 : put (f.tm i .rook j .rook) b9 false false = F9 at hh hst
  have hoff : ∀ s, (f.tm i .rook j .rook).sq s = false → F9 s = b9 s := by
    intro s hs; rw [← strip_not (F := F9) hs, hst]
  have hmem : Mem f.G.A0 F9 := by
    intro s
    cases hs : (f.tm i .rook j .rook).sq s with
    | true =>
      have := O.tmask
      simp only [Bool.and_eq_true] at this
      simp only [Tm.sq, Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with ((hs | hs) | hs) | hs <;> rw [hs]
      · rw [hh.a]; exact this.1.1.1
      · rw [hh.a']; exact this.1.2
      · rw [hh.c]; exact this.1.1.2
      · rw [hh.c']; exact this.2
    | false =>
      have h1 := List.all_eq_true.mp O.mask s (mem_all s)
      rw [hs, Bool.or_false] at h1
      have h1 : fldN N9 s.val &&& f.G.A0 s = fldN N9 s.val := Nat.eq_of_beq_eq_true h1
      rw [hoff s hs]
      have h2 := h9.mem s
      have h2 : (fldN N9 s.val).testBit (cod (b9 s)) = true := h2
      rw [← h1, Nat.testBit_and, Bool.and_eq_true] at h2
      exact h2.2
  have htot : Tot F F9 := by
    refine tot_of (nop_of h.mem O.nop) (nop_of hmem O.nop) fun g h0 h1 h7 => ?_
    have e1 := strip_cg hh hne g h0
    have e2 := strip_cg O.has hne g h0
    have e3 := c9 g h0 h1 h7
    have e4 : cg F0 g allSq = codes.countP g := by
      rw [← O.codes, List.countP_map]; rfl
    rw [hst] at e1
    rw [hc g h0 h1 h7, ← e4]
    omega
  have hsp : ∃ o, o ∈ wins f.G.ns ∧ men F9 (cells o) ≤ c := by
    have := O.sp
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at this
    obtain ⟨o, ho, h1, h2⟩ := this
    refine ⟨o, ho, ?_⟩
    have e : men F9 (cells o) = men b9 (cells o) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => hoff s (h2 s hs)
    have := cntN_men h9.mem o
    omega
  have hA9 := h.of_tot htot hmem hh hsp
  have hr : RP P F9 := (RP_iff hP E.hT hh (by rw [hst]; exact h9.ks) (by rw [hst]; exact h9.free)).mpr
    (by rw [hst]; exact h9.r)
  exact (family S hP hf hkw hkb (.inl rfl) (.inl rfl) h hA9 hM htot).mpr hr

end Chess.WonRegion
