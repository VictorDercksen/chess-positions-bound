import ChessBound.WalFast
import ChessBound.WalH
import ChessBound.RegImg

/-!
# Classes with pawns as walls
-/

namespace Chess.RegW
open Chess.Low Chess.Reg

variable {P : Position → Prop} {c m : Nat}

/-- A pawn stands only on squares with a fixed pawn. -/
def pch (A : Abs) : Bool := allSq.all fun s =>
  (Nat.beq (A s) 2 || !(A s).testBit 1) && (Nat.beq (A s) 128 || !(A s).testBit 7)

theorem pawn_ccod {A : Abs} {F : Board} (h : Mem A F) (hA : pch A = true) (s : Sq) :
    (ccod (F s) s = 1 ↔ A s = 2) ∧ (ccod (F s) s = 7 ↔ A s = 128) := by
  have h1 := List.all_eq_true.mp hA s (mem_all s)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
  have h2 := h s
  have p1 : ∀ s, ccod (some ⟨.white, .pawn⟩) s = 1 := fun s => by simp [ccod, cod, isB]
  have p7 : ∀ s, ccod (some ⟨.black, .pawn⟩) s = 7 := fun s => by simp [ccod, cod, isB]
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
  · have e1 : F s = some ⟨.white, .pawn⟩ := ccod_inj (s := s) (e.trans (p1 s).symm)
    rw [e1] at h2
    rcases h1.1 with h3 | h3
    · exact Nat.eq_of_beq_eq_true h3
    · rw [show cod (some ⟨.white, .pawn⟩) = 1 from rfl, h3] at h2; cases h2
  · rw [mask_eq (p := ⟨.white, .pawn⟩) h (e.trans rfl)]; exact p1 s
  · have e1 : F s = some ⟨.black, .pawn⟩ := ccod_inj (s := s) (e.trans (p7 s).symm)
    rw [e1] at h2
    rcases h1.2 with h3 | h3
    · exact Nat.eq_of_beq_eq_true h3
    · rw [show cod (some ⟨.black, .pawn⟩) = 7 from rfl, h3] at h2; cases h2
  · rw [mask_eq (p := ⟨.black, .pawn⟩) h (e.trans rfl)]; exact p7 s

/-- It is enough to compare men that are no pawns. -/
theorem tot_ofW {A : Abs} {F F' : Board} (h : Mem A F) (h' : Mem A F') (hA : pch A = true)
    (hg : ∀ g : Nat → Bool, g 0 = false → g 1 = false → g 7 = false → cg F' g allSq = cg F g allSq) :
    Tot F F' := by
  have e0 : ∀ (F : Board), Mem A F → ∀ g : Nat → Bool, g 0 = false → cg F g allSq =
      cg F (fun j => g j && j != 1 && j != 7) allSq +
        allSq.countP (fun s => (g 1 && A s == 2) || (g 7 && A s == 128)) := by
    intro F hF g h0
    refine countP_disj (fun s => ?_) (fun s h1 h2 => ?_) allSq
    · have p := pawn_ccod hF hA s
      by_cases h1 : ccod (F s) s = 1
      · have := p.1.mp h1; simp [h1, this]
      · by_cases h7 : ccod (F s) s = 7
        · have := p.2.mp h7; simp [h7, this]
        · have n1 : A s ≠ 2 := fun e => h1 (p.1.mpr e)
          have n7 : A s ≠ 128 := fun e => h7 (p.2.mpr e)
          have b1 : (ccod (F s) s != 1) = true := bne_iff_ne.mpr h1
          have b7 : (ccod (F s) s != 7) = true := bne_iff_ne.mpr h7
          have c1 : (A s == 2) = false := beq_eq_false_iff_ne.mpr n1
          have c7 : (A s == 128) = false := beq_eq_false_iff_ne.mpr n7
          show _ = ((g (ccod (F s) s) && ccod (F s) s != 1 && ccod (F s) s != 7) || _)
          rw [b1, b7, c1, c7]; simp
    · have p := pawn_ccod hF hA s
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h1 h2
      rcases h2 with h2 | h2
      · exact h1.1.2 (p.1.mpr h2.2)
      · exact h1.2 (p.2.mpr h2.2)
  have k1 : ∀ g : Nat → Bool, g 0 = false → cg F' g allSq = cg F g allSq := by
    intro g h0
    rw [e0 F h g h0, e0 F' h' g h0, hg _ (by simp [h0]) (by simp) (by simp)]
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

/-- The number of squares of a window that may be occupied, without the walls. -/
noncomputable def cntW (wl : Sq → Bool) (N : Nat) (o : Nat) : Nat := (cw wl o).countP fun s => !Nat.beq (fldN N s.val) 1

/-- The number of pawns. -/
def npw (A : Abs) : Nat := allSq.countP fun s => A s == 2 || A s == 128

/-- An opening for a frame: a position of a short game and a program. -/
structure Opn (P : Position → Prop) (f : Frame) (c : Nat) (ps : List Pro) (codes : List Nat) (T0 : Tm) (b0 : Board)
    (N0 N9 : Nat) (i j : Bool) : Prop where
  ok0 : T0.ok = true
  kn : Kn P T0 N0 b0
  codes : (allSq.map fun s => ccod (put T0 b0 false false s) s) = codes
  rel : Rel P T0 N0 (f.tm i .rook j .rook) N9 ps
  mask : (allSq.all fun s => (Nat.beq (Nat.land (fldN N9 s.val) (f.G.A0 s)) (fldN N9 s.val)) ||
    (f.tm i .rook j .rook).sq s) = true
  tmask : ((f.G.A0 (f.tm i .rook j .rook).a).testBit 4 && (f.G.A0 (f.tm i .rook j .rook).c).testBit 10 &&
    (f.G.A0 (f.tm i .rook j .rook).a').testBit 0 && (f.G.A0 (f.tm i .rook j .rook).c').testBit 0) = true
  pch : pch f.G.A0 = true
  sp : ((wins f.G.ns).any fun o => decide (cntW (wlG f.G) N9 o ≤ cap (wlG f.G) c o) &&
    (cw (wlG f.G) o).all fun s => !(f.tm i .rook j .rook).sq s) = true

/-- All boards of the family with the men of the opening occur. -/
theorem Opn.reach {f : Frame} {t : Tabs} (S : Setting f.G c m) (hP : QC P) (hf : FOk f t)
    {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opn P f c ps codes T0 b0 N0 N9 i j) {i' j' : Bool} {kw kb : Kind}
    (hkw : kw = .rook ∨ kw = .queen) (hkb : kb = .rook ∨ kb = .queen) {F : Board}
    (h : Adm f.G c m (f.tm i' kw j' kb) F) (hM : Mat f F) {ks : List Kind}
    (hl : ks.length = ps.length) (hk : ∀ k, k ∈ ks → okK k = true)
    (hc : ∀ g : Nat → Bool, g 0 = false → g 1 = false → g 7 = false →
      cg F g allSq = codes.countP g + (newC ps ks).countP g) : RP P F := by
  have hT := hf.ckT i .rook (.inl rfl) j .rook (.inl rfl)
  simp only [ckT, Bool.and_eq_true] at hT
  have hT := hT.1.1.1.1.1
  have E := tm_env S hP hT
  have hne := (Tm.facts E.hT).1.2.2.1
  obtain ⟨-, b9, h9, c9⟩ := O.rel b0 O.ok0 O.kn ks hl hk
  have hh := Has.put h9.free E.hT
  have hst := strip_put h9.free hne
  generalize hF9 : put (f.tm i .rook j .rook) b9 false false = F9 at hh hst c9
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
    refine tot_ofW h.mem hmem O.pch fun g h0 h1 h7 => ?_
    have e4 : cg (put T0 b0 false false) g allSq = codes.countP g := by
      rw [← O.codes, List.countP_map]; rfl
    rw [hc g h0 h1 h7, ← e4]
    exact c9 g h0 h1 h7
  have hsp : ∃ o, o ∈ wins f.G.ns ∧ men F9 (cw (wlG f.G) o) ≤ cap (wlG f.G) c o := by
    have := O.sp
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at this
    obtain ⟨o, ho, h1, h2⟩ := this
    refine ⟨o, ho, Nat.le_trans ?_ h1⟩
    refine List.countP_mono_left fun s hs h3 => ?_
    cases h4 : Nat.beq (fldN N9 s.val) 1 with
    | false => rfl
    | true =>
      have : b9 s = none := h9.mem.none (Nat.eq_of_beq_eq_true h4)
      rw [hoff s (h2 s hs), this] at h3; cases h3
  have hA9 := h.of_tot htot hmem hh hsp
  have hr : RP P F9 := (RP_iff hP E.hT hh (by rw [hst]; exact h9.ks) (by rw [hst]; exact h9.free)).mpr
    (by rw [hst]; exact h9.r)
  exact (family S hP hf hkw hkb (.inl rfl) (.inl rfl) h hA9 hM htot).mpr hr

structure COk (C : Cls) (c m : Nat) (o1 o2 : Nat) : Prop where
  prm : (C.pm.prs.all fun p => Nat.ble (p.1 + p.2) m && Nat.ble 1 p.1 && Nat.ble 1 p.2) = true
  num : C.pm.NW + C.pm.NB + 2 + npw C.f.G.A0 + 17 ≤ (reg C.f.G.ns).length + c
  win : o1 ∈ wins C.f.G.ns ∧ o2 ∈ wins C.f.G.ns ∧ (cw (wlG C.f.G) o1 ++ cw (wlG C.f.G) o2).Perm C.W ∧
    C.pm.U ≤ cap (wlG C.f.G) c o1 + cap (wlG C.f.G) c o2 + 1
  kin : (allSq.all fun s => s == C.f.wk || s == C.f.bk || Nat.beq (Nat.land (C.f.G.A0 s) 4290) 0 ||
    C.f.G.A0 s == 2 || C.f.G.A0 s == 128) = true
  pch : pch C.f.G.A0 = true
  kne : C.f.wk ≠ C.f.bk
  mat : 4 ≤ C.pm.d.tw ∧ 2 ≤ C.pm.d.rw ∧ 4 ≤ C.pm.d.tb ∧ 2 ≤ C.pm.d.rb

/-- The members of the class occur. -/
theorem reach {C : Cls} {o1 o2 : Nat} (hF : COk C c m o1 o2) {t : Tabs} (S : Setting C.f.G c m) (hP : QC P)
    (hf : FOk C.f t) {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opn P C.f c ps codes T0 b0 N0 N9 i j) (hA : Asg C.pm ps codes) {b : Board} (hin : C.In b) : RP P b := by
  obtain ⟨hm, hw, hb, p1, p2, w1, w2, hk, hu⟩ := hin
  obtain ⟨i', kw, hkw, a1, a2⟩ := hw
  obtain ⟨j', kb, hkb, a3, a4⟩ := hb
  have hH : Has (C.f.tm i' kw j' kb) b := ⟨a1, a3, a2, a4⟩
  -- bishops
  have prm := List.all_eq_true.mp hF.prm
  have q1 := prm _ p1
  have q2 := prm _ p2
  simp only [Bool.and_eq_true, Nat.ble_eq] at q1 q2
  have hbis : ∀ e, bis b e allSq ≤ m := by
    intro e
    rw [bis_cg]
    cases e
    · rw [cg_add (g1 := fun x => x == 19) (g2 := fun x => x == 25) (fun x => by simp [gBis])
        (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
      exact q2.1.1
    · rw [cg_add (g1 := fun x => x == 3) (g2 := fun x => x == 9) (fun x => by simp [gBis])
        (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
      exact q1.1.1
  -- kings
  have hck := hf.ck
  simp only [ck, Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, kw1⟩, kb1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hck
  have kin := List.all_eq_true.mp hF.kin
  have noK : ∀ s, s ≠ C.f.wk → s ≠ C.f.bk → ∀ x ∈ [6, 12], (C.f.G.A0 s).testBit x = false := by
    intro s h1 h2 x hx
    have := kin s (mem_all s)
    simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, false_or] at this
    have h26 : ∀ x ∈ [6, 12], (2 : Nat).testBit x = false ∧ (128 : Nat).testBit x = false := by decide
    rcases this with (this | this) | this
    rotate_left
    · rw [this]; exact (h26 x hx).1
    · rw [this]; exact (h26 x hx).2
    have h3 : C.f.G.A0 s &&& 4290 = 0 := Nat.eq_of_beq_eq_true this
    have h4 := congrArg (fun n => n.testBit x) h3
    have h5 : ∀ x ∈ [6, 12], (4290 : Nat).testBit x = true := by decide
    simpa [Nat.testBit_and, h5 x hx] using h4
  have n6 : cg b (fun x => x == 6) allSq = 1 := by
    refine king_one hm (k := C.f.wk) (p := ⟨.white, .king⟩) kw1 rfl rfl fun s hs => ?_
    by_cases h : s = C.f.bk
    · rw [h, kb1]; decide
    · exact noK s hs h 6 (by simp)
  have n12 : cg b (fun x => x == 12) allSq = 1 := by
    refine king_one hm (k := C.f.bk) (p := ⟨.black, .king⟩) kb1 rfl rfl fun s hs => ?_
    by_cases h : s = C.f.wk
    · rw [h, kw1]; decide
    · exact noK s h hs 12 (by simp)
  have pc := pawn_ccod hm hF.pch
  have npc : cg b (fun x => x == 1 || x == 7) allSq = npw C.f.G.A0 := by
    apply List.countP_congr
    intro s _
    have := pc s
    simp only [Bool.or_eq_true, beq_iff_eq, this.1, this.2]
  have hmen : men b allSq = C.pm.NW + C.pm.NB + 2 + npw C.f.G.A0 := by
    have e : men b allSq = cg b (fun x => ((gWn x || gBn x) || (x == 6 || x == 12)) || (x == 1 || x == 7)) allSq := by
      rw [men_cg]
      apply List.countP_congr
      intro s _
      have h2 := ccod_V (b s) s
      generalize ccod (b s) s = x at h2
      have : ∀ x ∈ V12, gMan x = true ∧ ((gWn x || gBn x) || (x == 6 || x == 12)) = true := by decide
      rcases h2 with h2 | rfl | rfl | rfl
      · simp [(this x h2).1, (this x h2).2]
      all_goals decide
    have dis : ∀ x, gWn x = true → gBn x = true → False := by
      intro x h1 h2
      simp only [gWn, gBn, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega
    rw [e, cg_add (g1 := fun x => (gWn x || gBn x) || (x == 6 || x == 12)) (g2 := fun x => x == 1 || x == 7) (fun x => rfl)
      (fun x h1 h2 => by simp only [gWn, gBn, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega), npc, cg_add (fun x => rfl) (fun x h1 h2 => by
      simp only [gWn, gBn, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega), cg_add (fun x => rfl) dis,
      cg_add (g1 := fun x => x == 6) (g2 := fun x => x == 12) (fun x => rfl)
        (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega), w1, w2, n6, n12]
  -- a window with few men
  have hsp : ∃ o, o ∈ wins C.f.G.ns ∧ men b (cw (wlG C.f.G) o) ≤ cap (wlG C.f.G) c o := by
    obtain ⟨h1, h2, h3, h4⟩ := hF.win
    have h5 : men b (cw (wlG C.f.G) o1) + men b (cw (wlG C.f.G) o2) = men b C.W := by
      have := h3.countP_eq fun s => (b s).isSome
      rwa [List.countP_append] at this
    by_cases h6 : men b (cw (wlG C.f.G) o1) ≤ cap (wlG C.f.G) c o1
    · exact ⟨o1, h1, h6⟩
    · exact ⟨o2, h2, by omega⟩
  have hAdm : Adm C.f.G c m (C.f.tm i' kw j' kb) b := ⟨hm, hH, hbis, by rw [hmen]; exact hF.num, hsp⟩
  have mat := hF.mat
  have hMat : Mat C.f b := by
    refine ⟨fun co => ?_, fun co => ?_, ?_, ?_⟩
    · cases co
      · show 4 ≤ cg b (fun x => x == 4 || x == 5) allSq
        rw [cg_add (g1 := fun x => x == 4) (g2 := fun x => x == 5) (fun x => rfl)
          (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
        have h1 := hk.tw; have h2 := mat.1; omega
      · show 4 ≤ cg b (fun x => x == 10 || x == 11) allSq
        rw [cg_add (g1 := fun x => x == 10) (g2 := fun x => x == 11) (fun x => rfl)
          (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
        have h1 := hk.tb; have h2 := mat.2.2.1; omega
    · cases co
      · exact Nat.le_trans mat.2.1 hk.rw
      · exact Nat.le_trans mat.2.2.2 hk.rb
    · cases dk C.f.wd
      · exact q2.1.2
      · exact q1.1.2
    · cases dk C.f.bd
      · exact q2.2
      · exact q1.2
  -- the kinds of the new men
  have side : ∀ (ps : List Pro) (col : Nat) (prs : List Nat) (N q0 r0 n0 D L q r n : Nat),
      (∃ cs, asOK ps codes cs col prs N q0 r0 n0 = true) → D ∈ prs → L ∈ prs → D + L + q + r + n = N →
      q0 ≤ q → r0 ≤ r → n0 ≤ n → ∃ ks : List Kind, ks.length = ps.length ∧ (∀ k, k ∈ ks → okK k = true) ∧
        codes.countP (· == col + 1) + (newC ps ks).countP (· == col + 1) = n ∧
        codes.countP (· == col + 2) + (newC ps ks).countP (· == col + 2) = D ∧
        codes.countP (· == col + 18) + (newC ps ks).countP (· == col + 18) = L ∧
        codes.countP (· == col + 3) + (newC ps ks).countP (· == col + 3) = r ∧
        codes.countP (· == col + 4) + (newC ps ks).countP (· == col + 4) = q ∧
        ∀ x, x ∈ newC ps ks → x ∈ [col + 1, col + 2, col + 3, col + 4, col + 18] := by
    rintro ps col prs N q0 r0 n0 D L q r n ⟨cs, h⟩ hD hL hs h1 h2 h3
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h D hD) L hL) q
      (List.mem_range.mpr (by omega))) r (List.mem_range.mpr (by omega))
    have hn : N - (D + L + q + r) = n := by omega
    simp only [hn, Nat.ble_eq.mpr (show D + L + q + r ≤ N by omega), Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2,
      Nat.ble_eq.mpr h3, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at h4
    obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := h4
    exact ⟨_, k1, k2, k3, k4, k5, k6, k7, fun x hx => by simpa using k8 x hx⟩
  have sumW : cg b (fun x => x == 3) allSq + cg b (fun x => x == 19) allSq + cg b (fun x => x == 5) allSq +
      cg b (fun x => x == 4) allSq + cg b (fun x => x == 2) allSq = C.pm.NW := by
    rw [← w1, cg_add (g := gWn) (g1 := fun x => ((x == 3 || x == 19) || x == 5) || x == 4) (g2 := fun x => x == 2)
      (fun x => by simp only [gWn]; cases x == 2 <;> cases x == 3 <;> cases x == 4 <;> cases x == 5 <;> cases x == 19 <;> rfl)
      (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
  have sumB : cg b (fun x => x == 9) allSq + cg b (fun x => x == 25) allSq + cg b (fun x => x == 11) allSq +
      cg b (fun x => x == 10) allSq + cg b (fun x => x == 8) allSq = C.pm.NB := by
    rw [← w2, cg_add (g := gBn) (g1 := fun x => ((x == 9 || x == 25) || x == 11) || x == 10) (g2 := fun x => x == 8)
      (fun x => by simp only [gBn]; cases x == 8 <;> cases x == 9 <;> cases x == 10 <;> cases x == 11 <;> cases x == 25 <;> rfl)
      (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
  obtain ⟨kW, l1, l2, l3, l4, l5, l6, l7, l8⟩ := side (pW ps) 1 _ _ _ _ _ _ _ _ _ _ hA.asw
    (List.mem_map.mpr ⟨_, p1, rfl⟩) (List.mem_map.mpr ⟨_, p2, rfl⟩) sumW hk.qw hk.rw hk.nw
  obtain ⟨kB, r1, r2, r3, r4, r5, r6, r7, r8⟩ := side (pB ps) 7 _ _ _ _ _ _ _ _ _ _ hA.asb
    (List.mem_map.mpr ⟨_, p1, rfl⟩) (List.mem_map.mpr ⟨_, p2, rfl⟩) sumB hk.qb hk.rb hk.nb
  obtain ⟨ks, u1, u2, u3⟩ := merge ps kW kB l1 r1 l2 r2
  refine O.reach S hP hf hkw hkb hAdm hMat u1 u2 ?_
  · intro g h0 h1 h7
    rw [u3 g, ← List.countP_append, ← List.countP_append]
    refine cg_eq_of ?_ ?_ g h0 h1 h7
    · rw [List.all_append, hA.cod, List.all_append, Bool.true_and, Bool.and_eq_true]
      constructor
      · rw [List.all_eq_true]; intro x hx
        have h := l8 x hx
        have : ∀ x ∈ [1 + 1, 1 + 2, 1 + 3, 1 + 4, 1 + 18], (V12.contains x || x == 0 || x == 1 || x == 7) = true := by decide
        exact this x h
      · rw [List.all_eq_true]; intro x hx
        have h := r8 x hx
        have : ∀ x ∈ [7 + 1, 7 + 2, 7 + 3, 7 + 4, 7 + 18], (V12.contains x || x == 0 || x == 1 || x == 7) = true := by decide
        exact this x h
    · have zw : ∀ j, j ∉ [2, 3, 4, 5, 19] → (newC (pW ps) kW).countP (· == j) = 0 := by
        intro j hj; rw [List.countP_eq_zero]
        intro x hx h; exact hj (by rw [← beq_iff_eq.mp h]; exact l8 x hx)
      have zb : ∀ j, j ∉ [8, 9, 10, 11, 25] → (newC (pB ps) kB).countP (· == j) = 0 := by
        intro j hj; rw [List.countP_eq_zero]
        intro x hx h; exact hj (by rw [← beq_iff_eq.mp h]; exact r8 x hx)
      intro j hj
      rw [List.countP_append, List.countP_append]
      simp only [V12, List.mem_cons, List.not_mem_nil, or_false] at hj
      simp only [Nat.reduceAdd] at l3 l4 l5 l6 l7 r3 r4 r5 r6 r7
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [zb 2 (by decide), ← l3]; omega
      · rw [zb 3 (by decide), ← l4]; omega
      · rw [zb 4 (by decide), ← l6]; omega
      · rw [zb 5 (by decide), ← l7]; omega
      · rw [zw 6 (by decide), zb 6 (by decide), hA.cok.1, n6]
      · rw [zw 8 (by decide), ← r3]; omega
      · rw [zw 9 (by decide), ← r4]; omega
      · rw [zw 10 (by decide), ← r6]; omega
      · rw [zw 11 (by decide), ← r7]; omega
      · rw [zw 12 (by decide), zb 12 (by decide), hA.cok.2, n12]
      · rw [zb 19 (by decide), ← l5]; omega
      · rw [zw 25 (by decide), ← r5]; omega

/-- The data for the count. -/
structure CntK (z : Sz) (C : Cls) (its : List (List Sq × List Opt)) (g : Gs) : Prop where
  iok : itsOK C.f.G.A0 [] its = true
  t1 : ∃ it, it ∈ its ∧ tpB 48 C.f.w1 C.f.w1' C.f.w2 C.f.w2' it.2 = true
  t2 : ∃ it, it ∈ its ∧ tpB 3072 C.f.b1 C.f.b1' C.f.b2 C.f.b2' it.2 = true
  a99 : (allSq.all fun s => Nat.beq (cls (C.f.G.A0 s) (dk s)) 99) = true
  gs : GOk z g C.f.G.A0 (allD [] its)
  prn : C.pm.prs.Nodup
  W : C.W = g.a ++ g.b

/-- **The size of a class.** -/
theorem sizeK {z : Sz} {C : Cls} {its : List (List Sq × List Opt)} {g : Gs} (hF : CntK z C its g) {n : Nat}
    (hn : n ≤ Vs (Hh z C.pm) (its.map (·.2)) 0) : Mny C.In n := by
  have h99 : ∀ s, cls (C.f.G.A0 s) (dk s) = 99 := fun s =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp hF.a99 s (mem_all s))
  have hS0 : Sn C.f.G.A0 = 0 := by
    have : ∀ k, k < 12 → Nc C.f.G.A0 k = 0 := by
      intro k hk
      rw [Nc, List.countP_eq_zero]
      intro s _; rw [h99 s]; simp; omega
    have e : Sn C.f.G.A0 = sumR 12 fun _ => 0 := sumR_congr fun k hk => by rw [this k hk, Nat.zero_mul]
    rw [e]; rfl
  have I0 : InvS C.f.G.A0 [] C.f.G.A0 0 := ⟨fun _ _ => rfl, by simp, fun _ _ h => h, hS0.symm⟩
  have := specials (Q := FinH C.pm g) h99 its [] C.f.G.A0 0 hF.iok I0
    fun c st hI => RegW.stage1 hI hF.gs C.pm hF.prn
  refine this.mono hn ?_
  rintro b ⟨⟨h1, h2⟩, h3⟩
  refine ⟨h1, tp_of h3 .white 48 (by decide) _ _ _ _ hF.t1, tp_of h3 .black 3072 (by decide) _ _ _ _ hF.t2, ?_⟩
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h2
  refine ⟨q1, q2, q3, q4, q5, ?_⟩
  rw [hF.W, men, List.countP_append]; exact q6

/-- The kings of a member. -/
theorem tag {C : Cls} {o1 o2 : Nat} (hF : COk C c m o1 o2) {t : Tabs} (hf : FOk C.f t) {b : Board}
    (h : C.In b) : Tag C.f.wk C.f.bk C.pm.NW b := by
  have hck := hf.ck
  simp only [ck, Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, kw1⟩, kb1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hck
  have kin := List.all_eq_true.mp hF.kin
  have noK : ∀ s, s ≠ C.f.wk → s ≠ C.f.bk → ∀ x ∈ [6, 12], (C.f.G.A0 s).testBit x = false := by
    intro s h1 h2 x hx
    have := kin s (mem_all s)
    simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, false_or] at this
    have h26 : ∀ x ∈ [6, 12], (2 : Nat).testBit x = false ∧ (128 : Nat).testBit x = false := by decide
    rcases this with (this | this) | this
    rotate_left
    · rw [this]; exact (h26 x hx).1
    · rw [this]; exact (h26 x hx).2
    have h3 : C.f.G.A0 s &&& 4290 = 0 := Nat.eq_of_beq_eq_true this
    have h4 := congrArg (fun n => n.testBit x) h3
    have h5 : ∀ x ∈ [6, 12], (4290 : Nat).testBit x = true := by decide
    simpa [Nat.testBit_and, h5 x hx] using h4
  have e1 := mask_eq (p := ⟨.white, .king⟩) h.1 kw1
  have e2 := mask_eq (p := ⟨.black, .king⟩) h.1 kb1
  refine ⟨fun s => ⟨fun hs => ?_, fun hs => by rw [hs]; exact e1⟩,
    fun s => ⟨fun hs => ?_, fun hs => by rw [hs]; exact e2⟩, h.2.2.2.2.2.1⟩
  · apply Classical.byContradiction
    intro h1
    by_cases h2 : s = C.f.bk
    · rw [h2, e2] at hs; cases hs
    · have := h.1 s
      rw [hs, show cod (some ⟨.white, .king⟩) = 6 from rfl, noK s h1 h2 6 (by simp)] at this; cases this
  · apply Classical.byContradiction
    intro h1
    by_cases h2 : s = C.f.wk
    · rw [h2, e1] at hs; cases hs
    · have := h.1 s
      rw [hs, show cod (some ⟨.black, .king⟩) = 12 from rfl, noK s h2 h1 12 (by simp)] at this; cases this

/-- **The occurring boards of a class.** -/
theorem fin {C : Cls} {o1 o2 : Nat} (hF : COk C c m o1 o2) {t : Tabs} (S : Setting C.f.G c m) (hP : QC P)
    (hf : FOk C.f t) {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opn P C.f c ps codes T0 b0 N0 N9 i j) (hA : Asg C.pm ps codes) {n : Nat} (h : Mny C.In n) :
    Mny (fun b => RP P b ∧ Tag C.f.wk C.f.bk C.pm.NW b) n :=
  h.mono (Nat.le_refl _) fun _ hb => ⟨reach hF S hP hf O hA hb, tag hF hf hb⟩


/-! ## The count -/

theorem mapOn {Q Q' : Board → Prop} {n : Nat} (h : Mny Q n) (φ : Board → Board)
    (hi : ∀ b b', Q b → Q b' → φ b = φ b' → b = b') (hQ : ∀ b, Q b → Q' (φ b)) : Mny Q' n := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨fun i => φ (g i), fun i j e => h1 i j (hi _ _ (h2 i) (h2 j) e), fun i => hQ _ (h2 i)⟩

/-- For the count a white king stands on the square `z` instead of the pawn. -/
theorem toPawn {C C' : Cls} {z : Sq} {co : Color} (hz : C.f.G.A0 z = 64)
    (hA : ∀ s, C'.f.G.A0 s = if s = z then 2 ^ pc co .pawn else C.f.G.A0 s)
    (hf : [C'.f.w1, C'.f.w1', C'.f.w2, C'.f.w2', C'.f.b1, C'.f.b1', C'.f.b2, C'.f.b2'] =
      [C.f.w1, C.f.w1', C.f.w2, C.f.w2', C.f.b1, C.f.b1', C.f.b2, C.f.b2'])
    (hn : z ∉ [C.f.w1, C.f.w1', C.f.w2, C.f.w2', C.f.b1, C.f.b1', C.f.b2, C.f.b2'])
    (hp : C'.pm = C.pm) (hW : C'.W = C.W) (hzW : z ∉ C.W) {n : Nat} (h : Mny C.In n) : Mny C'.In n := by
  refine mapOn h (fun b => setSq b z (some ⟨co, .pawn⟩)) ?_ ?_
  · intro b b' h1 h2 e
    funext s
    by_cases hs : s = z
    · rw [hs, mask_eq (p := ⟨.white, .king⟩) h1.1 (hz.trans rfl), mask_eq (p := ⟨.white, .king⟩) h2.1 (hz.trans rfl)]
    · have := congrFun e s
      simpa [setSq, hs] using this
  · intro b hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    have hbz : b z = some ⟨.white, .king⟩ := mask_eq h1 (hz.trans rfl)
    simp only [List.cons.injEq, and_true] at hf
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hn
    have off : ∀ s, z ≠ s → setSq b z (some ⟨co, .pawn⟩) s = b s := fun s h => by simp [setSq, Ne.symm h]
    have hcg : ∀ g : Nat → Bool, g 6 = false → g 1 = false → g 7 = false →
        cg (setSq b z (some ⟨co, .pawn⟩)) g allSq = cg b g allSq := by
      intro g h6 h1 h7
      apply List.countP_congr
      intro s _
      by_cases hs : s = z
      · rw [hs, hbz]
        have e1 : ccod (setSq b z (some ⟨co, .pawn⟩) z) z = pc co .pawn := by
          simp only [setSq, ite_true]; cases co <;> simp [ccod, isB, pc]
        have e2 : ccod (some ⟨.white, .king⟩) z = 6 := by simp [ccod, isB, cod]
        rw [e1, e2, h6]; cases co
        · rw [show pc .white .pawn = 1 from rfl, h1]
        · rw [show pc .black .pawn = 7 from rfl, h7]
      · rw [off s (Ne.symm hs)]
    refine ⟨fun s => ?_, ?_, ?_, ?_⟩
    · rw [hA]
      by_cases hs : s = z
      · rw [ite_eq_left hs, hs]; simp [setSq, pc, Nat.testBit_two_pow_self]
      · rw [ite_eq_right hs, off s (Ne.symm hs)]; exact h1 s
    · rw [f1, f2, f3, f4]
      obtain ⟨u, k, hk, a1, a2⟩ := h2
      refine ⟨u, k, hk, ?_, ?_⟩ <;> cases u <;> simp only [Bool.false_eq_true, ite_true, ite_false] at a1 a2 ⊢ <;>
        rw [off _ (by assumption)] <;> assumption
    · rw [f5, f6, f7, f8]
      obtain ⟨u, k, hk, a1, a2⟩ := h3
      refine ⟨u, k, hk, ?_, ?_⟩ <;> cases u <;> simp only [Bool.false_eq_true, ite_true, ite_false] at a1 a2 ⊢ <;>
        rw [off _ (by assumption)] <;> assumption
    · rw [hp, hW]
      obtain ⟨p1, p2, w1, w2, hk, hu⟩ := h4
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hk
      refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hcg _ rfl rfl rfl, hcg _ rfl rfl rfl]; exact p1
      · rw [hcg _ rfl rfl rfl, hcg _ rfl rfl rfl]; exact p2
      · rw [hcg _ rfl rfl rfl]; exact w1
      · rw [hcg _ rfl rfl rfl]; exact w2
      · rw [hcg _ rfl rfl rfl]; exact k1
      · rw [hcg _ rfl rfl rfl]; exact k2
      · rw [hcg _ rfl rfl rfl]; exact k3
      · rw [hcg _ rfl rfl rfl]; exact k4
      · rw [hcg _ rfl rfl rfl]; exact k5
      · rw [hcg _ rfl rfl rfl]; exact k6
      · rw [hcg _ rfl rfl rfl, hcg _ rfl rfl rfl]; exact k7
      · rw [hcg _ rfl rfl rfl, hcg _ rfl rfl rfl]; exact k8
      · have : men (setSq b z (some ⟨co, .pawn⟩)) C.W = men b C.W := by
          apply List.countP_congr
          intro s hs; rw [off s (by rintro rfl; exact hzW hs)]
        rw [this]; exact hu

end Chess.RegW
