import ChessBound.R7Card1
/-!
# The number of boards of a pair of kings, two checkers of a pattern
-/

namespace Chess.R7
open Count R5 R6 DC

/-! ## A pattern on a shape -/

def sfr (s : Sq) : Nat × Nat := (s.val % 8, s.val / 8)

theorem qs_sfr (s : Sq) : qs (sfr s).1 (sfr s).2 = s := by apply Fin.ext; simp only [qs, sfr]; omega
theorem sfr_lt (s : Sq) : (sfr s).1 < 8 ∧ (sfr s).2 < 8 := by simp only [sfr]; omega
theorem sfr_inj {s t : Sq} (h : sfr s = sfr t) : s = t := by rw [← qs_sfr s, h, qs_sfr]
theorem sfr_qs {f r : Nat} (hf : f < 8) (hr : r < 8) : sfr (qs f r) = (f, r) := by
  simp only [sfr, qs]; apply Prod.ext <;> simp only <;> omega

/-- Squares of the marked officers. A checking pawn is not marked. -/
def mkS (q : DC.Pat) : List Sq := if q.ty = .pO then [q.x] else [q.x, q.y]
/-- Their possible kinds. -/
def mkK (K : Sq) (q : DC.Pat) : List (List Kind) := if q.ty = .pO then [q.kx] else [q.kx, q.ky K]
def drk (p : Nat × Nat) : Bool := (p.1 + p.2) % 2 == 0
def mkL (K : Sq) (q : DC.Pat) : List Mark := (mkK K q).zip ((mkS q).map fun s => drk (sfr s))

theorem drk_line {k x : Sq} (h : Nat.beq (dN (k.val % 8) (x.val % 8)) (dN (k.val / 8) (x.val / 8)) = true) : drk (sfr x) = drk (sfr k) := by
  have h := Nat.eq_of_beq_eq_true h
  unfold dN at h
  unfold drk sfr
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

theorem drk_kn {k x : Sq} (h : Nat.beq (dN (k.val % 8) (x.val % 8) * dN (k.val / 8) (x.val / 8)) 2 = true) : drk (sfr x) = !drk (sfr k) := by
  have h := mul_two (Nat.eq_of_beq_eq_true h)
  unfold dN at h
  unfold drk sfr
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]; omega

theorem kindsAt_col (k y : Sq) (h : (Nat.beq (k.val % 8) (y.val % 8) || Nat.beq (k.val / 8) (y.val / 8)) = true ∨
    Nat.beq (dN (k.val % 8) (y.val % 8)) (dN (k.val / 8) (y.val / 8)) = true ∨
    Nat.beq (dN (k.val % 8) (y.val % 8) * dN (k.val / 8) (y.val / 8)) 2 = true) :
    kindsAt k y = [.rook, .queen] ∨ (kindsAt k y = [.bishop, .queen] ∧ drk (sfr y) = drk (sfr k)) ∨
    (kindsAt k y = [.knight] ∧ drk (sfr y) = !drk (sfr k)) := by
  unfold kindsAt
  split
  · exact .inl rfl
  · rename_i h1
    split
    · rename_i h2
      right; left
      have e : dN (k.val % 8) (y.val % 8) = dN (k.val / 8) (y.val / 8) := by unfold dN; unfold file rank at h2; omega
      exact ⟨rfl, drk_line (by rw [e]; exact Nat.beq_refl _)⟩
    · rename_i h2
      right; right
      refine ⟨rfl, ?_⟩
      rcases h with h | h | h
      · exfalso; apply h1
        rw [Bool.or_eq_true] at h
        exact h.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
      · exfalso; apply h2
        have := Nat.eq_of_beq_eq_true h
        unfold dN at this; unfold file rank; omega
      · exact drk_kn h

theorem mk_ok {DK : Nat} {K : Sq} {q : DC.Pat} (h : q ∈ pats DK K) : MkOK q.ty (drk (sfr K)) (mkL K q) := by
  have hl := (pats_facts h).2
  obtain ⟨ty, x, y⟩ := q
  unfold lineN at hl
  have lo : ∀ (c : Bool) (d : Bool), mkCol c ([.rook, .queen], d) := fun _ _ => .inl rfl
  have pr : (Nat.beq (K.val % 8) (y.val % 8) || Nat.beq (K.val / 8) (y.val / 8) || Nat.beq (dN (K.val % 8) (y.val % 8)) (dN (K.val / 8) (y.val / 8)) ||
      Nat.beq (dN (K.val % 8) (y.val % 8) * dN (K.val / 8) (y.val / 8)) 2) = true →
      (∃ k ∈ [Kind.rook, .bishop, .knight], kindsAt K y = if k = .knight then [k] else [k, .queen]) ∧ mkCol (drk (sfr K)) (kindsAt K y, drk (sfr y)) := by
    intro h
    simp only [Bool.or_eq_true] at h
    have := kindsAt_col K y (by
      rcases h with (h | h) | h
      · left; rw [Bool.or_eq_true]; exact h
      · exact .inr (.inl h)
      · exact .inr (.inr h))
    rcases this with h | ⟨h, h2⟩ | ⟨h, h2⟩ <;> rw [h]
    · exact ⟨⟨.rook, by simp, rfl⟩, .inl rfl⟩
    · exact ⟨⟨.bishop, by simp, rfl⟩, .inr (.inr (.inl ⟨.inl rfl, h2⟩))⟩
    · exact ⟨⟨.knight, by simp, rfl⟩, .inr (.inr (.inr ⟨rfl, h2⟩))⟩
  cases ty <;> simp only [Bool.and_eq_true] at hl <;> constructor
  · simp [mkL, mkK, mkS, tyKs, Pat.kx, Pat.ky]
  · intro m hm; simp only [mkL, mkK, mkS, Pat.kx, Pat.ky, reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact lo _ _
    · exact .inr (.inr (.inr ⟨rfl, drk_kn hl.2⟩))
  · simp [mkL, mkK, mkS, tyKs, Pat.kx, Pat.ky]
  · intro m hm; simp only [mkL, mkK, mkS, Pat.kx, Pat.ky, reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inr (.inr (.inl ⟨.inl rfl, drk_line hl.1⟩))
    · exact .inr (.inr (.inr ⟨rfl, drk_kn hl.2⟩))
  · simp [mkL, mkK, mkS, tyKs, Pat.kx, Pat.ky]
  · intro m hm; simp only [mkL, mkK, mkS, Pat.kx, Pat.ky, reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact lo _ _
    · exact .inr (.inr (.inl ⟨.inr rfl, drk_line hl.2⟩))
  · simp [mkL, mkK, mkS, tyKs, Pat.kx, Pat.ky]
  · intro m hm; simp only [mkL, mkK, mkS, Pat.kx, Pat.ky, reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inr (.inr (.inl ⟨.inl rfl, drk_line hl.1⟩))
    · exact .inr (.inl rfl)
  · simp [mkL, mkK, mkS, tyKs, Pat.kx]
  · intro m hm; simp only [mkL, mkK, mkS, Pat.kx, ite_true, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm; exact lo _ _
  · obtain ⟨⟨k, hk, h1⟩, _⟩ := pr (by simpa only [Bool.or_eq_true] using hl.2)
    show [[Kind.rook, .queen], kindsAt K y] ∈ _
    rw [h1]
    exact List.mem_map.2 ⟨k, hk, rfl⟩
  · obtain ⟨_, h2⟩ := pr (by simpa only [Bool.or_eq_true] using hl.2)
    intro m hm; simp only [mkL, mkK, mkS, Pat.kx, Pat.ky, reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact lo _ _
    · exact h2
  · obtain ⟨⟨k, hk, h1⟩, _⟩ := pr (by simpa only [Bool.or_eq_true] using hl.2)
    show [[Kind.bishop, .queen], kindsAt K y] ∈ _
    rw [h1]
    exact List.mem_map.2 ⟨k, hk, rfl⟩
  · obtain ⟨_, h2⟩ := pr (by simpa only [Bool.or_eq_true] using hl.2)
    intro m hm; simp only [mkL, mkK, mkS, Pat.kx, Pat.ky, reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inr (.inr (.inl ⟨.inl rfl, drk_line hl.1⟩))
    · exact h2
  · simp [mkL, mkK, mkS, tyKs, Pat.kx, Pat.ky]
  · intro m hm; simp only [mkL, mkK, mkS, Pat.kx, Pat.ky, reduceCtorEq, ite_false, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact lo _ _
    · exact .inr (.inr (.inl ⟨.inl rfl, drk_line hl.2⟩))

/-! ## A board with a pattern -/

/-- The board shows the pattern, and no other man of White gives check. -/
structure Shw (DK : Nat) (b : Board) (K : Sq) (q : DC.Pat) : Prop where
  mem : q ∈ pats DK K
  emp : ∀ s ∈ q.empty K, b s = none
  x : ∃ kd ∈ q.kx, b q.x = some ⟨.white, kd⟩
  y : ∃ kd ∈ q.ky K, b q.y = some ⟨.white, kd⟩
  only : ∀ z, atkFrom b .white K z = true → within b DK K z = true → z = q.x ∨ z = q.y

theorem kx_off {q : DC.Pat} {kd : Kind} (h : kd ∈ q.kx) : offK kd = true := by
  obtain ⟨ty, x, y⟩ := q
  cases ty <;> simp only [Pat.kx, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl <;> rfl

theorem ky_off {K : Sq} {q : DC.Pat} (hq : q.ty ≠ .pO) {kd : Kind} (h : kd ∈ q.ky K) : offK kd = true := by
  obtain ⟨ty, x, y⟩ := q
  have hk : ∀ kd ∈ kindsAt K y, offK kd = true := by
    rcases kindsAt_cases K y with h | h | h <;> rw [h] <;> decide
  cases ty <;> first
    | exact hk kd h
    | exact (hq rfl).elim
    | (simp only [Pat.ky, List.mem_cons, List.not_mem_nil, or_false] at h
       first | (rcases h with rfl | rfl <;> rfl) | (subst h; rfl))

section
variable {DK : Nat} {b : Board} {K : Sq} {q : DC.Pat} (h : Shw DK b K q)
include h

theorem Shw.fit (f r : Nat) (hf : f < 8) (hr : r < 8) : fitC (codeQ K q f r) (ub b f r) := by
  have e : ∀ s : Sq, s.val = 8 * r + f → qs f r = s := by
    intro s hs; apply Fin.ext; simp only [qs]; omega
  unfold codeQ
  dsimp only
  split
  · rename_i h1
    obtain ⟨kd, h2, h3⟩ := h.x
    show ub b f r = .m
    unfold ub; rw [e _ h1, h3]; exact (shOf_off (c := .white) (q := ⟨.white, kd⟩) (kx_off h2)).1
  · split
    · rename_i h1
      obtain ⟨kd, h2, h3⟩ := h.y
      split
      · rename_i h4
        show ub b f r = .w
        have : kd = .pawn := by
          obtain ⟨ty, x, y⟩ := q
          simp only at h4; subst h4
          simpa [Pat.ky] using h2
        unfold ub; rw [e _ h1, h3, this]; rfl
      · rename_i h4
        show ub b f r = .m
        unfold ub; rw [e _ h1, h3]; exact (shOf_off (c := .white) (q := ⟨.white, kd⟩) (ky_off h4 h2)).1
    · split
      · rename_i h1
        obtain ⟨s, h2, h3⟩ := List.any_eq_true.1 h1
        show ub b f r = .e
        unfold ub; rw [e s (by simpa using h3), h.emp s h2]; rfl
      · trivial

theorem Shw.mks_mem : ∀ s ∈ mkS q, sfr s ∈ opos (ub b) ∧ ∃ kd, b s = some ⟨.white, kd⟩ ∧ pcAt b (sfr s) = ⟨.white, kd⟩ := by
  have key : ∀ s kd, offK kd = true → b s = some ⟨.white, kd⟩ → sfr s ∈ opos (ub b) ∧ ∃ kd, b s = some ⟨.white, kd⟩ ∧ pcAt b (sfr s) = ⟨.white, kd⟩ := by
    intro s kd h1 h2
    have hu : ub b (sfr s).1 (sfr s).2 = .m := by
      unfold ub; rw [qs_sfr, h2]; exact (shOf_off (c := .white) (q := ⟨.white, kd⟩) h1).1
    refine ⟨?_, kd, h2, ?_⟩
    · unfold opos
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
      exact ⟨_, (sfr_lt s).1, _, (sfr_lt s).2, by rw [ite_eq_left hu]⟩
    · unfold pcAt; rw [qs_sfr, h2]; rfl
  obtain ⟨kd, h1, h2⟩ := h.x
  obtain ⟨kd', h3, h4⟩ := h.y
  intro s hs
  unfold mkS at hs
  split at hs
  · rw [List.mem_singleton] at hs; subst hs; exact key _ _ (kx_off h1) h2
  · rename_i h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact key _ _ (kx_off h1) h2
    · exact key _ _ (ky_off h5 h3) h4

omit h in
theorem mkS_nodup (h : q ∈ pats DK K) : ((mkS q).map sfr).Nodup := by
  have := (pats_distinct h).2.2.1
  unfold mkS
  split
  · simp
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact fun e => this (sfr_inj e)

/-- The officers are the marked and the other ones. -/
theorem Shw.perm : ((opos (ub b)).filter (fun p => decide (p ∉ (mkS q).map sfr)) ++ (mkS q).map sfr).Perm (opos (ub b)) := by
  have h1 : ((opos (ub b)).filter fun p => decide (p ∈ (mkS q).map sfr)).Perm ((mkS q).map sfr) := by
    refine (List.perm_ext_iff_of_nodup ((opos_nodup _).sublist List.filter_sublist) (mkS_nodup h.mem)).2 fun p => ?_
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun hp => ⟨?_, hp⟩⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    exact (h.mks_mem s hs).1
  have h2 := List.filter_append_perm (fun p => decide (p ∈ (mkS q).map sfr)) (opos (ub b))
  have e : (opos (ub b)).filter (fun p => !decide (p ∈ (mkS q).map sfr)) = (opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr) := by
    apply List.filter_congr; intro p _; exact decide_not.symm
  rw [e] at h2
  exact (List.perm_append_comm.trans ((h1.symm.append_right _))).trans h2
end

/-- Pieces of the officers that are not marked, kinds of the marked ones. -/
def tau2 (b : Board) (q : DC.Pat) : List Piece := ((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)).map (pcAt b)
def kap (b : Board) (q : DC.Pat) : List Kind := (mkS q).map fun s => (pcAt b (sfr s)).kind

/-- Promoted men by color of the square and piece. -/
def exB (c : Color) (z : List (Bool × Piece)) : Nat :=
  (z.countP (fun y => y.2 = ⟨c, .queen⟩) - 1) + (z.countP (fun y => y.2 = ⟨c, .rook⟩) - 2) +
  (z.countP (fun y => y.2 = ⟨c, .knight⟩) - 2) +
  (z.countP (fun y => y.2 = ⟨c, .bishop⟩ ∧ y.1 = true) - 1) +
  (z.countP (fun y => y.2 = ⟨c, .bishop⟩ ∧ y.1 = false) - 1)

theorem exL_exB (c : Color) (z : List (Of × Piece)) : exL c z = exB c (z.map fun y => (y.1.dark, y.2)) := by
  unfold exL exB; simp only [List.countP_map]; rfl

theorem exB_perm {c : Color} {z z' : List (Bool × Piece)} (h : z.Perm z') : exB c z = exB c z' := by
  unfold exB; rw [h.countP_eq, h.countP_eq, h.countP_eq, h.countP_eq, h.countP_eq]

theorem dcls_within {b : Board} {DK df dr f r : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8) (hf : f < 8) (hr : r < 8) {c : Color} {kd : Kind}
    (hp : b (qs f r) = some ⟨c, kd⟩) (h : hits (dcls df dr f r) kd = true) : within b DK (qs df dr) (qs f r) = true := by
  have hd : distK (qs df dr) (qs f r) = max (absd f df) (absd r dr) := by
    have e1 : ∀ {f r}, f < 8 → r < 8 → file (qs f r) = f ∧ rank (qs f r) = r := by
      intro f r h1 h2; simp only [file, rank, qs]; omega
    unfold distK
    rw [(e1 hf hr).1, (e1 hf hr).2, (e1 hdf hdr).1, (e1 hdf hdr).2]
    unfold absd; omega
  unfold within
  rw [hp, hd]
  unfold dcls at h
  split at h
  · rename_i h1
    have : max (absd f df) (absd r dr) ≤ DK := by omega
    simp [this]
  · split at h
    · cases kd <;> simp [hits] at h ⊢
    · cases kd <;> simp [hits] at h

section
variable {DK : Nat} {b : Board} {F R df dr : Nat} {q : DC.Pat}

theorem okZ_board (hDK : 1 ≤ DK) (hn : Nrm b) (hk : Kg b F R df dr) (h : Shw DK b (qs df dr) q) :
    okZ (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
      ((ofl62 (ub b) F R df dr ((mkS q).map sfr)).zip (tau2 b q) ++
        ((mkL (qs df dr) q).zip (kap b q)).map fun y => (⟨.n, .n, y.1.2⟩, ⟨.white, y.2⟩)) = true := by
  have h0 := okL_board hn hk
  have hz : (ofl (ub b) F R df dr).zip (tau b) = (opos (ub b)).map fun p =>
      ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    unfold ofl tau; rw [List.zip_map']
  have hz2 : (ofl62 (ub b) F R df dr ((mkS q).map sfr)).zip (tau2 b q) =
      ((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    unfold ofl62 tau2; rw [List.zip_map']
  have hz3 : (((mkL (qs df dr) q).zip (kap b q)).map fun y => ((⟨.n, .n, y.1.2⟩ : Of), (⟨.white, y.2⟩ : Piece))) =
      (mkS q).map fun s => (⟨.n, .n, drk (sfr s)⟩, ⟨.white, (pcAt b (sfr s)).kind⟩) := by
    unfold mkL mkK kap mkS; split <;> rfl
  have hw : ∀ s ∈ mkS q, (⟨.white, (pcAt b (sfr s)).kind⟩ : Piece) = pcAt b (sfr s) := by
    intro s hs; obtain ⟨_, kd, _, h2⟩ := h.mks_mem s hs; rw [h2]
  have hlen : (ofl (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl; rw [List.length_map, length_opos]
  have hexc : ∀ c, exL c ((((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) ++
        (mkS q).map fun s => (⟨.n, .n, drk (sfr s)⟩, ⟨.white, (pcAt b (sfr s)).kind⟩)) =
      exL c ((opos (ub b)).map fun p => ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) := by
    intro c
    rw [exL_exB, exL_exB]
    apply exB_perm
    have := h.perm.map fun p => (drk p, pcAt b p)
    rw [List.map_append, List.map_map] at this
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    refine (List.Perm.of_eq ?_).trans this
    congr 1
    apply List.map_congr_left; intro s hs
    simp only [Function.comp]; rw [hw s hs]
  unfold okL at h0
  unfold okZ
  dsimp only at h0
  rw [hz] at h0
  rw [hz2, hz3]
  simp only [Bool.and_eq_true] at h0 ⊢
  obtain ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ := h0
  rw [hexc, hexc]
  have hl2 := h.perm.length_eq
  rw [List.length_append, List.length_map] at hl2
  refine ⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, ?_⟩
  · rw [List.all_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true] at h1 ⊢
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact h1 _ (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
    · rw [List.all_eq_true]; intro y hy
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hy
      simp
  · rw [List.all_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      obtain ⟨hp, hpm⟩ := List.mem_filter.1 hp
      have hpm := of_decide_eq_true hpm
      have hm := mem_opos hp
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hc : (pcAt b p).color = .white
      · right
        apply Classical.byContradiction; intro hh
        have hh : hits (dcls df dr p.1 p.2) (pcAt b p).kind = true := by simpa using hh
        have pc : b (qs p.1 p.2) = some ⟨(pcAt b p).color, (pcAt b p).kind⟩ := (pcAt_mem hm.2.2).1
        have nk : ¬(p.1 = df ∧ p.2 = dr) := by
          rintro ⟨e1, e2⟩; have hm := hm.2.2; rw [e1, e2] at hm; unfold ub at hm; rw [hk.bk] at hm; cases hm
        have g1 := (dcls_hits (b := b) (c := .white) hk.hdf hk.hdr hm.1 hm.2.1 nk hh).1
        have g2 := h.only _ (hits_attack (by rw [pc, hc]) g1) (dcls_within hDK hk.hdf hk.hdr hm.1 hm.2.1 pc hh)
        have e : ∀ s, qs p.1 p.2 = s → p = sfr s := fun s hs => by rw [← hs, sfr_qs hm.1 hm.2.1]
        apply hpm
        unfold mkS
        rcases g2 with g2 | g2
        · rw [e _ g2]; split <;> simp
        · split
          · rename_i hty
            -- a pawn is not an officer
            obtain ⟨kd, h6, h7⟩ := h.y
            have : kd = .pawn := by
              obtain ⟨ty, x, y⟩ := q; simp only at hty; subst hty; simpa [Pat.ky] using h6
            exfalso
            have hu := hm.2.2
            unfold ub at hu; rw [g2, h7, this] at hu; cases hu
          · rw [e _ g2]; simp
      · left; exact hc
    · rw [List.all_eq_true]; intro y hy
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hy
      simp [hits]
  · have e : ((((opos (ub b)).filter fun p => decide (p ∉ (mkS q).map sfr)).map fun p =>
        ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) ++
        (mkS q).map fun s => ((⟨.n, .n, drk (sfr s)⟩ : Of), (⟨.white, (pcAt b (sfr s)).kind⟩ : Piece))).length = (ofl (ub b) F R df dr).length := by
      rw [List.length_append, List.length_map, List.length_map, hl2, hlen, length_opos]
    rw [e]; exact h5
end

end Chess.R7
