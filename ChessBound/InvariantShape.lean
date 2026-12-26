import ChessBound.InvariantGeom
/-!
# Classification of pseudo-legal moves

Every pseudo-legal move from a position satisfying `Inv` has one of the shapes below, with an
explicit equation for the resulting placement.
-/

namespace Chess

/-- The man a pawn becomes on arrival, consistent with the promotion rule. -/
def Arrives (c : Color) (dst : Sq) (k : Kind) : Prop :=
  (k = .pawn ∧ rank dst ≠ lastRank c) ∨ (isPromo (some k) = true ∧ rank dst = lastRank c)

inductive Shape (b b' : Board) (c : Color) (src dst : Sq) : Prop
  | plain (k : Kind) (hk : k ≠ .pawn) (hs : b src = some ⟨c, k⟩)
      (hdark : k = .bishop → isDark src = isDark dst) (e : b' = mv b src dst ⟨c, k⟩)
  | castle (r t : Sq) (hs : b src = some ⟨c, .king⟩) (hd : b dst = none)
      (hr : b r = some ⟨c, .rook⟩) (ht : b t = none)
      (h1 : file src = 4) (h2 : rank src = homeRank c)
      (h3 : rank dst = homeRank c) (h4 : rank r = homeRank c) (h5 : rank t = homeRank c)
      (hrd : r ≠ dst) (htd : t ≠ dst)
      (e : b' = mv (mv b src dst ⟨c, .king⟩) r t ⟨c, .rook⟩)
  | push (k : Kind) (hs : b src = some ⟨c, .pawn⟩) (hd : b dst = none)
      (h : shift src (0, fwd c) = some dst) (hk : Arrives c dst k) (e : b' = mv b src dst ⟨c, k⟩)
  | double (mid : Sq) (hs : b src = some ⟨c, .pawn⟩) (hd : b dst = none) (hm : b mid = none)
      (hr : rank src = pawnRank c) (h1 : shift src (0, fwd c) = some mid)
      (h2 : shift src (0, 2 * fwd c) = some dst) (e : b' = mv b src dst ⟨c, .pawn⟩)
  | capture (k k' : Kind) (hs : b src = some ⟨c, .pawn⟩) (hd : b dst = some ⟨c.opp, k'⟩)
      (h : shift src (1, fwd c) = some dst ∨ shift src (-1, fwd c) = some dst)
      (hk : Arrives c dst k) (e : b' = mv b src dst ⟨c, k⟩)
  | enPassant (cap : Sq) (hs : b src = some ⟨c, .pawn⟩) (hd : b dst = none)
      (hc : b cap = some ⟨c.opp, .pawn⟩)
      (h : shift src (1, fwd c) = some dst ∨ shift src (-1, fwd c) = some dst)
      (hr : rank dst ≠ lastRank c)
      (e : b' = mv (setSq b cap none) src dst ⟨c, .pawn⟩)

theorem fwd_cases (c : Color) :
    (c = .white ∧ fwd c = 1 ∧ lastRank c = 7 ∧ pawnRank c = 1 ∧ homeRank c = 0) ∨
    (c = .black ∧ fwd c = -1 ∧ lastRank c = 0 ∧ pawnRank c = 6 ∧ homeRank c = 7) := by
  cases c <;> simp [fwd, lastRank, pawnRank, homeRank]

theorem shift_ne {s t : Sq} {d : Int × Int} (h : shift s d = some t) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) :
    s ≠ t := by
  rintro rfl
  rw [shift_eq] at h
  omega

theorem isDark_slide {b : Board} {s t : Sq} (h : slideOk b bishopDirs s t = true) :
    isDark s = isDark t := by
  obtain ⟨d, hd, k, -, h, -⟩ := slideOk_spec h
  rw [shift_eq] at h
  have : (file s + rank s) % 2 = (file t + rank t) % 2 := by
    simp only [bishopDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp only at h <;> omega
  unfold isDark
  rw [this]

theorem kingDirs_small : ∀ d ∈ kingDirs, -1 ≤ d.1 ∧ d.1 ≤ 1 := by decide

/-- For a move with a simple kind the placement is a relocation. -/
theorem moveBoard_plain {p : Position} {m : Move} {c : Color} {k : Kind}
    (hs : p.board m.src = some ⟨c, k⟩) (hp : m.promo = none)
    (hk : k ≠ .pawn) (hk' : k = .king → file m.src = 4 → file m.dst ≠ 6 ∧ file m.dst ≠ 2) :
    moveBoard p m = mv p.board m.src m.dst ⟨c, k⟩ := by
  unfold moveBoard
  simp only [hs, hp]
  have h1 : (k == .pawn) = false := beq_eq_false_iff_ne.mpr hk
  simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false]
  by_cases hK : k = .king ∧ file m.src = 4
  · obtain ⟨h2, h3⟩ := hk' hK.1 hK.2
    simp [h2, h3, mv]
  · have : (k == .king && file m.src == 4) = false := by
      rw [Bool.eq_false_iff]
      simpa using hK
    simp [this, mv]

theorem moveBoard_pawn {p : Position} {m : Move} {c : Color} {k : Kind}
    (hs : p.board m.src = some ⟨c, .pawn⟩) (hp : (m.promo = none ∧ k = .pawn) ∨ m.promo = some k)
    (h : file m.src = file m.dst ∨ p.board m.dst ≠ none) :
    moveBoard p m = mv p.board m.src m.dst ⟨c, k⟩ := by
  unfold moveBoard
  simp only [hs]
  have h1 : ((Kind.pawn == .pawn) && file m.src != file m.dst && p.board m.dst == none) = false := by
    rw [Bool.eq_false_iff]
    intro e
    simp at e
    rcases h with h | h
    · exact e.1 h
    · exact h e.2
  rw [h1]
  rcases hp with ⟨hp, rfl⟩ | hp <;> simp [hp, mv]

theorem shape_king {p : Position} {m : Move} (hI : Inv p)
    (hs : p.board m.src = some ⟨p.turn, .king⟩) (hp : m.promo = none)
    (h : isCastle p m = true) :
    Shape p.board (moveBoard p m) p.turn m.src m.dst := by
  obtain ⟨h1, h2, h3, h4⟩ := isCastle_spec h
  have hsd : ∀ {x y : Sq}, file x ≠ file y → x ≠ y := fun h e => h (e ▸ rfl)
  have hsq : ∀ f : Nat, f < 8 → ∃ s : Sq, mkSq f (rank m.src) = some s ∧ file s = f ∧
      rank s = homeRank p.turn := by
    intro f hf
    have := rank_lt m.src
    obtain ⟨s, e⟩ := mkSq_exists (f := f) (r := rank m.src) (by omega)
    refine ⟨s, e, ?_⟩
    rw [mkSq_eq] at e
    omega
  rcases h4 with ⟨h5, hc, he, hd⟩ | ⟨h5, hc, hd, he⟩
  · obtain ⟨r, er, fr, rr⟩ := hsq 7 (by omega)
    obtain ⟨t, et, ft, rt⟩ := hsq 5 (by omega)
    have hr : p.board r = some ⟨p.turn, .rook⟩ := by
      cases ht : p.turn with
      | white =>
        rw [ht] at hc rr
        have := (hI.castling.wk hc).2
        rwa [show r = 7 from sq_ext fr rr]
      | black =>
        rw [ht] at hc rr
        have := (hI.castling.bk hc).2
        rwa [show r = 63 from sq_ext fr rr]
    refine .castle r t hs (isEmptyAt_spec hd h5 h3) hr (isEmptyAt_spec he ft rt) h2 h1 h3 rr rt
      (hsd (by omega)) (hsd (by omega)) ?_
    unfold moveBoard
    simp only [hs, hp]
    simp only [Int.cast_ofNat_Int] at er et
    simp [h2, h5, er, et, mv]
  · obtain ⟨r, er, fr, rr⟩ := hsq 0 (by omega)
    obtain ⟨t, et, ft, rt⟩ := hsq 3 (by omega)
    have hr : p.board r = some ⟨p.turn, .rook⟩ := by
      cases ht : p.turn with
      | white =>
        rw [ht] at hc rr
        have := (hI.castling.wq hc).2
        rwa [show r = 0 from sq_ext fr rr]
      | black =>
        rw [ht] at hc rr
        have := (hI.castling.bq hc).2
        rwa [show r = 56 from sq_ext fr rr]
    refine .castle r t hs (isEmptyAt_spec hd h5 h3) hr (isEmptyAt_spec he ft rt) h2 h1 h3 rr rt
      (hsd (by omega)) (hsd (by omega)) ?_
    unfold moveBoard
    simp only [hs, hp]
    simp only [Int.cast_ofNat_Int] at er et
    simp [h2, h5, er, et, mv]

theorem arrives_of {c : Color} {m : Move}
    (h : (if rank m.dst = lastRank c then isPromo m.promo else m.promo == none) = true) :
    ∃ k, Arrives c m.dst k ∧ ((m.promo = none ∧ k = .pawn) ∨ m.promo = some k) := by
  split at h
  · rename_i hr
    cases hp : m.promo with
    | none => rw [hp] at h; cases h
    | some k => exact ⟨k, .inr ⟨hp ▸ h, hr⟩, .inr rfl⟩
  · rename_i hr
    exact ⟨.pawn, .inl ⟨rfl, hr⟩, .inl ⟨by simpa using h, rfl⟩⟩

theorem shape_pawn {p : Position} {m : Move} (hI : Inv p)
    (hs : p.board m.src = some ⟨p.turn, .pawn⟩) (h : pawnOk p m = true) :
    Shape p.board (moveBoard p m) p.turn m.src m.dst := by
  simp only [pawnOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨ha, h⟩ := h
  obtain ⟨k, hk, hp⟩ := arrives_of ha
  rcases h with (⟨h1, hd⟩ | ⟨⟨⟨hr, h2⟩, hd⟩, hm⟩) | ⟨h1, h2⟩
  · refine .push k hs hd h1 hk (moveBoard_pawn hs hp (.inl ?_))
    rw [shift_eq] at h1
    simp only at h1
    omega
  · rw [Option.any_eq_true] at hm
    obtain ⟨mid, h1, hm⟩ := hm
    have hk' : k = .pawn := by
      rcases hk with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · rw [shift_eq] at h2
        rcases fwd_cases p.turn with e | e <;> simp only [e.2] at h2 hr h <;> omega
    subst hk'
    refine .double mid hs hd (by simpa using hm) hr h1 h2 (moveBoard_pawn hs hp (.inl ?_))
    rw [shift_eq] at h2
    simp only at h2
    omega
  · have hf : file m.src ≠ file m.dst := by
      rcases h1 with h1 | h1 <;> rw [shift_eq] at h1 <;> simp only at h1 <;> omega
    cases hd : p.board m.dst with
    | some q =>
      have hq : ∃ k', q = ⟨p.turn.opp, k'⟩ := by
        rcases h2 with h2 | h2
        · rw [hd] at h2
          simp at h2
          exact ⟨q.kind, by rw [← h2]⟩
        · have := (hI.ep _ h2).1
          rw [hd] at this; cases this
      obtain ⟨k', rfl⟩ := hq
      exact .capture k k' hs hd h1 hk (moveBoard_pawn hs hp (.inr (by rw [hd]; simp)))
    | none =>
      rcases h2 with h2 | h2
      · rw [hd] at h2; cases h2
      obtain ⟨-, home, land, side, a1, a2, a3, a4, a5, -, -⟩ := hI.ep _ h2
      have hland : file land = file m.dst ∧ rank land = rank m.src ∧
          rank m.dst ≠ lastRank p.turn := by
        rw [shift_eq] at a2 a3
        have hv : (rank m.dst : Int) = rank m.src + fwd p.turn := by
          rcases h1 with h1 | h1 <;> rw [shift_eq] at h1 <;> simp only at h1 <;> omega
        cases ht : p.turn <;> rw [ht] at a1 a2 a3 hv <;>
          simp only [Color.opp, fwd, pawnRank, lastRank] at * <;> omega
      obtain ⟨hl1, hl2, hl3⟩ := hland
      have hk' : k = .pawn := by
        rcases hk with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact absurd h hl3
      subst hk'
      refine .enPassant land hs hd a5 h1 hl3 ?_
      have hls : land ≠ m.src := fun e => hf (by rw [← hl1, e])
      have hld : land ≠ m.dst := fun e => by rw [e, hd] at a5; cases a5
      have hmk : mkSq (file m.dst) (rank m.src) = some land := by
        rw [mkSq_eq]; omega
      have hb : moveBoard p m = setSq (mv p.board m.src m.dst ⟨p.turn, .pawn⟩) land none := by
        unfold moveBoard
        have hpr : m.promo = none := by
          rcases hp with hp | hp
          · exact hp.1
          · rw [ite_eq_right hl3] at ha
            simpa using ha
        simp [hs, hpr, hf, hd, hmk, mv]
      rw [hb]
      funext u
      simp only [mv, setSq]
      by_cases e1 : u = land
      · subst e1; simp [hls, hld]
      · simp [e1]

theorem shape {p : Position} {m : Move} (hI : Inv p) (h : pseudoLegal p m = true) :
    Shape p.board (moveBoard p m) p.turn m.src m.dst ∧
    ∀ k, p.board m.dst ≠ some ⟨p.turn, k⟩ := by
  unfold pseudoLegal at h
  split at h
  · cases h
  rename_i c k hs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, hown⟩, h⟩ := h
  refine ⟨?_, ?_⟩
  · cases k with
    | pawn => exact shape_pawn hI hs h
    | knight =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .plain .knight (by decide) hs nofun (moveBoard_plain hs h.1 (by decide) nofun)
    | bishop =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .plain .bishop (by decide) hs (fun _ => isDark_slide h.2)
        (moveBoard_plain hs h.1 (by decide) nofun)
    | rook =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .plain .rook (by decide) hs nofun (moveBoard_plain hs h.1 (by decide) nofun)
    | queen =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .plain .queen (by decide) hs nofun (moveBoard_plain hs h.1 (by decide) nofun)
    | king =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
      obtain ⟨hp, ⟨d, hd, h⟩ | h⟩ := h
      · refine .plain .king (by decide) hs nofun (moveBoard_plain hs hp (by decide) ?_)
        intro _ hf
        have := kingDirs_small d hd
        rw [shift_eq] at h
        omega
      · exact shape_king hI hs hp h
  · intro k' e
    rw [e] at hown
    simp at hown

theorem Shape.ne {b b' : Board} {c : Color} {src dst : Sq} (h : Shape b b' c src dst)
    (hd : ∀ k, b dst ≠ some ⟨c, k⟩) : src ≠ dst := by
  rintro rfl
  cases h <;> rename_i hs _ <;> exact absurd ‹b src = some _› (hd _)

end Chess
