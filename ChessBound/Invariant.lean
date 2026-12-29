import ChessBound.InvariantShape
/-!
# Every reachable position satisfies the invariant
-/

namespace Chess

/-! ## The placement part -/

/-- `BoardInv` stated for both colors at once, with `n` units of slack in the budget. -/
structure BI (b : Board) (c : Color) (n : Nat) : Prop where
  king : num b c .king = 1
  king' : num b c.opp .king = 1
  pawns : num b c .pawn + excess b c ≤ 8
  pawns' : num b c.opp .pawn + excess b c.opp ≤ 8
  budget : men b + num b c .pawn + excess b c + num b c.opp .pawn + excess b c.opp + n
    ≤ 40 + facing b
  ranks : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6

theorem BI.of (c : Color) {b : Board} (h : BoardInv b) : BI b c 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases c
  · exact ⟨h1, h2, h3, h4, by simp only [Color.opp]; omega, h6⟩
  · exact ⟨h2, h1, h4, h3, by simp only [Color.opp]; omega, h6⟩

theorem BI.to {c : Color} {b : Board} {n : Nat} (h : BI b c n) : BoardInv b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases c <;> simp only [Color.opp] at *
  · exact ⟨h1, h2, h3, h4, by omega, h6⟩
  · exact ⟨h2, h1, h4, h3, by omega, h6⟩

theorem isPawn_of_ne {c : Color} {x : Option Piece} (h : ∀ k, x ≠ some ⟨c, k⟩) :
    isPawn x = (x == some ⟨c.opp, .pawn⟩) := by
  match x with
  | none => rfl
  | some ⟨c', k⟩ =>
    rcases eq_or_opp c c' with rfl | rfl
    · exact absurd rfl (h k)
    · cases k <;> simp [isPawn]

/-- A relocation keeps the invariant if the mover's counts and the facing pairs behave. -/
theorem BI.mv {b : Board} {c : Color} {n a : Nat} {s d : Sq} {k k' : Kind} (hI : BI b c n)
    (hs : b s = some ⟨c, k⟩) (hne : s ≠ d) (hd : ∀ k, b d ≠ some ⟨c, k⟩)
    (hK : b d ≠ some ⟨c.opp, .king⟩)
    (ho : num (mv b s d ⟨c, k'⟩) c .king = num b c .king ∧
      num (mv b s d ⟨c, k'⟩) c .pawn + a = num b c .pawn ∧
      excess (mv b s d ⟨c, k'⟩) c ≤ excess b c + a)
    (hf : facing b ≤ facing (mv b s d ⟨c, k'⟩) + (b d).isSome.toNat + (isPawn (b d)).toNat + n)
    (hr : k' = .pawn → 1 ≤ rank d ∧ rank d ≤ 6) : BI (mv b s d ⟨c, k'⟩) c 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  obtain ⟨o1, o2, o3⟩ := ho
  obtain ⟨p1, p2, p3⟩ := mv_opp (q := ⟨c, k'⟩) rfl (opp_ne c)
    (fun k' e => opp_ne c (by
      rw [hs] at e; injection e with e; injection e with e _; exact e.symm)) hne hK
  have hm := mv_men (b := b) (s := s) (q := ⟨c, k'⟩) (by rw [hs]; rfl) hne
  rw [isPawn_of_ne hd] at hf
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro u c' hu
  by_cases e1 : u = d
  · subst e1
    rw [mv_dst] at hu
    cases hu
    exact hr rfl
  · by_cases e2 : u = s
    · subst e2; rw [mv_src _ _ hne] at hu; cases hu
    · rw [mv_ne _ _ e2 e1] at hu
      exact h6 u c' hu

/-- Deleting an enemy pawn leaves one unit of slack. -/
theorem BI.rm {b : Board} {c : Color} {s : Sq} (hI : BI b c 0)
    (hs : b s = some ⟨c.opp, .pawn⟩) : BI (setSq b s none) c 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  obtain ⟨a1, a2, a3, a4⟩ := rm_pawn hs c
  obtain ⟨b1, b2, b3, -⟩ := rm_pawn hs c.opp
  have hf := facing_remove b s (v := none) rfl
  simp only [(opp_ne c).symm, decide_false, decide_true, Bool.toNat_false, Bool.toNat_true] at a2 b2
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro u c' hu
  by_cases e : u = s
  · subst e; rw [setSq_same] at hu; cases hu
  · rw [setSq_ne _ _ e] at hu; exact h6 u c' hu

theorem facing_replace (b : Board) (s : Sq) (v : Option Piece) :
    facing b ≤ facing (setSq b s v) + (isPawn (b s)).toNat := by
  cases h : isPawn (b s) with
  | false => exact Nat.le_trans (facing_add b s v h) (by simp)
  | true =>
    have h1 := facing_remove b s (v := none) rfl
    have h2 := facing_add (setSq b s none) s v (by rw [setSq_same]; rfl)
    have e : setSq (setSq b s none) s v = setSq b s v := by
      funext t; simp only [setSq]; split <;> rfl
    rw [e] at h2
    simp only [Bool.toNat_true]
    omega

/-- Any relocation loses at most one pair for each pawn it lifts or captures. -/
theorem facing_mv (b : Board) {s d : Sq} (q : Piece) (hne : s ≠ d) :
    facing b ≤ facing (mv b s d q) + (isPawn (b s)).toNat + (isPawn (b d)).toNat := by
  have h1 := facing_replace b s none
  have h2 := facing_replace (setSq b s none) d (some q)
  rw [setSq_ne _ _ hne.symm] at h2
  unfold mv
  omega

theorem isPawn_pawn (c : Color) : isPawn (some ⟨c, .pawn⟩) = true := rfl
theorem isPawn_ne {c : Color} {k : Kind} (h : k ≠ .pawn) : isPawn (some ⟨c, k⟩) = false := by
  cases k <;> first | rfl | exact absurd rfl h

theorem promo_ne {k : Kind} (h : isPromo (some k) = true) : k ≠ .pawn := by
  rintro rfl; cases h

/-- A pawn advancing one square keeps all pairs. -/
theorem facing_push {b : Board} {c : Color} {s d : Sq} {k : Kind}
    (hs : b s = some ⟨c, .pawn⟩) (hd : b d = none) (h : shift s (0, fwd c) = some d)
    (hk : Arrives c d k) :
    facing (mv b s d ⟨c, k⟩) = facing b := by
  rw [shift_eq] at h
  have hne : s ≠ d := by
    rintro rfl; rw [hs] at hd; cases hd
  have hsrc := mv_src b ⟨c, k⟩ hne
  have hdst := mv_dst b s d ⟨c, k⟩
  have hoff : ∀ u, u ≠ s → u ≠ d → mv b s d ⟨c, k⟩ u = b u := fun u h1 h2 => mv_ne _ _ h1 h2
  have hpd : isPawn (b d) = false := by rw [hd]; rfl
  have hps : isPawn (mv b s d ⟨c, k⟩ s) = false := by rw [hsrc]; rfl
  cases c with
  | white =>
    simp only [fwd] at h
    rcases hk with ⟨rfl, hl⟩ | ⟨hp, hl⟩
    · exact facing_swap (by omega) (by omega) hoff
        (.inl ⟨by rw [hsrc, hd], hpd, by rw [hdst, hs]⟩)
    · simp only [lastRank] at hl
      exact facing_white_last (by omega) (by omega) (by omega) hoff hs hpd hps
        (by rw [hdst]; exact isPawn_ne (promo_ne hp))
  | black =>
    simp only [fwd] at h
    have hoff' := fun u h1 h2 => hoff u h2 h1
    rcases hk with ⟨rfl, hl⟩ | ⟨hp, hl⟩
    · exact facing_swap (by omega) (by omega) hoff'
        (.inr ⟨by rw [hsrc, hd], hpd, by rw [hdst, hs]⟩)
    · simp only [lastRank] at hl
      exact facing_black_last (by omega) (by omega) (by omega) hoff' hs hpd
        (by rw [hdst]; exact isPawn_ne (promo_ne hp)) hps

theorem own_of {b : Board} {s d : Sq} {c : Color} {k : Kind} (hs : b s = some ⟨c, .pawn⟩)
    (hne : s ≠ d) (hd : ∀ k', b d ≠ some ⟨c, k'⟩) (hk : Arrives c d k) :
    ∃ a, num (mv b s d ⟨c, k⟩) c .king = num b c .king ∧
      num (mv b s d ⟨c, k⟩) c .pawn + a = num b c .pawn ∧
      excess (mv b s d ⟨c, k⟩) c ≤ excess b c + a := by
  rcases hk with ⟨rfl, -⟩ | ⟨hk, -⟩
  · exact ⟨0, mv_own hs hne hd nofun⟩
  · exact ⟨1, mv_promo hs hne hd hk⟩

theorem arrive_rank {c : Color} {s d : Sq} {k : Kind} {f : Int} (hr : 1 ≤ rank s ∧ rank s ≤ 6)
    (h : shift s (f, fwd c) = some d) (hk : Arrives c d k) :
    k = .pawn → 1 ≤ rank d ∧ rank d ≤ 6 := by
  intro e
  rcases hk with ⟨-, hl⟩ | ⟨hp, -⟩
  · rw [shift_eq] at h
    cases c <;> simp only [fwd, lastRank] at h hl <;> omega
  · exact absurd e (promo_ne hp)

theorem shape_board {b b' : Board} {c : Color} {src dst : Sq} (hB : BoardInv b)
    (h : Shape b b' c src dst) (hd : ∀ k, b dst ≠ some ⟨c, k⟩)
    (hK : b dst ≠ some ⟨c.opp, .king⟩) : BoardInv b' := by
  have hI := BI.of c hB
  have hne := h.ne hd
  cases h with
  | plain k hk hs hdark e =>
    subst e
    have hf := facing_mv b ⟨c, k⟩ hne
    rw [hs, isPawn_ne hk] at hf
    simp only [Bool.toNat_false] at hf
    exact (hI.mv (a := 0) hs hne hd hK (mv_own hs hne hd hdark) (by omega)
      (fun e => absurd e hk)).to
  | castle r t hs hd0 hr ht h1 h2 h3 h4 h5 hrd htd e =>
    subst e
    have hf := facing_mv b ⟨c, .king⟩ hne
    rw [hs, isPawn_ne (by decide)] at hf
    simp only [Bool.toNat_false] at hf
    have hJ := hI.mv (a := 0) hs hne hd hK (mv_own hs hne hd nofun) (by omega) nofun
    have hrs : r ≠ src := by rintro rfl; rw [hs] at hr; cases hr
    have hrt : r ≠ t := by rintro rfl; rw [hr] at ht; cases ht
    have hr' : mv b src dst ⟨c, .king⟩ r = some ⟨c, .rook⟩ := by rw [mv_ne _ _ hrs hrd, hr]
    have hts : t ≠ src := by rintro rfl; rw [hs] at ht; cases ht
    have ht' : mv b src dst ⟨c, .king⟩ t = none := by rw [mv_ne _ _ hts htd, ht]
    have hd' : ∀ x, mv b src dst ⟨c, .king⟩ t ≠ some x := by intro x; rw [ht']; nofun
    have hf := facing_mv (mv b src dst ⟨c, .king⟩) ⟨c, .rook⟩ hrt
    rw [hr', isPawn_ne (by decide)] at hf
    simp only [Bool.toNat_false] at hf
    exact (hJ.mv (a := 0) hr' hrt (fun _ => hd' _) (hd' _)
      (mv_own hr' hrt (fun _ => hd' _) nofun) (by omega) nofun).to
  | push k hs hd0 h hk e =>
    subst e
    have hr := hI.ranks _ _ hs
    obtain ⟨a, ho⟩ := own_of hs hne hd hk
    have hf := facing_push hs hd0 h hk
    exact (hI.mv hs hne hd hK ho (by omega) (arrive_rank hr h hk)).to
  | double mid hs hd0 hm hr h1 h2 e =>
    subst e
    have hsm : src ≠ mid := by rintro rfl; rw [hs] at hm; cases hm
    have h1' := h1
    have h2' := h2
    rw [shift_eq] at h1' h2'
    simp only at h1' h2'
    have hmd : mid ≠ dst := by
      rintro rfl
      cases c <;> simp only [fwd] at h1' h2' <;> omega
    have hr' := hI.ranks _ _ hs
    have hrd : 1 ≤ rank dst ∧ rank dst ≤ 6 := by
      cases c <;> simp only [fwd, pawnRank] at h1' h2' hr <;> omega
    have hrm : 1 ≤ rank mid ∧ rank mid ≤ 6 := by
      cases c <;> simp only [fwd, pawnRank] at h1' h2' hr <;> omega
    have harr : ∀ u, 1 ≤ rank u ∧ rank u ≤ 6 → Arrives c u .pawn := by
      intro u hu
      refine .inl ⟨rfl, ?_⟩
      cases c <;> simp only [lastRank] <;> omega
    have f1 := facing_push hs hm h1 (harr _ hrm)
    have h3 : shift mid (0, fwd c) = some dst := by
      rw [shift_eq]
      simp only
      omega
    have f2 := facing_push (b := mv b src mid ⟨c, .pawn⟩) (mv_dst ..)
      (by rw [mv_ne _ _ hne.symm hmd.symm, hd0]) h3 (harr _ hrd)
    have e : mv (mv b src mid ⟨c, .pawn⟩) mid dst ⟨c, .pawn⟩ = mv b src dst ⟨c, .pawn⟩ := by
      funext u
      simp only [mv, setSq]
      by_cases e1 : u = dst
      · simp [e1]
      · by_cases e2 : u = mid
        · subst e2; simp [e1, hm]
        · simp [e1, e2]
    rw [e] at f2
    exact (hI.mv (a := 0) hs hne hd hK (mv_own hs hne hd nofun) (by omega) (fun _ => hrd)).to
  | capture k k' hs hd0 h hk e =>
    subst e
    have hr := hI.ranks _ _ hs
    obtain ⟨a, ho⟩ := own_of hs hne hd hk
    have hf := facing_mv b ⟨c, k⟩ hne
    rw [hs, isPawn_pawn] at hf
    have hsome : (b dst).isSome = true := by rw [hd0]; rfl
    refine (hI.mv hs hne hd hK ho ?_ ?_).to
    · rw [hsome]; simp only [Bool.toNat_true] at *; omega
    · rcases h with h | h
      · exact arrive_rank hr h hk
      · exact arrive_rank hr h hk
  | enPassant cap hs hd0 hc h hr0 e =>
    subst e
    have hr := hI.ranks _ _ hs
    have hJ := hI.rm hc
    have hsc : src ≠ cap := by
      rintro rfl; rw [hs] at hc; exact opp_ne c (by cases c <;> cases hc)
    have hdc : dst ≠ cap := by rintro rfl; rw [hd0] at hc; cases hc
    have hs' : setSq b cap none src = some ⟨c, .pawn⟩ := by rw [setSq_ne _ _ hsc, hs]
    have hd0' : setSq b cap none dst = none := by rw [setSq_ne _ _ hdc, hd0]
    have hd' : ∀ x, setSq b cap none dst ≠ some x := by intro x; rw [hd0']; nofun
    have hf := facing_mv (setSq b cap none) ⟨c, .pawn⟩ hne
    rw [hs', isPawn_pawn] at hf
    simp only [Bool.toNat_true] at hf
    refine (hJ.mv (a := 0) hs' hne (fun _ => hd' _) (hd' _)
      (mv_own hs' hne (fun _ => hd' _) nofun) (by omega) ?_).to
    have hk : Arrives c dst .pawn := .inl ⟨rfl, hr0⟩
    rcases h with h | h
    · exact arrive_rank hr h hk
    · exact arrive_rank hr h hk

/-! ## Castling rights -/

/-- A man other than a pawn stays put unless a move or a castling rook touches its square. -/
theorem shape_keep {b b' : Board} {c c' : Color} {k : Kind} {src dst x : Sq}
    (h : Shape b b' c src dst) (hx : b x = some ⟨c', k⟩) (hk : k ≠ .pawn)
    (h1 : x ≠ src) (h2 : x ≠ dst)
    (h3 : ¬(file src = 4 ∧ rank src = homeRank c ∧ rank x = homeRank c)) :
    b' x = some ⟨c', k⟩ := by
  cases h with
  | plain _ _ _ _ e => rw [e, mv_ne _ _ h1 h2, hx]
  | push _ _ _ _ _ e => rw [e, mv_ne _ _ h1 h2, hx]
  | double _ _ _ _ _ _ _ e => rw [e, mv_ne _ _ h1 h2, hx]
  | capture _ _ _ _ _ _ e => rw [e, mv_ne _ _ h1 h2, hx]
  | castle r t _ _ _ _ a1 a2 _ a4 a5 _ _ e =>
    have hr : x ≠ r := by rintro rfl; exact h3 ⟨a1, a2, a4⟩
    have ht : x ≠ t := by rintro rfl; exact h3 ⟨a1, a2, a5⟩
    rw [e, mv_ne _ _ hr ht, mv_ne _ _ h1 h2, hx]
  | enPassant cap _ _ hc _ _ e =>
    have hc' : x ≠ cap := by
      rintro rfl; rw [hc] at hx; cases hx; exact hk rfl
    rw [e, mv_ne _ _ h1 h2, setSq_ne _ _ hc', hx]

theorem step_castling {p : Position} {m : Move} (hI : Inv p)
    (h : Shape p.board (moveBoard p m) p.turn m.src m.dst) : CastlingInv (apply p m) := by
  have key : ∀ (x : Sq) (c' : Color) (k : Kind), p.board x = some ⟨c', k⟩ → k ≠ .pawn →
      m.src.val ≠ x.val → m.dst.val ≠ x.val →
      ¬(file m.src = 4 ∧ rank m.src = homeRank p.turn ∧ rank x = homeRank p.turn) →
      moveBoard p m x = some ⟨c', k⟩ := fun x c' k hx hk h1 h2 h3 =>
    shape_keep h hx hk (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl)) h3
  have far : ∀ (x : Sq) (n : Nat), rank x = n → m.src.val ≠ 8 * n + 4 →
      ¬(file m.src = 4 ∧ rank m.src = homeRank p.turn ∧ rank x = homeRank p.turn) := by
    intro x n hx hn ⟨a, b, c⟩
    unfold file rank at *
    omega
  constructor
  · intro hc
    simp only [apply, newCastling, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hc
    obtain ⟨⟨hc, a1, a2⟩, a3, a4⟩ := hc
    obtain ⟨k1, k2⟩ := hI.castling.wk hc
    exact ⟨key 4 _ _ k1 (by decide) a1 a2 (far 4 0 rfl a1),
      key 7 _ _ k2 (by decide) a3 a4 (far 7 0 rfl a1)⟩
  · intro hc
    simp only [apply, newCastling, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hc
    obtain ⟨⟨hc, a1, a2⟩, a3, a4⟩ := hc
    obtain ⟨k1, k2⟩ := hI.castling.wq hc
    exact ⟨key 4 _ _ k1 (by decide) a1 a2 (far 4 0 rfl a1),
      key 0 _ _ k2 (by decide) a3 a4 (far 0 0 rfl a1)⟩
  · intro hc
    simp only [apply, newCastling, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hc
    obtain ⟨⟨hc, a1, a2⟩, a3, a4⟩ := hc
    obtain ⟨k1, k2⟩ := hI.castling.bk hc
    exact ⟨key 60 _ _ k1 (by decide) a1 a2 (far 60 7 rfl a1),
      key 63 _ _ k2 (by decide) a3 a4 (far 63 7 rfl a1)⟩
  · intro hc
    simp only [apply, newCastling, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hc
    obtain ⟨⟨hc, a1, a2⟩, a3, a4⟩ := hc
    obtain ⟨k1, k2⟩ := hI.castling.bq hc
    exact ⟨key 60 _ _ k1 (by decide) a1 a2 (far 60 7 rfl a1),
      key 56 _ _ k2 (by decide) a3 a4 (far 56 7 rfl a1)⟩

/-! ## En passant -/

theorem step_ep {p : Position} {m : Move}
    (h : Shape p.board (moveBoard p m) p.turn m.src m.dst) : EpInv (apply p m) := by
  intro t ht
  simp only [apply] at ht
  unfold newEp at ht
  split at ht
  case isFalse => cases ht
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
  obtain ⟨⟨hs, hdbl⟩, dir, hdir, hside⟩ := hc
  rw [Option.any_eq_true] at hside
  obtain ⟨side, hs1, hs2⟩ := hside
  rw [beq_iff_eq] at hs2
  simp only [apply, opp_opp]
  have hd2 := hdbl
  rw [shift_eq] at hd2
  simp only at hd2
  have hsd : m.src ≠ m.dst := shift_ne hdbl (.inr (by cases p.turn <;> decide))
  have hone : ∀ f : Int, shift m.src (f, fwd p.turn) ≠ some m.dst := by
    intro f e
    rw [shift_eq] at e
    simp only at e
    have : fwd p.turn = 1 ∨ fwd p.turn = -1 := by cases p.turn <;> decide
    omega
  cases h with
  | plain k hk hs' => rw [hs] at hs'; cases hs'; exact absurd rfl hk
  | castle _ _ hs' => rw [hs] at hs'; cases hs'
  | push _ _ _ h => exact absurd h (hone 0)
  | capture _ _ _ _ h => rcases h with h | h <;> exact absurd h (hone _)
  | enPassant _ _ _ _ h => rcases h with h | h <;> exact absurd h (hone _)
  | double mid _ hd0 hm hr h1 h2 e =>
    rw [h1] at ht
    cases ht
    have hms : t ≠ m.src := (shift_ne h1 (.inr (by cases p.turn <;> decide))).symm
    have hmd : t ≠ m.dst := by
      rintro e; rw [e] at h1; exact hone 0 h1
    have hss : side ≠ m.src := by
      rintro rfl
      rw [hs] at hs2
      exact opp_ne p.turn (by cases hc : p.turn <;> rw [hc] at hs2 <;> cases hs2)
    have hsd' : side ≠ m.dst := by rintro rfl; rw [hd0] at hs2; cases hs2
    rw [e]
    refine ⟨by rw [mv_ne _ _ hms hmd, hm], m.src, m.dst, side, hr, h1, hdbl, mv_src _ _ hsd,
      mv_dst .., ?_, by rw [mv_ne _ _ hss hsd', hs2]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdir
    rcases hdir with rfl | rfl
    · exact .inl hs1
    · exact .inr hs1

/-! ## Main theorem -/

theorem inv_step {p : Position} {m : Move} (hI : Inv p) (h : legal p m = true) :
    Inv (apply p m) := by
  unfold legal at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp, hsafe⟩ := h
  obtain ⟨hsh, hd⟩ := shape hI hp
  exact ⟨shape_board hI.board hsh hd (not_king hI hp _), by simpa [apply, opp_opp] using hsafe,
    step_castling hI hsh, step_ep hsh⟩

theorem inv_initial : Inv initial := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩, by decide +kernel, ⟨?_, ?_, ?_, ?_⟩, nofun⟩
  · have h : ∀ s : Sq, isPawn (initialBoard s) = true → 1 ≤ rank s ∧ rank s ≤ 6 := by
      decide +kernel
    intro s c hs
    exact h s (by rw [show initialBoard s = _ from hs]; rfl)
  all_goals (intro _; decide +kernel)

/-- Every reachable position satisfies the invariant. -/
theorem reachable_inv {p : Position} (h : Reachable p) : Inv p := by
  induction h with
  | start => exact inv_initial
  | step _ hl ih => exact inv_step ih hl

end Chess
