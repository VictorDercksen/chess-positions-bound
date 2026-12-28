import ChessBound.CheckExact
/-!
# Reachable positions: at most one checker, or an exact double check pattern

`reachable_S1_or_S2 DK`: in a reachable position either at most one man checks the king of the side to move
(`S1`), or the board shows one of the finitely many patterns `pats DK K` and its two men are the only checkers
(`S2`). Sliders further away than `DK` are ignored in both; `DK` is arbitrary.
-/

namespace Chess.DC

theorem seen_seen (c : Color) (b : Board) : seen c (seen c b) = b := by
  funext s; unfold seen; rw [side_side]

/-- The source square discovers `x`, and the man on the target square gives check. -/
theorem moved_found {p : Position} {m : Move} (hI : Inv p) (hl : legal p m = true) {k x : Sq}
    (hk : moveBoard p m k = some ⟨p.turn.opp, .king⟩)
    (hx : Via (moveBoard p m) p.turn k m.src x)
    (hy : atkFrom (moveBoard p m) p.turn k m.dst = true) (hne : x ≠ m.dst) :
    Found (seen p.turn (moveBoard p m)) p.turn (side p.turn k) (side p.turn x) (side p.turn m.dst) := by
  unfold legal at hl
  rw [Bool.and_eq_true] at hl
  obtain ⟨hsh, hd⟩ := shape hI hl.1
  have hs : kingSafe (moveBoard p m) p.turn = true := hl.2
  have hp := hl.1
  have hdelta : ∀ kd, moveBoard p m = mv p.board m.src m.dst ⟨p.turn, kd⟩ →
      attacked p.board p.turn k = false ∧
      (∀ u, p.board u ≠ none → moveBoard p m u = none → u = m.src) := by
    intro kd e
    have hD := delta_mv p.board m.src m.dst p.turn kd
    rw [← e] at hD
    exact ⟨hD.king hI.safe hk, hD.gone⟩
  have hxs := hx.seen
  have hhit : ∀ kd, moveBoard p m m.dst = some ⟨p.turn, kd⟩ →
      Hits (seen p.turn (moveBoard p m)) .white (side p.turn k) (side p.turn m.dst) kd := by
    intro kd e
    obtain ⟨kd', g1, g2⟩ := atkFrom_spec hy
    rw [e] at g1; cases g1
    exact g2.seen
  have hq' : ∀ kd, moveBoard p m m.dst = some ⟨p.turn, kd⟩ →
      seen p.turn (moveBoard p m) (side p.turn m.dst) = some ⟨p.turn, kd⟩ := by
    intro kd e; rw [seen_side]; exact e
  have hne' : side p.turn x ≠ side p.turn m.dst := fun h => hne (side_inj h)
  have hstep : ∀ (t : Int) (v : Int), shift m.src (t, v * fwd p.turn) = some m.dst →
      shift (side p.turn m.src) (t, v) = some (side p.turn m.dst) := by
    intro t v h
    have := (shift_side (c := p.turn)).2 h
    rwa [show dirS p.turn (t, v * fwd p.turn) = (t, v) by
      simp only [dirS, Int.mul_left_comm, fwd_sq, Int.mul_one]] at this
  -- a pawn step, with or without promotion
  have pawn : ∀ kd, moveBoard p m m.dst = some ⟨p.turn, kd⟩ → Arrives p.turn m.dst kd →
      (∃ u, Unit3 u ∧ shift m.src (u, fwd p.turn) = some m.dst) →
      Found (seen p.turn (moveBoard p m)) p.turn (side p.turn k) (side p.turn x)
        (side p.turn m.dst) := by
    rintro kd e hk ⟨u, hu, ho⟩
    have ho' := hstep u 1 (by rw [Int.one_mul]; exact ho)
    rcases hk with ⟨rfl, -⟩ | ⟨h1, h2⟩
    · exact found_pawn hxs (hq' _ e) (hhit _ e) (.inl ⟨u, hu, ho'⟩)
    · have h7 : rank (side p.turn m.dst) = 7 := by
        have := rank_side p.turn m.dst
        rw [lastRank_seven h2] at this; omega
      refine found_promo hxs hne' (hq' _ e) (hhit _ e) ?_ ?_ h7 ⟨u, hu, ho'⟩ <;>
        (rintro rfl; cases h1)
  cases hsh with
  | plain kd hkd hsrc _ e =>
    obtain ⟨h0, hg⟩ := hdelta _ e
    have hq : moveBoard p m m.dst = some ⟨p.turn, kd⟩ := by rw [e, mv_dst]
    have hking : kd ≠ .king := by
      rintro rfl; exact no_king_check hs hk hy hq
    have hns : ∀ kx d n j, Slid kx d → LineAt (seen p.turn (moveBoard p m)) (side p.turn k)
        (side p.turn x) d n → 1 ≤ j → j < n →
        shift (side p.turn k) (j * d.1, j * d.2) = some (side p.turn m.src) → ¬Slid kd d := by
      intro kx d n j _ h1 h2 h3 h4 h5
      have h1 := h1.seen p.turn
      rw [seen_seen, side_side, side_side] at h1
      refine src_not_slide h0 hg h1 h2 h3 ?_ hsrc (h5.seen p.turn)
      rw [← dirS_mul]
      have := (shift_side (c := p.turn)).2 h4
      rwa [side_side, side_side] at this
    unfold pseudoLegal at hp
    simp only [hsrc, Bool.and_eq_true] at hp
    have hline : ∀ (ds : List (Int × Int)), (∀ d ∈ ds, dirS p.turn d ∈ ds) →
        slideOk p.board ds m.src m.dst = true → ∃ d ∈ ds, ∃ i : Int, 1 ≤ i ∧
          shift (side p.turn m.src) (i * d.1, i * d.2) = some (side p.turn m.dst) := by
      intro ds h1 h2
      obtain ⟨d, hd, i, h3, h4, -⟩ := slideOk_spec h2
      refine ⟨_, h1 d hd, i, h3.1, ?_⟩
      rw [← dirS_mul]; exact shift_side.2 h4
    cases kd with
    | pawn => exact absurd rfl hkd
    | king => exact absurd rfl hking
    | knight =>
      have h2 := hp.2
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h2
      obtain ⟨-, d, hd, h2⟩ := h2
      exact found_knight hxs (hq' _ hq) (hhit _ hq) ⟨_, dirS_knight p.turn d hd, shift_side.2 h2⟩
    | bishop =>
      have h2 := hp.2
      simp only [Bool.and_eq_true] at h2
      exact found_slider hxs (hq' _ hq) (hhit _ hq) hns
        (.inl ⟨rfl, hline _ (dirS_bishop p.turn) h2.2⟩)
    | rook =>
      have h2 := hp.2
      simp only [Bool.and_eq_true] at h2
      exact found_slider hxs (hq' _ hq) (hhit _ hq) hns
        (.inr ⟨rfl, hline _ (dirS_rook p.turn) h2.2⟩)
    | queen =>
      -- a queen on the source square would have attacked the king
      obtain ⟨kx, d, n, j, -, a2, a3, a4, a5, a6⟩ := hx
      refine absurd ?_ (src_not_slide h0 hg a3 a4 a5 a6 hsrc)
      exact (List.mem_append.1 a2.king).elim (fun h => .inl ⟨.inr rfl, h⟩) (fun h => .inr ⟨.inr rfl, h⟩)
  | push kd _ _ h hk e =>
    exact pawn kd (by rw [e, mv_dst]) hk ⟨0, .inr (.inl rfl), h⟩
  | double _ _ _ _ _ _ h e =>
    have hq : moveBoard p m m.dst = some ⟨p.turn, .pawn⟩ := by rw [e, mv_dst]
    exact found_pawn hxs (hq' _ hq) (hhit _ hq) (.inr (hstep 0 2 h))
  | capture kd _ _ _ h hk e =>
    refine pawn kd (by rw [e, mv_dst]) hk ?_
    exact h.elim (fun h => ⟨1, .inr (.inr rfl), h⟩) (fun h => ⟨-1, .inl rfl, h⟩)
  | enPassant cap _ _ _ h hr e =>
    refine pawn .pawn (by rw [e, mv_dst]) (.inl ⟨rfl, hr⟩) ?_
    exact h.elim (fun h => ⟨1, .inr (.inr rfl), h⟩) (fun h => ⟨-1, .inl rfl, h⟩)
  | castle r t _ _ _ _ _ _ _ _ _ hrd htd e =>
    have hq : moveBoard p m m.dst = some ⟨p.turn, .king⟩ := by
      rw [e, mv_ne _ _ hrd.symm htd.symm, mv_dst]
    exact absurd hq (no_king_check hs hk hy)

/-- Two different checkers form an exact pattern, in one of the two orders. -/
theorem exact_step {p : Position} {m : Move} (hI : Inv p) (hl : legal p m = true) {k x y : Sq}
    (hk : moveBoard p m k = some ⟨p.turn.opp, .king⟩)
    (hx : atkFrom (moveBoard p m) p.turn k x = true)
    (hy : atkFrom (moveBoard p m) p.turn k y = true) (hne : x ≠ y) :
    Found (seen p.turn (moveBoard p m)) p.turn (side p.turn k) (side p.turn x) (side p.turn y) ∨
    Found (seen p.turn (moveBoard p m)) p.turn (side p.turn k) (side p.turn y) (side p.turn x) := by
  rcases checker_cases hI hl hk with ⟨t, h⟩ | h | ⟨cap, h1, h2, h3, h4, h5, -, h⟩
  · exact absurd ((h x hx).trans (h y hy).symm) hne
  · rcases h.pair hx hy hne with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inr (moved_found hI hl hk h hx hne.symm)
    · exact .inl (moved_found hI hl hk h hy hne)
    · exact h.elim
    · exact h.elim
  · have hr := ep_rank hI (by unfold legal at hl; simp at hl; exact hl.1) h1 h2 h3
    have hr' : rankOf p.turn cap = 4 := by
      rw [← hr]; unfold rankOf; rw [h5]
    have r1 : rank (side p.turn m.src) = 4 := by have := rank_side p.turn m.src; omega
    have r2 : rank (side p.turn cap) = 4 := by have := rank_side p.turn cap; omega
    have hadj : (file cap : Int) = file m.src + 1 ∨ (file cap : Int) = file m.src - 1 := by
      rcases h3 with h | h <;> rw [shift_eq] at h <;> simp only at h <;> omega
    have hadj' : (file (side p.turn cap) : Int) = file (side p.turn m.src) + 1 ∨
        (file (side p.turn cap) : Int) = file (side p.turn m.src) - 1 := by
      rw [file_side, file_side]; exact hadj
    rcases h.pair hx hy hne with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨-, g1, g2⟩ | ⟨-, g1, g2⟩
    · exact .inr (moved_found hI hl hk h hx hne.symm)
    · exact .inl (moved_found hI hl hk h hy hne)
    · exact found_ep g1.seen g2.seen (fun h => hne (side_inj h)) r1 r2 hadj'
    · exact (found_ep g1.seen g2.seen (fun h => hne (side_inj h).symm) r1 r2 hadj').symm

/-! ## The distance -/

theorem distK_side (c : Color) (k x : Sq) : distK (side c k) (side c x) = distK k x := by
  unfold distK
  rw [file_side, file_side, rank_side, rank_side]
  have h1 := rank_lt k
  have h2 := rank_lt x
  cases c <;> simp only [rankOf]
  congr 1
  omega

theorem Pat.kx_slider (q : Pat) : ∀ kd ∈ q.kx, kd ≠ .knight ∧ kd ≠ .pawn := by
  obtain ⟨ty, x, y⟩ := q
  cases ty <;> simp [Pat.kx]

theorem kindsAt_cases (K Y : Sq) : kindsAt K Y = [.rook, .queen] ∨ kindsAt K Y = [.bishop, .queen] ∨
    kindsAt K Y = [.knight] := by
  unfold kindsAt
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem Pat.ky_cases (K : Sq) (q : Pat) : q.ky K = [.knight] ∨ q.ky K = [.pawn] ∨
    ∀ kd ∈ q.ky K, kd ≠ .knight ∧ kd ≠ .pawn := by
  obtain ⟨ty, x, y⟩ := q
  have h : kindsAt K y = [.knight] ∨ kindsAt K y = [.pawn] ∨
      ∀ kd ∈ kindsAt K y, kd ≠ .knight ∧ kd ≠ .pawn := by
    rcases kindsAt_cases K y with h | h | h <;> rw [h]
    · exact .inr (.inr (by decide))
    · exact .inr (.inr (by decide))
    · exact .inl rfl
  cases ty
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inr (by simp [Pat.ky]))
  · exact .inr (.inr (by simp [Pat.ky]))
  · exact .inr (.inl rfl)
  · exact h
  · exact h
  · exact .inr (.inr (by simp [Pat.ky]))

theorem within_slider {b : Board} {DK : Nat} {k x : Sq} {c : Color} {kd : Kind}
    (h : within b DK k x = true) (hx : b x = some ⟨c, kd⟩) (hk : kd ≠ .knight ∧ kd ≠ .pawn) :
    distK k x ≤ DK := by
  unfold within at h
  rw [hx] at h
  simpa [hk.1, hk.2] using h

theorem near_of {b : Board} {c : Color} {k x y : Sq} {q : Pat} {DK : Nat}
    (hq : Shows (seen c b) c (side c k) q) (hx : q.x = side c x) (hy : q.y = side c y)
    (wx : within b DK k x = true) (wy : within b DK k y = true) : q.near DK (side c k) = true := by
  obtain ⟨-, ⟨kx, h1, h2⟩, ky, h3, h4⟩ := hq
  rw [hx, seen_side] at h2
  rw [hy, seen_side] at h4
  unfold Pat.near
  rw [hx, hy, distK_side, distK_side]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨within_slider wx h2 (q.kx_slider kx h1), ?_⟩
  rcases q.ky_cases (side c k) with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (within_slider wy h4 (h ky h3))

/-! ## The theorem -/

/-- At most one checker (sliders further than `DK` ignored). -/
def S1 (DK : Nat) (p : Position) : Prop := atKing p (oneCheck DK p.board p.turn.opp) = true

/-- An exact pattern of a double check, with no third checker (sliders further than `DK` ignored). -/
def S2 (DK : Nat) (p : Position) : Prop := atKing p (patCheck DK p.board p.turn.opp) = true

instance (n : Nat) (p : Position) : Decidable (S1 n p) := inferInstanceAs (Decidable (_ = _))
instance (n : Nat) (p : Position) : Decidable (S2 n p) := inferInstanceAs (Decidable (_ = _))

theorem patCheck_of {DK : Nat} {b : Board} {c : Color} {k x y : Sq}
    (hf : Found (seen c b) c (side c k) (side c x) (side c y))
    (wx : within b DK k x = true) (wy : within b DK k y = true)
    (hl : nearCheckers DK b c k = [x, y] ∨ nearCheckers DK b c k = [y, x]) :
    patCheck DK b c k = true := by
  obtain ⟨q, h1, h2, h3, h4⟩ := hf
  unfold patCheck
  rw [List.any_eq_true]
  refine ⟨q, List.mem_filter.2 ⟨h1, near_of h4 h2 h3 wx wy⟩, ?_⟩
  rw [Bool.and_eq_true, h2, h3, side_side, side_side, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  exact ⟨fits_iff.2 h4, hl⟩

/-- The exact rule for checks holds in every reachable position, for every `DK`. -/
theorem reachable_exact (DK : Nat) {p : Position} (h : Reachable p) : ExactCheck DK p := by
  cases h with
  | start =>
    apply atKing_of
    intro k hk
    rw [initial_king k hk]
    have h0 : checkers initial.board initial.turn.opp 4 = [] := no_check_initial
    unfold oneCheck nearCheckers
    rw [h0]; rfl
  | @step p m hp hl =>
    have hI := reachable_inv hp
    apply atKing_of
    intro k hk
    simp only [apply, opp_opp] at hk ⊢
    rw [Bool.or_eq_true]
    have hn : (nearCheckers DK (moveBoard p m) p.turn k).Nodup :=
      (checkers_nodup (moveBoard p m) p.turn k).sublist List.filter_sublist
    have hc : ∀ x ∈ nearCheckers DK (moveBoard p m) p.turn k,
        atkFrom (moveBoard p m) p.turn k x = true ∧ within (moveBoard p m) DK k x = true := by
      intro x hx
      exact ⟨mem_checkers.1 (List.mem_filter.1 hx).1, (List.mem_filter.1 hx).2⟩
    have h2 := length_le_two hn (fun x hx y hy z hz => by
      rcases checker_cases hI hl hk with ⟨t, h⟩ | h | ⟨cap, -, -, -, -, -, -, h⟩
      · exact .inl ((h x (hc x hx).1).trans (h y (hc y hy).1).symm)
      · exact h.three (hc x hx).1 (hc y hy).1 (hc z hz).1
      · exact h.three (hc x hx).1 (hc y hy).1 (hc z hz).1)
    generalize hL : nearCheckers DK (moveBoard p m) p.turn k = l at hn hc h2
    match l, hn, hc, h2 with
    | [], _, _, _ => left; unfold oneCheck; rw [hL]; rfl
    | [_], _, _, _ => left; unfold oneCheck; rw [hL]; rfl
    | [x, y], hn, hc, _ =>
      right
      have cx := hc x (by simp)
      have cy := hc y (by simp)
      rcases exact_step hI hl hk cx.1 cy.1 (by rintro rfl; simp at hn) with h | h
      · exact patCheck_of h cx.2 cy.2 (.inl hL)
      · exact patCheck_of h cy.2 cx.2 (.inr hL)
    | _ :: _ :: _ :: _, _, _, h2 => simp at h2

theorem king_unique {b : Board} {c : Color} (h : num b c .king = 1) {k k' : Sq}
    (hk : b k = some ⟨c, .king⟩) (hk' : b k' = some ⟨c, .king⟩) : k = k' := by
  unfold num cnt at h
  rw [List.countP_eq_length_filter, List.length_eq_one_iff] at h
  obtain ⟨a, h⟩ := h
  have m1 : k ∈ [a] := by rw [← h]; exact List.mem_filter.2 ⟨mem_allSq k, by simp [hk]⟩
  have m2 : k' ∈ [a] := by rw [← h]; exact List.mem_filter.2 ⟨mem_allSq k', by simp [hk']⟩
  rw [List.mem_singleton] at m1 m2
  rw [m1, m2]

theorem _root_.Chess.BoardInv.king_one {b : Board} (h : BoardInv b) (c : Color) : num b c .king = 1 := by
  cases c
  · exact h.whiteKing
  · exact h.blackKing

/-- **Rule 0.** A reachable position has at most one checker, or it shows an exact double check pattern
whose two men are the only checkers. Checkers are counted up to distance `DK`, for any `DK`. -/
theorem reachable_S1_or_S2 (DK : Nat) {p : Position} (h : Reachable p) : S1 DK p ∨ S2 DK p := by
  have hE := reachable_exact DK h
  have h1 := (reachable_inv h).board.king_one p.turn
  by_cases hS : S1 DK p
  · exact .inl hS
  · right
    apply atKing_of
    intro k hk
    have := atKing_spec hE hk
    rw [Bool.or_eq_true] at this
    refine this.resolve_left fun h2 => hS (atKing_of fun k' hk' => ?_)
    rw [← king_unique h1 hk hk']; exact h2

theorem reachable_S1_or_S2_three {p : Position} (h : Reachable p) : S1 3 p ∨ S2 3 p :=
  reachable_S1_or_S2 3 h

theorem reachable_S1_or_S2_five {p : Position} (h : Reachable p) : S1 5 p ∨ S2 5 p :=
  reachable_S1_or_S2 5 h

end Chess.DC
