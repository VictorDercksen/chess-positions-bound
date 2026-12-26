import ChessBound.Invariant
import ChessBound.Check
/-!
# At most one checker beside the king

The king of the side to move was not attacked before the last move. So a checker that did not move
is a slider, it was discovered through a square that the move emptied, and it stands at distance 2
or more on a line of the king (`old_checker`). The 16 near squares are not of this kind, so only the
man that moved can be a checker there.
-/

namespace Chess

/-! ## Attacks -/

/-- `x` is `n` steps from `k` in direction `d`, and the squares between are empty. -/
def LineAt (b : Board) (k x : Sq) (d : Int × Int) (n : Int) : Prop :=
  (1 ≤ n ∧ n ≤ 7) ∧ shift k (n * d.1, n * d.2) = some x ∧
    ∀ j : Int, 1 ≤ j → j < n → ∀ u, shift k (j * d.1, j * d.2) = some u → b u = none

/-- A man of kind `kd` slides in direction `d`. -/
def Slid (kd : Kind) (d : Int × Int) : Prop :=
  ((kd = .rook ∨ kd = .queen) ∧ d ∈ rookDirs) ∨ ((kd = .bishop ∨ kd = .queen) ∧ d ∈ bishopDirs)

/-- The ways in which a man of kind `kd` and color `c` on `x` attacks `k`. -/
def Hits (b : Board) (c : Color) (k x : Sq) (kd : Kind) : Prop :=
  (kd = .knight ∧ ∃ d ∈ knightDirs, shift k d = some x) ∨
  (kd = .king ∧ ∃ d ∈ kingDirs, shift k d = some x) ∨
  (kd = .pawn ∧ (shift k (1, -fwd c) = some x ∨ shift k (-1, -fwd c) = some x)) ∨
  ∃ d n, Slid kd d ∧ LineAt b k x d n

theorem line_of_slide {b : Board} {ds : List (Int × Int)} {k x : Sq}
    (h : slideOk b ds k x = true) : ∃ d ∈ ds, ∃ n, LineAt b k x d n := by
  obtain ⟨d, hd, n, h1, h2, h3⟩ := slideOk_spec h
  exact ⟨d, hd, n, h1, h2, h3⟩

theorem atkFrom_spec {b : Board} {c : Color} {k x : Sq} (h : atkFrom b c k x = true) :
    ∃ kd, b x = some ⟨c, kd⟩ ∧ Hits b c k x kd := by
  unfold atkFrom at h
  split at h
  · cases h
  rename_i c' kd hx
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  refine ⟨kd, hx, ?_⟩
  cases kd with
  | knight =>
    simp only [List.any_eq_true, beq_iff_eq] at h
    exact .inl ⟨rfl, h⟩
  | king =>
    simp only [List.any_eq_true, beq_iff_eq] at h
    exact .inr (.inl ⟨rfl, h⟩)
  | pawn =>
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    exact .inr (.inr (.inl ⟨rfl, h⟩))
  | rook =>
    obtain ⟨d, hd, n, hn⟩ := line_of_slide h
    exact .inr (.inr (.inr ⟨d, n, .inl ⟨.inl rfl, hd⟩, hn⟩))
  | bishop =>
    obtain ⟨d, hd, n, hn⟩ := line_of_slide h
    exact .inr (.inr (.inr ⟨d, n, .inr ⟨.inl rfl, hd⟩, hn⟩))
  | queen =>
    obtain ⟨d, hd, n, hn⟩ := line_of_slide h
    unfold kingDirs at hd
    rcases List.mem_append.1 hd with hd | hd
    · exact .inr (.inr (.inr ⟨d, n, .inl ⟨.inr rfl, hd⟩, hn⟩))
    · exact .inr (.inr (.inr ⟨d, n, .inr ⟨.inr rfl, hd⟩, hn⟩))

theorem LineAt.first {b : Board} {k x : Sq} {d : Int × Int} {n : Int} {v : Piece}
    (h : LineAt b k x d n) (hx : b x = some v) : firstMan b (ray k d) = some v :=
  firstMan_eq steps steps_sorted (mem_steps.mpr h.1) h.2.1 hx fun j hj hjk =>
    h.2.2 j (mem_steps.mp hj).1 hjk

/-- A man that hits a square attacks it in the sense of the rules. -/
theorem attacked_of {b : Board} {c : Color} {k x : Sq} {kd : Kind} (hx : b x = some ⟨c, kd⟩)
    (h : Hits b c k x kd) : attacked b c k = true := by
  unfold attacked
  simp only [Bool.or_eq_true, List.any_eq_true, Option.any_eq_true, beq_iff_eq]
  rcases h with ⟨rfl, d, hd, h⟩ | ⟨rfl, d, hd, h⟩ | ⟨rfl, h⟩ | ⟨d, n, hs, h⟩
  · exact .inl (.inl (.inl (.inl ⟨d, hd, x, h, hx⟩)))
  · exact .inl (.inl (.inl (.inr ⟨d, hd, x, h, hx⟩)))
  · rcases h with h | h
    · exact .inl (.inl (.inr ⟨_, by simp, x, h, hx⟩))
    · exact .inl (.inl (.inr ⟨_, by simp, x, h, hx⟩))
  · have hf := h.first hx
    rcases hs with ⟨hk, hd⟩ | ⟨hk, hd⟩
    · refine .inl (.inr ⟨d, hd, ?_⟩)
      rw [hf]; rcases hk with rfl | rfl <;> simp
    · refine .inr ⟨d, hd, ?_⟩
      rw [hf]; rcases hk with rfl | rfl <;> simp

theorem Slid.king {kd : Kind} {d : Int × Int} (h : Slid kd d) : d ∈ kingDirs := by
  unfold kingDirs
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

/-- A checker that already stood on its square was discovered: some square strictly between it and
the king was occupied before. -/
theorem old_checker {b b' : Board} {c : Color} {k x : Sq} (h0 : attacked b c k = false)
    (h : atkFrom b' c k x = true) (hx : b' x = b x) :
    ∃ kd d n, b' x = some ⟨c, kd⟩ ∧ Slid kd d ∧ LineAt b' k x d n ∧
      ∃ j s, 1 ≤ j ∧ j < n ∧ shift k (j * d.1, j * d.2) = some s ∧ b s ≠ none ∧ b' s = none := by
  obtain ⟨kd, hk, h⟩ := atkFrom_spec h
  have hb : ∀ kd', b' x = some ⟨c, kd'⟩ → ¬Hits b c k x kd' := by
    intro kd' h1 h2
    rw [attacked_of (hx ▸ h1) h2] at h0; cases h0
  rcases h with h | h | h | ⟨d, n, hs, hl⟩
  · exact absurd (.inl h) (hb _ hk)
  · exact absurd (.inr (.inl h)) (hb _ hk)
  · exact absurd (.inr (.inr (.inl h))) (hb _ hk)
  · refine ⟨kd, d, n, hk, hs, hl, ?_⟩
    apply Classical.byContradiction
    intro hne
    refine hb _ hk (.inr (.inr (.inr ⟨d, n, hs, hl.1, hl.2.1, ?_⟩)))
    intro j h1 h2 u hu
    apply Classical.byContradiction
    intro h3
    exact hne ⟨j, u, h1, h2, hu, h3, hl.2.2 j h1 h2 u hu⟩

theorem kingDirs_unit : ∀ d ∈ kingDirs, (-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2 ∧ d.2 ≤ 1) := by decide
theorem knightDirs_skew : ∀ d ∈ knightDirs,
    d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ d.1 ≠ d.2 ∧ d.1 ≠ -d.2 := by decide

/-- Squares at distance 2 or more on a line are not near. -/
theorem far_not_near {k x : Sq} {d : Int × Int} {n : Int} (hd : d ∈ kingDirs) (hn : 2 ≤ n)
    (h : shift k (n * d.1, n * d.2) = some x) : nearSq k x = false := by
  rw [Bool.eq_false_iff]
  intro hN
  unfold nearSq at hN
  simp only [List.any_eq_true, List.mem_append, beq_iff_eq] at hN
  obtain ⟨e, he, h2⟩ := hN
  rw [shift_eq] at h h2
  have h3 : ((-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1)) ∨
      (e.1 ≠ 0 ∧ e.2 ≠ 0 ∧ e.1 ≠ e.2 ∧ e.1 ≠ -e.2) :=
    he.imp (kingDirs_unit e) (knightDirs_skew e)
  simp only [kingDirs, rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h <;> omega

/-- The kings do not attack each other. -/
theorem no_king_check {b : Board} {c : Color} {k x : Sq} (hs : kingSafe b c = true)
    (hk : b k = some ⟨c.opp, .king⟩) (h : atkFrom b c k x = true) : b x ≠ some ⟨c, .king⟩ := by
  intro hx
  have h1 := kingSafe_spec hs hx
  obtain ⟨kd, h2, h3⟩ := atkFrom_spec h
  rw [hx] at h2
  cases h2
  rcases h3 with ⟨h, -⟩ | ⟨-, d, hd, h⟩ | ⟨h, -⟩ | ⟨d, n, h, -⟩
  · cases h
  · rw [attacked_of hk (.inr (.inl ⟨rfl, _, neg_mem_king d hd, shift_symm h⟩))] at h1; cases h1
  · cases h
  · rcases h with ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> cases h

/-! ## Squares changed by a move -/

theorem mv_old {b : Board} {s d u : Sq} {q : Piece} (h : mv b s d q u ≠ none) (hd : u ≠ d) :
    u ≠ s ∧ mv b s d q u = b u := by
  have hs : u ≠ s := by
    rintro rfl
    apply h
    rw [mv, setSq_ne _ _ hd, setSq_same]
  exact ⟨hs, mv_ne _ _ hs hd⟩

theorem mv_emptied {b : Board} {s d u : Sq} {q : Piece} (h1 : b u ≠ none)
    (h2 : mv b s d q u = none) : u = s := by
  apply Classical.byContradiction
  intro hs
  by_cases hd : u = d
  · subst hd; rw [mv_dst] at h2; cases h2
  · rw [mv_ne _ _ hs hd] at h2; exact h1 h2

/-- What a move does to single squares: `new` are the squares that receive a man of the mover,
`out` those that are emptied. -/
structure Delta (b b' : Board) (c : Color) (new out : Sq → Prop) : Prop where
  keep : ∀ u, b' u ≠ none → new u ∨ b' u = b u
  own : ∀ u, new u → ∃ kd, b' u = some ⟨c, kd⟩
  gone : ∀ u, b u ≠ none → b' u = none → out u

theorem delta_mv (b : Board) (s d : Sq) (c : Color) (kd : Kind) :
    Delta b (mv b s d ⟨c, kd⟩) c (· = d) (· = s) where
  keep u h := by
    by_cases hd : u = d
    · exact .inl hd
    · exact .inr (mv_old h hd).2
  own u h := ⟨kd, by rw [h, mv_dst]⟩
  gone _ h1 h2 := mv_emptied h1 h2

theorem delta_ep (b : Board) (cap s d : Sq) (c : Color) (kd : Kind) :
    Delta b (mv (setSq b cap none) s d ⟨c, kd⟩) c (· = d) (fun u => u = s ∨ u = cap) where
  keep u h := by
    by_cases hd : u = d
    · exact .inl hd
    · have h1 := (mv_old h hd).2
      by_cases hc : u = cap
      · rw [h1, hc, setSq_same] at h; exact absurd rfl h
      · right; rw [h1, setSq_ne _ _ hc]
  own u h := ⟨kd, by rw [h, mv_dst]⟩
  gone u h1 h2 := by
    by_cases hc : u = cap
    · exact .inr hc
    · exact .inl (mv_emptied (by rw [setSq_ne _ _ hc]; exact h1) h2)

theorem delta_castle (b : Board) {s d r t : Sq} (c : Color) (htd : t ≠ d) (hrd : r ≠ d) :
    Delta b (mv (mv b s d ⟨c, .king⟩) r t ⟨c, .rook⟩) c (fun u => u = d ∨ u = t)
      (fun u => u = s ∨ u = r) where
  keep u h := by
    by_cases ht : u = t
    · exact .inl (.inr ht)
    · have h1 := (mv_old h ht).2
      by_cases hd : u = d
      · exact .inl (.inl hd)
      · right; rw [h1] at h ⊢; exact (mv_old h hd).2
  own u h := by
    rcases h with rfl | rfl
    · exact ⟨.king, by rw [mv_ne _ _ hrd.symm htd.symm, mv_dst]⟩
    · exact ⟨.rook, mv_dst ..⟩
  gone u h1 h2 := by
    by_cases hr : u = r
    · exact .inr hr
    · refine .inl (mv_emptied h1 (?_ : mv b s d ⟨c, .king⟩ u = none))
      apply Classical.byContradiction
      intro h3
      exact hr (mv_emptied h3 h2)

/-- The king of the other side did not move, and it was not attacked before. -/
theorem Delta.king {b b' : Board} {c : Color} {new out : Sq → Prop} {k : Sq}
    (hD : Delta b b' c new out) (h0 : kingSafe b c.opp = true) (hk : b' k = some ⟨c.opp, .king⟩) :
    attacked b c k = false := by
  have : b k = some ⟨c.opp, .king⟩ := by
    rcases hD.keep k (by rw [hk]; simp) with h | h
    · obtain ⟨kd, h⟩ := hD.own k h
      rw [hk] at h
      exact absurd (by injection h with h; injection h) (opp_ne c)
    · rw [← h, hk]
  have := kingSafe_spec h0 this
  rwa [opp_opp] at this

/-- A checker is on a new square, or it is a slider discovered through an emptied square. -/
theorem Delta.checker {b b' : Board} {c : Color} {new out : Sq → Prop} {k x : Sq}
    (hD : Delta b b' c new out) (h0 : attacked b c k = false) (h : atkFrom b' c k x = true) :
    new x ∨ ∃ kd d n, b' x = some ⟨c, kd⟩ ∧ Slid kd d ∧ LineAt b' k x d n ∧
      ∃ j s, 1 ≤ j ∧ j < n ∧ shift k (j * d.1, j * d.2) = some s ∧ out s ∧ b' s = none := by
  obtain ⟨kd, hx, -⟩ := atkFrom_spec h
  rcases hD.keep x (by rw [hx]; simp) with h1 | h1
  · exact .inl h1
  · obtain ⟨kd, d, n, a1, a2, a3, j, s, a4, a5, a6, a7, a8⟩ := old_checker h0 h h1
    exact .inr ⟨kd, d, n, a1, a2, a3, j, s, a4, a5, a6, hD.gone s a7 a8, a8⟩

theorem Delta.near {b b' : Board} {c : Color} {new out : Sq → Prop} {k x : Sq}
    (hD : Delta b b' c new out) (h0 : attacked b c k = false) (h : atkFrom b' c k x = true)
    (hn : nearSq k x = true) : new x := by
  rcases hD.checker h0 h with h1 | ⟨kd, d, n, -, a2, a3, j, s, a4, a5, -⟩
  · exact h1
  · rw [far_not_near a2.king (by omega) a3.2.1] at hn; cases hn

/-! ## From squares to the conditions -/

theorem atKing_of {p : Position} {q : Sq → Bool}
    (h : ∀ k, p.board k = some ⟨p.turn, .king⟩ → q k = true) : atKing p q = true := by
  unfold atKing
  rw [List.all_eq_true]
  intro k _
  by_cases hk : p.board k = some ⟨p.turn, .king⟩
  · simp [h k hk]
  · simp [hk]

theorem atKing_spec {p : Position} {q : Sq → Bool} (h : atKing p q = true) {k : Sq}
    (hk : p.board k = some ⟨p.turn, .king⟩) : q k = true := by
  unfold atKing at h
  rw [List.all_eq_true] at h
  have := h k (mem_allSq k)
  simpa [hk] using this

theorem checkers_nodup (b : Board) (c : Color) (k : Sq) : (checkers b c k).Nodup :=
  allSq_nodup.sublist List.filter_sublist

theorem mem_checkers {b : Board} {c : Color} {k x : Sq} :
    x ∈ checkers b c k ↔ atkFrom b c k x = true := by
  simp [checkers, mem_allSq]

theorem length_le_one {α : Type} {l : List α} (hn : l.Nodup) (h : ∀ x ∈ l, ∀ y ∈ l, x = y) :
    l.length ≤ 1 := by
  match l, hn, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: l, hn, h =>
    rw [List.nodup_cons] at hn
    exact absurd (h x (by simp) y (by simp)) fun e => hn.1 (by simp [e])

theorem near_step {p : Position} {m : Move} (hI : Inv p)
    (hl : legal p m = true) {k x y : Sq}
    (hk : moveBoard p m k = some ⟨p.turn.opp, .king⟩)
    (hx : atkFrom (moveBoard p m) p.turn k x = true) (hy : atkFrom (moveBoard p m) p.turn k y = true)
    (hnx : nearSq k x = true) (hny : nearSq k y = true) : x = y := by
  unfold legal at hl
  rw [Bool.and_eq_true] at hl
  obtain ⟨hsh, hd⟩ := shape hI hl.1
  have hs : kingSafe (moveBoard p m) p.turn = true := hl.2
  have one : ∀ {out : Sq → Prop}, Delta p.board (moveBoard p m) p.turn (· = m.dst) out → x = y := by
    intro out hD
    have h0 := hD.king hI.safe hk
    exact (hD.near h0 hx hnx).trans (hD.near h0 hy hny).symm
  cases hsh with
  | plain kd _ _ _ e => rw [e] at one; exact one (delta_mv ..)
  | push kd _ _ _ _ e => rw [e] at one; exact one (delta_mv ..)
  | double _ _ _ _ _ _ _ e => rw [e] at one; exact one (delta_mv ..)
  | capture kd _ _ _ _ _ e => rw [e] at one; exact one (delta_mv ..)
  | enPassant cap _ _ _ _ _ e => rw [e] at one; exact one (delta_ep ..)
  | castle r t _ _ _ _ _ _ _ _ _ hrd htd e =>
    have hD := delta_castle p.board (s := m.src) p.turn htd hrd
    rw [← e] at hD
    have h0 := hD.king hI.safe hk
    have hdst : moveBoard p m m.dst = some ⟨p.turn, .king⟩ := by
      rw [e, mv_ne _ _ hrd.symm htd.symm, mv_dst]
    have key : ∀ z, atkFrom (moveBoard p m) p.turn k z = true → nearSq k z = true → z = t := by
      intro z hz hnz
      rcases hD.near h0 hz hnz with rfl | h
      · exact absurd hdst (no_king_check hs hk hz)
      · exact h
    exact (key x hx hnx).trans (key y hy hny).symm

theorem near_initial : NearCheck initial := by unfold NearCheck; decide +kernel

/-- In a reachable position at most one enemy man on the 8 neighbours and 8 knight squares of the
king of the side to move attacks this king. -/
theorem reachable_near {p : Position} (h : Reachable p) : NearCheck p := by
  cases h with
  | start => exact near_initial
  | @step p m hp hl =>
    have hI := reachable_inv hp
    apply atKing_of
    intro k hk
    simp only [apply, opp_opp] at hk ⊢
    rw [decide_eq_true_eq, List.countP_eq_length_filter]
    apply length_le_one ((checkers_nodup ..).sublist List.filter_sublist)
    intro x hx y hy
    simp only [List.mem_filter, mem_checkers] at hx hy
    exact near_step hI hl hk hx.1 hy.1 hx.2 hy.2

end Chess
