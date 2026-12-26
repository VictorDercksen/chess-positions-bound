import ChessBound.CheckNear
import ChessBound.KInvariant
/-!
# At most two checkers

Every checker is the man that moved, or it is discovered through an emptied square, and one emptied
square discovers at most one checker. After castling only the rook can give check.
-/

namespace Chess

/-- `x` is a slider of color `c` that attacks `k`, and `s` is strictly between them. -/
def Via (b : Board) (c : Color) (k s x : Sq) : Prop :=
  ∃ kd d n j, b x = some ⟨c, kd⟩ ∧ Slid kd d ∧ LineAt b k x d n ∧ 1 ≤ j ∧ j < n ∧
    shift k (j * d.1, j * d.2) = some s

theorem dir_eq {d e : Int × Int} (hd : d ∈ kingDirs) (he : e ∈ kingDirs) {i j : Int}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (h1 : i * d.1 = j * e.1) (h2 : i * d.2 = j * e.2) : d = e := by
  simp only [kingDirs, rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hd he
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; simp only at h1 h2; omega)

/-- Only the first man on a line attacks. -/
theorem line_unique {b : Board} {k x y : Sq} {d : Int × Int} {n n' : Int}
    (hx : b x ≠ none) (hy : b y ≠ none) (h1 : LineAt b k x d n) (h2 : LineAt b k y d n') : x = y := by
  rcases Int.lt_trichotomy n n' with h | h | h
  · exact absurd (h2.2.2 n h1.1.1 h x h1.2.1) hx
  · subst h
    have := h1.2.1.symm.trans h2.2.1
    exact Option.some.inj this
  · exact absurd (h1.2.2 n' h2.1.1 h y h2.2.1) hy

/-- One square discovers at most one checker. -/
theorem Via.unique {b : Board} {c : Color} {k s x y : Sq} (hx : Via b c k s x)
    (hy : Via b c k s y) : x = y := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := hx
  obtain ⟨ke, e, m, i, b1, b2, b3, b4, b5, b6⟩ := hy
  rw [shift_eq] at a6 b6
  have : d = e := dir_eq a2.king b2.king a4 b4 (by simp only at a6 b6; omega)
    (by simp only at a6 b6; omega)
  subst this
  exact line_unique (by rw [a1]; simp) (by rw [b1]; simp) a3 b3

/-! ## Castling -/

/-- The unfolded result of castling. -/
theorem castle_move {p : Position} {m : Move}
    (hs : p.board m.src = some ⟨p.turn, .king⟩) (hp : m.promo = none) (h : isCastle p m = true) :
    ∃ r t : Sq, ((file m.dst = 6 ∧ file r = 7 ∧ file t = 5) ∨
        (file m.dst = 2 ∧ file r = 0 ∧ file t = 3)) ∧
      file m.src = 4 ∧ rank m.src = homeRank p.turn ∧ rank m.dst = homeRank p.turn ∧
      rank r = homeRank p.turn ∧ rank t = homeRank p.turn ∧
      moveBoard p m = mv (mv p.board m.src m.dst ⟨p.turn, .king⟩) r t ⟨p.turn, .rook⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := isCastle_spec h
  have hsq : ∀ f : Nat, f < 8 → ∃ s : Sq, mkSq f (rank m.src) = some s ∧ file s = f ∧
      rank s = homeRank p.turn := by
    intro f hf
    have := rank_lt m.src
    obtain ⟨s, e⟩ := mkSq_exists (f := f) (r := rank m.src) (by omega)
    refine ⟨s, e, ?_⟩
    rw [mkSq_eq] at e
    omega
  rcases h4 with ⟨h5, -⟩ | ⟨h5, -⟩
  · obtain ⟨r, er, fr, rr⟩ := hsq 7 (by omega)
    obtain ⟨t, et, ft, rt⟩ := hsq 5 (by omega)
    refine ⟨r, t, .inl ⟨h5, fr, ft⟩, h2, h1, h3, rr, rt, ?_⟩
    unfold moveBoard
    simp only [hs, hp]
    simp only [Int.cast_ofNat_Int] at er et
    simp [h2, h5, er, et, mv]
  · obtain ⟨r, er, fr, rr⟩ := hsq 0 (by omega)
    obtain ⟨t, et, ft, rt⟩ := hsq 3 (by omega)
    refine ⟨r, t, .inr ⟨h5, fr, ft⟩, h2, h1, h3, rr, rt, ?_⟩
    unfold moveBoard
    simp only [hs, hp]
    simp only [Int.cast_ofNat_Int] at er et
    simp [h2, h5, er, et, mv]

/-- After castling the rook is the only possible checker. -/
theorem castle_checker {b b' : Board} {c : Color} {src dst r t k z : Sq}
    (hf : (file dst = 6 ∧ file r = 7 ∧ file t = 5) ∨ (file dst = 2 ∧ file r = 0 ∧ file t = 3))
    (h1 : file src = 4) (h2 : rank src = homeRank c) (h4 : rank r = homeRank c)
    (h5 : rank t = homeRank c)
    (e : b' = mv (mv b src dst ⟨c, .king⟩) r t ⟨c, .rook⟩) (h0 : kingSafe b c.opp = true)
    (hs : kingSafe b' c = true) (hk : b' k = some ⟨c.opp, .king⟩)
    (hz : atkFrom b' c k z = true) : z = t := by
  have hrd : r ≠ dst := by rintro rfl; omega
  have htd : t ≠ dst := by rintro rfl; omega
  have hD := delta_castle b (s := src) c htd hrd
  rw [← e] at hD
  have ht : b' t = some ⟨c, .rook⟩ := by rw [e, mv_dst]
  have hkt : k ≠ t := by
    rintro rfl; rw [hk] at ht; injection ht with ht; injection ht with ht; exact opp_ne c ht
  rcases hD.checker (hD.king h0 hk) hz with (rfl | h) | ⟨kd, d, n, -, a2, a3, j, s, a4, a5, a6, a7, -⟩
  · have : b' z = some ⟨c, .king⟩ := by rw [e, mv_ne _ _ hrd.symm htd.symm, mv_dst]
    exact absurd this (no_king_check hs hk hz)
  · exact h
  · -- a line through the emptied squares is the first rank; the rook stops it
    apply Classical.byContradiction
    intro hzt
    have hhome : homeRank c = 0 ∨ homeRank c = 7 := by cases c <;> simp [homeRank]
    have hrs : rank s = homeRank c ∧ (file s = 4 ∨ file s = file r) := by
      rcases a7 with rfl | rfl
      · exact ⟨h2, .inl h1⟩
      · exact ⟨h4, .inr rfl⟩
    have hz1 := a3.2.1
    have hempty := a3.2.2
    have fz := file_lt z
    have rz := rank_lt z
    have fk := file_lt k
    have rk := rank_lt k
    rw [shift_eq] at a6 hz1
    have hblock : ∀ i : Int, ¬((1 ≤ i ∧ i < n) ∧ (file t : Int) = file k + i * d.1 ∧
        (rank t : Int) = rank k + i * d.2) := by
      rintro i ⟨⟨h1, h2⟩, h3, h4⟩
      have := hempty i h1 h2 t (shift_eq.mpr ⟨h3, h4⟩)
      rw [ht] at this; cases this
    have hkt' : ¬(file k = file t ∧ rank k = rank t) := fun h => hkt (sq_ext h.1 h.2)
    have hzt' : ¬(file z = file t ∧ rank z = rank t) := fun h => hzt (sq_ext h.1 h.2)
    have hb1 := hblock (j + 1)
    have hb2 := hblock (j - 1)
    clear hblock hempty
    have hd := a2.king
    have hd2 : d = (1, 0) ∨ d = (-1, 0) := by
      clear hb1 hb2 hkt' hzt' hf
      simp only [kingDirs, rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact .inl rfl
          | exact .inr rfl
          | (exfalso; simp only at a6 hz1; omega)
    obtain ⟨g1, g2⟩ := hrs
    have g3 : rank k = rank t ∧ rank z = rank t := by
      rcases hd2 with rfl | rfl <;> simp only at a6 hz1 <;> omega
    have hkt2 : file k ≠ file t := fun h => hkt' ⟨h, g3.1⟩
    have hzt2 : file z ≠ file t := fun h => hzt' ⟨h, g3.2⟩
    have hb3 : ¬((1 ≤ j + 1 ∧ j + 1 < n) ∧ (file t : Int) = file k + (j + 1) * d.1) :=
      fun h => hb1 ⟨h.1, h.2, by rcases hd2 with rfl | rfl <;> simp only <;> omega⟩
    have hb4 : ¬((1 ≤ j - 1 ∧ j - 1 < n) ∧ (file t : Int) = file k + (j - 1) * d.1) :=
      fun h => hb2 ⟨h.1, h.2, by rcases hd2 with rfl | rfl <;> simp only <;> omega⟩
    clear hb1 hb2 hkt' hzt'
    rcases hd2 with rfl | rfl <;> simp only at a6 hz1 hb3 hb4 <;>
      rcases hf with ⟨-, f2, f3⟩ | ⟨-, f2, f3⟩ <;> rcases g2 with g2 | g2 <;> omega

/-! ## Counting the checkers -/

/-- What can be said about a checker after a legal move other than castling. `cap` is the square of
a pawn captured en passant. -/
structure Src (p : Position) (m : Move) (k : Sq) (ep : Prop) (cap : Sq) : Prop where
  cases : ∀ z, atkFrom (moveBoard p m) p.turn k z = true →
    z = m.dst ∨ Via (moveBoard p m) p.turn k m.src z ∨ (ep ∧ Via (moveBoard p m) p.turn k cap z)
  excl : ep → atkFrom (moveBoard p m) p.turn k m.dst = true →
    ∀ z, ¬Via (moveBoard p m) p.turn k cap z

theorem Src.pair {p : Position} {m : Move} {k cap : Sq} {ep : Prop} (h : Src p m k ep cap) {x y : Sq}
    (hx : atkFrom (moveBoard p m) p.turn k x = true)
    (hy : atkFrom (moveBoard p m) p.turn k y = true) (hne : x ≠ y) :
    (x = m.dst ∧ Via (moveBoard p m) p.turn k m.src y) ∨
    (y = m.dst ∧ Via (moveBoard p m) p.turn k m.src x) ∨
    (ep ∧ Via (moveBoard p m) p.turn k m.src x ∧ Via (moveBoard p m) p.turn k cap y) ∨
    (ep ∧ Via (moveBoard p m) p.turn k m.src y ∧ Via (moveBoard p m) p.turn k cap x) := by
  rcases h.cases x hx with rfl | h1 | ⟨e, h1⟩ <;> rcases h.cases y hy with h2 | h2 | ⟨e, h2⟩
  · exact absurd h2.symm hne
  · exact .inl ⟨rfl, h2⟩
  · exact absurd h2 (h.excl e hx y)
  · exact .inr (.inl ⟨h2, h1⟩)
  · exact absurd (h1.unique h2) hne
  · exact .inr (.inr (.inl ⟨e, h1, h2⟩))
  · subst h2; exact absurd h1 (h.excl e hy x)
  · exact .inr (.inr (.inr ⟨e, h2, h1⟩))
  · exact absurd (h1.unique h2) hne

theorem Src.three {p : Position} {m : Move} {k cap : Sq} {ep : Prop} (h : Src p m k ep cap)
    {x y z : Sq} (hx : atkFrom (moveBoard p m) p.turn k x = true)
    (hy : atkFrom (moveBoard p m) p.turn k y = true)
    (hz : atkFrom (moveBoard p m) p.turn k z = true) : x = y ∨ x = z ∨ y = z := by
  apply Classical.byContradiction
  intro hne
  have h1 : x ≠ y := fun e => hne (.inl e)
  have h2 : x ≠ z := fun e => hne (.inr (.inl e))
  have h3 : y ≠ z := fun e => hne (.inr (.inr e))
  rcases h.cases x hx with rfl | a | ⟨e, a⟩ <;> rcases h.cases y hy with b | b | ⟨e, b⟩ <;>
    rcases h.cases z hz with d | d | ⟨e, d⟩ <;>
    first
      | exact h1 (a.unique b)
      | exact h2 (a.unique d)
      | exact h3 (b.unique d)
      | exact h1 b.symm
      | exact h2 d.symm
      | exact h3 (b.trans d.symm)
      | exact h.excl e hx _ b
      | exact h.excl e hx _ d
      | (subst b; exact h.excl e hy _ a)
      | (subst b; exact h.excl e hy _ d)
      | (subst d; exact h.excl e hz _ a)
      | (subst d; exact h.excl e hz _ b)

theorem Delta.cases {b b' : Board} {c : Color} {new out : Sq → Prop} {k z : Sq}
    (hD : Delta b b' c new out) (h0 : attacked b c k = false) (h : atkFrom b' c k z = true) :
    new z ∨ ∃ s, out s ∧ Via b' c k s z := by
  rcases hD.checker h0 h with h1 | ⟨kd, d, n, a1, a2, a3, j, s, a4, a5, a6, a7, -⟩
  · exact .inl h1
  · exact .inr ⟨s, a7, kd, d, n, j, a1, a2, a3, a4, a5, a6⟩

/-- A legal move is castling, with the rook as the only checker, or `Src` describes the checkers. -/
theorem checker_cases {p : Position} {m : Move} (hI : Inv p) (hl : legal p m = true) {k : Sq}
    (hk : moveBoard p m k = some ⟨p.turn.opp, .king⟩) :
    (∃ t, ∀ z, atkFrom (moveBoard p m) p.turn k z = true → z = t) ∨
    Src p m k False k ∨
    ∃ cap, p.board m.src = some ⟨p.turn, .pawn⟩ ∧ p.board m.dst = none ∧
      (shift m.src (1, fwd p.turn) = some m.dst ∨ shift m.src (-1, fwd p.turn) = some m.dst) ∧
      file cap = file m.dst ∧ rank cap = rank m.src ∧
      moveBoard p m = mv (setSq p.board cap none) m.src m.dst ⟨p.turn, .pawn⟩ ∧
      Src p m k True cap := by
  have hl' := hl
  unfold legal at hl
  rw [Bool.and_eq_true] at hl
  obtain ⟨hsh, hd⟩ := shape hI hl.1
  have hs : kingSafe (moveBoard p m) p.turn = true := hl.2
  have one : ∀ kd, moveBoard p m = mv p.board m.src m.dst ⟨p.turn, kd⟩ → Src p m k False k := by
    intro kd e
    have hD := delta_mv p.board m.src m.dst p.turn kd
    rw [← e] at hD
    refine ⟨fun z hz => ?_, fun h => h.elim⟩
    rcases hD.cases (hD.king hI.safe hk) hz with h | ⟨s, rfl, h⟩
    · exact .inl h
    · exact .inr (.inl h)
  cases hsh with
  | plain kd _ _ _ e => exact .inr (.inl (one _ e))
  | push kd _ _ _ _ e => exact .inr (.inl (one _ e))
  | double _ _ _ _ _ _ _ e => exact .inr (.inl (one _ e))
  | capture kd _ _ _ _ _ e => exact .inr (.inl (one _ e))
  | castle r t hsrc hd0 _ ht _ _ _ _ _ hrd htd e =>
    left
    have hp := hl.1
    unfold pseudoLegal at hp
    simp only [hsrc, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hp
    obtain ⟨-, hpr, ⟨d, hd, h⟩ | h⟩ := hp
    · exfalso
      have e2 := moveBoard_plain hsrc hpr (by decide) (by
        intro _ hf
        have := kingDirs_small d hd
        rw [shift_eq] at h
        omega)
      have h1 : moveBoard p m t = some ⟨p.turn, .rook⟩ := by rw [e, mv_dst]
      have h2 : t ≠ m.src := by rintro rfl; rw [ht] at hsrc; cases hsrc
      rw [e2, mv_ne _ _ h2 htd, ht] at h1
      cases h1
    · obtain ⟨r, t, a1, a2, a3, -, a5, a6, a7⟩ := castle_move hsrc hpr h
      exact ⟨t, fun z hz => castle_checker a1 a2 a3 a5 a6 a7 hI.safe hs hk hz⟩
  | enPassant cap hsrc hd0 hc h _ e =>
    refine .inr (.inr ⟨cap, hsrc, hd0, h, ?_⟩)
    obtain ⟨c1, c2⟩ := ep_beside hI hl.1 hsrc hd0 h e
    refine ⟨c1, c2, e, ?_, ?_⟩
    · intro z hz
      have hD := delta_ep p.board cap m.src m.dst p.turn .pawn
      rw [← e] at hD
      rcases hD.cases (hD.king hI.safe hk) hz with h | ⟨s, rfl | rfl, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨trivial, h⟩)
    · -- the captured pawn stood behind the pawn on `dst`, on no line of the king
      rintro - hx z ⟨kd, d, n, j, -, b2, -, b4, -, b6⟩
      obtain ⟨ke, g1, g2⟩ := atkFrom_spec hx
      rw [e, mv_dst] at g1
      cases g1
      have hrk : (rank m.dst : Int) = rank m.src + fwd p.turn := by
        rcases h with h | h <;> rw [shift_eq] at h <;> exact h.2
      have hdk : ((file m.dst : Int) = file k + 1 ∨ (file m.dst : Int) = file k - 1) ∧
          (rank m.dst : Int) = rank k - fwd p.turn := by
        rcases g2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨_, _, h, -⟩
        · cases h
        · cases h
        · rcases h with h | h <;> rw [shift_eq] at h <;> simp only at h <;> omega
        · rcases h with ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> cases h
      have hd := b2.king
      rw [shift_eq] at b6
      have hfw : fwd p.turn = 1 ∨ fwd p.turn = -1 := by cases p.turn <;> decide
      simp only [kingDirs, rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at b6 <;> omega

theorem length_le_two {α : Type} {l : List α} (hn : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x = y ∨ x = z ∨ y = z) : l.length ≤ 2 := by
  match l, hn, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: l, hn, h =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    rcases h x (by simp) y (by simp) z (by simp) with h | h | h
    · exact absurd h hn.1.1
    · exact absurd h hn.1.2.1
    · exact absurd h hn.2.1.1

theorem two_initial : TwoCheck initial := by unfold TwoCheck; decide +kernel

/-- In a reachable position the king of the side to move is attacked by at most two men. -/
theorem reachable_two {p : Position} (h : Reachable p) : TwoCheck p := by
  cases h with
  | start => exact two_initial
  | @step p m hp hl =>
    have hI := reachable_inv hp
    apply atKing_of
    intro k hk
    simp only [apply, opp_opp] at hk ⊢
    rw [decide_eq_true_eq]
    apply length_le_two (checkers_nodup ..)
    intro x hx y hy z hz
    rw [mem_checkers] at hx hy hz
    rcases checker_cases hI hl hk with ⟨t, h⟩ | h | ⟨cap, -, -, -, -, -, -, h⟩
    · exact .inl ((h x hx).trans (h y hy).symm)
    · exact h.three hx hy hz
    · exact h.three hx hy hz

end Chess
