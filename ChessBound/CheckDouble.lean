import ChessBound.CheckTwo
/-!
# The form of double checks

If two men give check, one of them is on the target square of the last move and the other was
discovered through its source square, or both were discovered by a capture en passant. The test
`okDouble` forgets the squares and keeps the lines, the kinds, and which checkers are adjacent to
the king.
-/

namespace Chess

/-! ## Offsets seen from the attacking side -/

/-- `s` is `u` files and `v` ranks away from `k`, seen from side `c`. -/
def Off (c : Color) (k s : Sq) (u v : Int) : Prop :=
  (file s : Int) = file k + u ∧ rankOf c s = rankOf c k + v

theorem off_shift {k s : Sq} {u v : Int} (c : Color) (h : shift k (u, v) = some s) :
    Off c k s u (fwd c * v) := by
  rw [shift_eq] at h
  cases c <;> simp only [Off, rankOf, fwd] at * <;> omega

theorem off_line {k s : Sq} {d : Int × Int} {n : Int} (c : Color)
    (h : shift k (n * d.1, n * d.2) = some s) : Off c k s (n * d.1) (n * (fwd c * d.2)) := by
  have := off_shift c h
  rwa [Int.mul_left_comm] at this

theorem rankOf_range (c : Color) (k : Sq) : 0 ≤ rankOf c k ∧ rankOf c k < 8 := by
  have := rank_lt k
  cases c <;> simp only [rankOf] <;> omega

theorem Off.inj {c : Color} {k s t : Sq} {u v : Int} (h : Off c k s u v) (h' : Off c k t u v) :
    s = t := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  apply sq_ext
  · omega
  · cases c <;> simp only [rankOf] at * <;> omega

theorem Off.onB {c : Color} {k s : Sq} {u v : Int} (h : Off c k s u v) :
    onB (file k + u) (rankOf c k + v) = true := by
  have h1 := file_lt s
  have h2 := rankOf_range c s
  obtain ⟨h3, h4⟩ := h
  unfold Chess.onB
  rw [decide_eq_true_eq]
  omega

def Unit3 (a : Int) : Prop := a = -1 ∨ a = 0 ∨ a = 1

/-- Convexity of the board along a line. -/
theorem onB_mid {f r a b n i : Int} (hf : 0 ≤ f ∧ f < 8) (hr : 0 ≤ r ∧ r < 8) (ha : Unit3 a)
    (hb : Unit3 b) (h : onB (f + n * a) (r + n * b) = true) (h0 : 0 ≤ i) (hi : i ≤ n) :
    onB (f + i * a) (r + i * b) = true := by
  unfold onB at *
  rw [decide_eq_true_eq] at *
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

/-- Direction of a line, seen from side `c`. -/
theorem dir_units {d : Int × Int} (c : Color) (h : d ∈ kingDirs) :
    Unit3 d.1 ∧ Unit3 (fwd c * d.2) ∧ (d.1 ≠ 0 ∨ fwd c * d.2 ≠ 0) := by
  have key : ∀ d ∈ kingDirs, (d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1) ∧ (d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) ∧
    (d.1 ≠ 0 ∨ d.2 ≠ 0) := by decide
  obtain ⟨h1, h2, h3⟩ := key d h
  cases c <;> simp only [Unit3, fwd] <;> omega

theorem rook_units {d : Int × Int} (c : Color) (h : d ∈ rookDirs) :
    d.1 = 0 ∨ fwd c * d.2 = 0 := by
  have key : ∀ d ∈ rookDirs, d.1 = 0 ∨ d.2 = 0 := by decide
  cases c <;> simp only [fwd] <;> have := key d h <;> omega

theorem bishop_units {d : Int × Int} (c : Color) (h : d ∈ bishopDirs) :
    d.1 ≠ 0 ∧ fwd c * d.2 ≠ 0 := by
  have key : ∀ d ∈ bishopDirs, d.1 ≠ 0 ∧ d.2 ≠ 0 := by decide
  cases c <;> simp only [fwd] <;> have := key d h <;> omega

theorem knight_units {d : Int × Int} (c : Color) (h : d ∈ knightDirs) :
    d.1.natAbs * (fwd c * d.2).natAbs = 2 := by
  have key : ∀ d ∈ knightDirs, d.1.natAbs * (1 * d.2).natAbs = 2 ∧
    d.1.natAbs * (-1 * d.2).natAbs = 2 := by decide
  cases c
  · exact (key d h).1
  · exact (key d h).2

theorem sign_unit {n a : Int} (hn : 1 ≤ n) (ha : Unit3 a) : (n * a).sign = a := by
  rcases ha with rfl | rfl | rfl
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · simp
  · exact Int.sign_eq_one_of_pos (by omega)

theorem Slid.kind {kd : Kind} {d : Int × Int} (h : Slid kd d) : kd ≠ .knight ∧ kd ≠ .pawn := by
  rcases h with ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ <;> decide

/-- A slider seen from the king. -/
theorem item_line {k x : Sq} {d : Int × Int} {n : Int} {kd : Kind} (c : Color) (hs : Slid kd d)
    (hn : 1 ≤ n) (h : shift k (n * d.1, n * d.2) = some x) :
    itemOf c k x kd = ⟨d.1, fwd c * d.2, decide (2 ≤ n), kd⟩ := by
  obtain ⟨u1, u2, u3⟩ := dir_units c hs.king
  have h' := h
  rw [shift_eq] at h
  simp only at h
  have e1 : (file x : Int) - file k = n * d.1 := by omega
  have e2 : (rank x : Int) - rank k = n * d.2 := by omega
  have e3 : fwd c * (n * d.2) = n * (fwd c * d.2) := Int.mul_left_comm ..
  have hu : ∀ d ∈ kingDirs, (d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1) ∧ (d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) ∧
    (d.1 ≠ 0 ∨ d.2 ≠ 0) := by decide
  obtain ⟨v1, v2, v3⟩ := hu d hs.king
  have hdist : 2 ≤ distK k x ↔ 2 ≤ n := by
    unfold distK
    rw [e1, e2]
    clear e1 e2 e3 h h' u1 u2 u3
    rcases v1 with v1 | v1 | v1 <;> rcases v2 with v2 | v2 | v2 <;> rw [v1, v2] <;> omega
  unfold itemOf
  simp only [hs.kind, or_self, ite_false, e1, e2, e3, sign_unit hn u1, sign_unit hn u2, hdist]

theorem Slid.line {kd : Kind} {d : Int × Int} (h : Slid kd d) (a b : Int) (t : Bool) :
    (Item.mk a b t kd).line = true := by
  obtain ⟨h1, h2⟩ := h.kind
  simp [Item.line, h1, h2]

/-! ## The cases of the test -/

theorem mem_dists {j : Int} : j ∈ dists ↔ 1 ≤ j ∧ j ≤ 7 := by simp [dists]; omega

section
variable {f r a b n j : Int} {kx : Kind}

theorem ok_pawn {p q : Int} (hx : (Item.mk 0 (-1) true kx).line = true) :
    okXY f r ⟨0, -1, true, kx⟩ ⟨p, q, false, .pawn⟩ = true := by
  simp [okXY, hx]

theorem ok_knight {p q : Int} (hx : (Item.mk a b true kx).line = true) (hj : 1 ≤ j ∧ j ≤ 7)
    (hon : onB (f + (j + 1) * a) (r + (j + 1) * b) = true)
    (h : (j * a - p).natAbs * (j * b - q).natAbs = 2 ∨
      (r + j * b = 6 ∧ r + q = 7 ∧ (j * a - p).natAbs ≤ 1)) :
    okXY f r ⟨a, b, true, kx⟩ ⟨p, q, false, .knight⟩ = true := by
  simp only [okXY, hx, Bool.true_and, List.any_eq_true]
  refine ⟨j, mem_dists.2 hj, ?_⟩
  rw [hon, Bool.true_and, Bool.or_eq_true]
  rcases h with h | ⟨h1, h2, h3⟩
  · left; rw [h]; rfl
  · right; simp [h1, h2, h3]

theorem ok_promo {p q m : Int} {ky : Kind} (hky : ky = .bishop ∨ ky = .rook ∨ ky = .queen)
    (hx : (Item.mk a b true kx).line = true) (hj : 1 ≤ j ∧ j ≤ 7) (hm : 1 ≤ m ∧ m ≤ 7)
    (hon : onB (f + (j + 1) * a) (r + (j + 1) * b) = true) (h1 : r + j * b = 6)
    (h2 : r + m * q = 7) (h3 : (m * p - j * a).natAbs ≤ 1) (hon' : onB (f + m * p) 7 = true) :
    okXY f r ⟨a, b, true, kx⟩ ⟨p, q, decide (2 ≤ m), ky⟩ = true := by
  have h4 : (dists.any fun j => onB (f + (j + 1) * a) (r + (j + 1) * b) && r + j * b == 6 &&
      dists.any fun d => r + d * q == 7 && decide ((d * p - j * a).natAbs ≤ 1) &&
        (decide (d = 1) == !decide (2 ≤ m)) && onB (f + d * p) 7) = true := by
    rw [List.any_eq_true]
    refine ⟨j, mem_dists.2 hj, ?_⟩
    rw [hon, h1, Bool.true_and, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [List.any_eq_true]
    refine ⟨m, mem_dists.2 hm, ?_⟩
    rw [h2, hon']
    have : (decide (m = 1) == !decide (2 ≤ m)) = true := by
      by_cases e : m = 1
      · subst e; rfl
      · have : 2 ≤ m := by omega
        simp [e, this]
    simp [this, h3]
  rcases hky with rfl | rfl | rfl <;> simp only [okXY, hx, h4, Bool.true_and, Bool.true_or]

/-- The moved bishop: its source is on a rank or file of the king, twice as far. -/
theorem ok_bishop {p q g g' m i : Int} (hx : (Item.mk a b true kx).line = true)
    (hf : 0 ≤ f ∧ f < 8) (hr : 0 ≤ r ∧ r < 8) (ha : Unit3 a) (hb : Unit3 b) (hab : a ≠ 0 ∨ b ≠ 0)
    (horth : a = 0 ∨ b = 0) (hp : Unit3 p ∧ p ≠ 0) (hq : Unit3 q ∧ q ≠ 0) (hg : Unit3 g ∧ g ≠ 0)
    (hg' : Unit3 g' ∧ g' ≠ 0) (hon : onB (f + n * a) (r + n * b) = true) (hj : 1 ≤ j) (hjn : j < n)
    (hm : 1 ≤ m) (hi : 1 ≤ i) (h1 : j * a + i * g = m * p) (h2 : j * b + i * g' = m * q) :
    okXY f r ⟨a, b, true, kx⟩ ⟨p, q, decide (2 ≤ m), .bishop⟩ = true := by
  have key : (a = p ∨ b = q) ∧ j = 2 * m := by
    obtain ⟨p1, p2⟩ := hp; obtain ⟨q1, q2⟩ := hq; obtain ⟨g1, g2⟩ := hg; obtain ⟨g3, g4⟩ := hg'
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
        | (exfalso; omega)
        | (rcases p1 with rfl | rfl | rfl <;> rcases q1 with rfl | rfl | rfl <;>
            first
              | (exfalso; omega)
              | (rcases g1 with rfl | rfl | rfl <;> rcases g3 with rfl | rfl | rfl <;> omega))
  have hon' := onB_mid (i := 2 * (if decide (2 ≤ m) = true then 2 else 1) + 1) hf hr ha hb hon
    (by split <;> omega) (by simp only [decide_eq_true_eq]; split <;> omega)
  have h3 : (Item.mk a b true kx).orth = true := by simpa [Item.orth] using horth
  have h4 : (Item.mk p q (decide (2 ≤ m)) .bishop).orth = false := by
    simp [Item.orth, hp.2, hq.2]
  have h5 : (a == p || b == q) = true := by simpa using key.1
  simp only [okXY, hx, h3, h4, h5, hon', Bool.true_and, beq_self_eq_true, Bool.not_false,
    Bool.true_or, Bool.or_true]

/-- The moved rook: its source is on a diagonal of the king, at the same distance. -/
theorem ok_rook {p q g g' m i : Int} (hx : (Item.mk a b true kx).line = true)
    (hf : 0 ≤ f ∧ f < 8) (hr : 0 ≤ r ∧ r < 8) (ha : Unit3 a ∧ a ≠ 0) (hb : Unit3 b ∧ b ≠ 0)
    (hp : Unit3 p) (hq : Unit3 q) (hpq : p = 0 ∨ q = 0) (hpq' : p ≠ 0 ∨ q ≠ 0) (hg : Unit3 g)
    (hg' : Unit3 g') (hgg : g = 0 ∨ g' = 0) (hon : onB (f + n * a) (r + n * b) = true) (hj : 1 ≤ j)
    (hjn : j < n) (hm : 1 ≤ m) (h1 : j * a + i * g = m * p) (h2 : j * b + i * g' = m * q) :
    okXY f r ⟨a, b, true, kx⟩ ⟨p, q, decide (2 ≤ m), .rook⟩ = true := by
  have key : (a = p ∨ b = q) ∧ j = m := by
    obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
    rcases a1 with rfl | rfl | rfl <;> rcases b1 with rfl | rfl | rfl <;>
      first
        | (exfalso; omega)
        | (rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
            first
              | (exfalso; omega)
              | (rcases hg with rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl <;> omega))
  have hon' := onB_mid (i := (if decide (2 ≤ m) = true then 2 else 1) + 1) hf hr ha.1 hb.1 hon
    (by split <;> omega) (by simp only [decide_eq_true_eq]; split <;> omega)
  have h3 : (Item.mk a b true kx).orth = false := by simp [Item.orth, ha.2, hb.2]
  have h4 : (Item.mk p q (decide (2 ≤ m)) .rook).orth = true := by simpa [Item.orth] using hpq
  have h5 : (a == p || b == q) = true := by simpa using key.1
  simp only [okXY, hx, h3, h4, h5, hon', Bool.true_and, beq_self_eq_true, Bool.not_false,
    Bool.or_true]

end

/-! ## The last move -/

theorem fwd_sq (c : Color) : fwd c * fwd c = 1 := by cases c <;> rfl
theorem fwd_neg (c : Color) : fwd c * -fwd c = -1 := by cases c <;> rfl

theorem shift_of_off {c : Color} {k s : Sq} {u v : Int} (h : Off c k s u (fwd c * v)) :
    shift k (u, v) = some s := by
  rw [shift_eq]
  cases c <;> simp only [Off, rankOf, fwd] at * <;> omega

theorem Off.comp {c : Color} {k s t : Sq} {u v u' v' : Int} (h : Off c k s u v)
    (h' : Off c s t u' v') : Off c k t (u + u') (v + v') := by
  unfold Off at *; omega

theorem Off.eq {c : Color} {k s : Sq} {u v u' v' : Int} (h : Off c k s u v) (h' : Off c k s u' v') :
    u = u' ∧ v = v' := by
  unfold Off at *; omega

/-- A man on the square through which `x` was discovered did not slide along this line. -/
theorem src_not_slide {b b' : Board} {c : Color} {k x src : Sq} {d : Int × Int} {n j : Int}
    {k0 : Kind} (h0 : attacked b c k = false) (hg : ∀ u, b u ≠ none → b' u = none → u = src)
    (hl : LineAt b' k x d n) (h1 : 1 ≤ j) (h2 : j < n)
    (hs : shift k (j * d.1, j * d.2) = some src) (hb : b src = some ⟨c, k0⟩) : ¬Slid k0 d := by
  intro hsl
  have h := attacked_of (k := k) hb (.inr (.inr (.inr ⟨d, j, hsl,
    ⟨h1, by have := hl.1.2; omega⟩, hs, fun i g1 g2 u hu => ?_⟩)))
  · rw [h] at h0; cases h0
  · apply Classical.byContradiction
    intro hne
    have hu' := hg u hne (hl.2.2 i g1 (by omega) u hu)
    subst hu'
    have key : ∀ d ∈ kingDirs, d.1 = 1 ∨ d.1 = -1 ∨ d.2 = 1 ∨ d.2 = -1 := by decide
    rw [shift_eq] at hu hs
    have k1 := key d hsl.king
    simp only at hu hs
    rcases k1 with k1 | k1 | k1 | k1 <;> rw [k1] at hu hs <;> omega

/-- The data of a discovered checker, seen from side `c`. -/
theorem Via.data {b : Board} {c : Color} {k s x : Sq} (h : Via b c k s x) :
    ∃ kd d n j, b x = some ⟨c, kd⟩ ∧ Slid kd d ∧ LineAt b k x d n ∧ 1 ≤ j ∧ j < n ∧
      shift k (j * d.1, j * d.2) = some s ∧ Off c k s (j * d.1) (j * (fwd c * d.2)) ∧
      itemOf c k x kd = ⟨d.1, fwd c * d.2, true, kd⟩ ∧
      onB (file k + n * d.1) (rankOf c k + n * (fwd c * d.2)) = true ∧
      onB (file k + (j + 1) * d.1) (rankOf c k + (j + 1) * (fwd c * d.2)) = true := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := h
  have hon := (off_line c a3.2.1).onB
  obtain ⟨u1, u2, -⟩ := dir_units c a2.king
  have hf := file_lt k
  refine ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6, off_line c a6, ?_, hon,
    onB_mid ⟨by omega, by omega⟩ (rankOf_range c k) u1 u2 hon (by omega) (by omega)⟩
  rw [item_line c a2 (by omega) a3.2.1]
  simp only [show 2 ≤ n by omega, decide_true]

theorem okPair_of {b : Board} {c : Color} {k x y : Sq} {kx ky : Kind}
    (hx : b x = some ⟨c, kx⟩) (hy : b y = some ⟨c, ky⟩)
    (h : okXY (file k) (rankOf c k) (itemOf c k x kx) (itemOf c k y ky) = true) :
    okPair b c k x y = true ∧ okPair b c k y x = true := by
  unfold okPair okDouble
  rw [hx, hy]
  simp [h]

/-- The hit of a pawn, seen from its side. -/
theorem pawn_off {b : Board} {c : Color} {k y : Sq} (hy : b y = some ⟨c, .pawn⟩)
    (h : atkFrom b c k y = true) : Off c k y 1 (-1) ∨ Off c k y (-1) (-1) := by
  obtain ⟨kd, h1, h2⟩ := atkFrom_spec h
  rw [hy] at h1
  cases h1
  rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨_, _, h, -⟩
  · cases h
  · cases h
  · rcases h with h | h
    · left; have := off_shift c h; rwa [fwd_neg] at this
    · right; have := off_shift c h; rwa [fwd_neg] at this
  · exact absurd rfl h.kind.2

/-- A pawn moved to `dst` and gives check: `x` is on the file on the side of the pawn. -/
theorem pair_pawn {b' : Board} {c : Color} {k src dst x : Sq} (hx : Via b' c k src x)
    (hq : b' dst = some ⟨c, .pawn⟩) (hy : atkFrom b' c k dst = true)
    (hm : (∃ u, Unit3 u ∧ Off c src dst u 1) ∨ Off c src dst 0 2) :
    okPair b' c k x dst = true ∧ okPair b' c k dst x = true := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6, o1, e, -, -⟩ := hx.data
  obtain ⟨u1, u2, u3⟩ := dir_units c a2.king
  refine okPair_of a1 hq ?_
  have hdst := pawn_off hq hy
  -- the source is straight below the king
  have hdir : d.1 = 0 ∧ fwd c * d.2 = -1 := by
    have hnot : ¬Off c k dst (1 * d.1) (1 * (fwd c * d.2)) := by
      intro h
      rw [Int.mul_left_comm] at h
      have := a3.2.2 1 (by omega) (by omega) dst (shift_of_off h)
      rw [hq] at this; cases this
    generalize fwd c * d.2 = b at *
    generalize d.1 = a at *
    have hs : (∃ u, Unit3 u ∧ (Off c k dst (j * a + u) (j * b + 1))) ∨
        Off c k dst (j * a + 0) (j * b + 2) :=
      hm.imp (fun ⟨u, h1, h2⟩ => ⟨u, h1, o1.comp h2⟩) (fun h => o1.comp h)
    unfold Off at hdst hs hnot
    rcases u1 with rfl | rfl | rfl <;> rcases u2 with rfl | rfl | rfl <;>
      rcases hs with ⟨u, rfl | rfl | rfl, hs⟩ | hs <;> omega
  rw [e, hdir.1, hdir.2]
  have hl := a2.line 0 (-1) true
  exact ok_pawn hl

theorem promo_kinds {kd : Kind} (h : isPromo (some kd) = true) :
    kd = .knight ∨ kd = .bishop ∨ kd = .rook ∨ kd = .queen := by
  cases kd <;> simp [isPromo] at h ⊢

/-- A pawn promoted on `dst` and the new man gives check. -/
theorem pair_promo {b' : Board} {c : Color} {k src dst x : Sq} {ky : Kind}
    (hx : Via b' c k src x) (hky : isPromo (some ky) = true) (hq : b' dst = some ⟨c, ky⟩)
    (hy : atkFrom b' c k dst = true) (hr : rankOf c dst = 7) {u : Int} (hu : Unit3 u)
    (hm : Off c src dst u 1) : okPair b' c k x dst = true ∧ okPair b' c k dst x = true := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6, o1, e, -, hon⟩ := hx.data
  refine okPair_of a1 hq ?_
  have o2 := o1.comp hm
  have h7 := a3.1.2
  have h6 : rankOf c k + j * (fwd c * d.2) = 6 := by unfold Off at o2; omega
  rw [e]
  obtain ⟨kd', g1, g2⟩ := atkFrom_spec hy
  rw [hq] at g1
  cases g1
  have hu' : u = -1 ∨ u = 0 ∨ u = 1 := hu
  rcases g2 with ⟨rfl, d', hd', h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨d', m, hs, hl⟩
  · have o3 := off_shift (u := d'.1) (v := d'.2) c h
    have : itemOf c k dst .knight = ⟨d'.1, fwd c * d'.2, false, .knight⟩ := by
      have o4 := o3
      rw [shift_eq] at h
      have e1 : (file dst : Int) - file k = d'.1 := by omega
      have e2 : (rank dst : Int) - rank k = d'.2 := by omega
      simp [itemOf, e1, e2]
    rw [this]
    have h8 := o2.eq o3
    exact ok_knight (a2.line _ _ _) ⟨a4, by omega⟩ hon
      (.inr ⟨h6, by unfold Off at o3; omega, by omega⟩)
  · cases hky
  · cases hky
  · have o3 := off_line c hl.2.1
    rw [item_line c hs hl.1.1 hl.2.1]
    have h8 := o2.eq o3
    have h9 : rankOf c k + m * (fwd c * d'.2) = 7 := by unfold Off at o3; omega
    refine ok_promo ?_ (a2.line _ _ _) ⟨a4, by omega⟩ hl.1 hon h6 h9 (by omega) ?_
    · rcases promo_kinds hky with h | h
      · exact absurd h hs.kind.1
      · exact h
    · have := o3.onB
      rwa [h9] at this

/-- An officer moved to `dst` and gives check. -/
theorem pair_officer {b b' : Board} {c : Color} {k src dst x : Sq} {ky : Kind}
    (h0 : attacked b c k = false) (hg : ∀ u, b u ≠ none → b' u = none → u = src)
    (hx : Via b' c k src x) (hb : b src = some ⟨c, ky⟩) (hq : b' dst = some ⟨c, ky⟩)
    (hy : atkFrom b' c k dst = true) (hpawn : ky ≠ .pawn) (hking : ky ≠ .king)
    (hN : ky = .knight → ∃ d ∈ knightDirs, shift src d = some dst)
    (hB : ky = .bishop → ∃ d ∈ bishopDirs, ∃ i : Int, 1 ≤ i ∧
      shift src (i * d.1, i * d.2) = some dst)
    (hR : ky = .rook → ∃ d ∈ rookDirs, ∃ i : Int, 1 ≤ i ∧
      shift src (i * d.1, i * d.2) = some dst) :
    okPair b' c k x dst = true ∧ okPair b' c k dst x = true := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6, o1, e, honn, hon⟩ := hx.data
  have hns := src_not_slide h0 hg a3 a4 a5 a6 hb
  refine okPair_of a1 hq ?_
  have h7 := a3.1.2
  have hkd := a2.king
  have hkd' : d ∈ rookDirs ∨ d ∈ bishopDirs := List.mem_append.1 hkd
  obtain ⟨u1, u2, u3⟩ := dir_units c hkd
  have hf : 0 ≤ (file k : Int) ∧ (file k : Int) < 8 := by have := file_lt k; omega
  have hr := rankOf_range c k
  rw [e]
  obtain ⟨kd', g1, g2⟩ := atkFrom_spec hy
  rw [hq] at g1
  cases g1
  rcases g2 with ⟨rfl, d', hd', h⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨d', m, hs, hl⟩
  · obtain ⟨d2, hd2, h2⟩ := hN rfl
    have o3 := off_shift (u := d'.1) (v := d'.2) c h
    have o4 := o1.comp (off_shift (u := d2.1) (v := d2.2) c h2)
    have : itemOf c k dst .knight = ⟨d'.1, fwd c * d'.2, false, .knight⟩ := by
      rw [shift_eq] at h
      have e1 : (file dst : Int) - file k = d'.1 := by omega
      have e2 : (rank dst : Int) - rank k = d'.2 := by omega
      simp [itemOf, e1, e2]
    rw [this]
    obtain ⟨h8, h9⟩ := o4.eq o3
    refine ok_knight (a2.line _ _ _) ⟨a4, by omega⟩ hon (.inl ?_)
    rw [show j * d.1 - d'.1 = -d2.1 by omega,
      show j * (fwd c * d.2) - fwd c * d'.2 = -(fwd c * d2.2) by omega, Int.natAbs_neg,
      Int.natAbs_neg]
    exact knight_units c hd2
  · exact absurd rfl hking
  · exact absurd rfl hpawn
  · have o3 := off_line c hl.2.1
    rw [item_line c hs hl.1.1 hl.2.1]
    obtain ⟨v1, v2, v3⟩ := dir_units c hs.king
    rcases hs with ⟨h | rfl, hd'⟩ | ⟨h | rfl, hd'⟩
    · subst h
      obtain ⟨d2, hd2, i, hi, h2⟩ := hR rfl
      obtain ⟨h8, h9⟩ := (o1.comp (off_line c h2)).eq o3
      have hd : d ∈ bishopDirs := hkd'.resolve_left fun h => hns (.inl ⟨.inl rfl, h⟩)
      obtain ⟨w1, w2, -⟩ := dir_units c (List.mem_append_left bishopDirs hd2)
      exact ok_rook (a2.line _ _ _) hf hr ⟨u1, (bishop_units c hd).1⟩ ⟨u2, (bishop_units c hd).2⟩
        v1 v2 (rook_units c hd') v3 w1 w2 (rook_units c hd2) honn a4 a5 hl.1.1 h8 h9
    · exact absurd (hkd'.elim (fun h => .inl ⟨.inr rfl, h⟩) (fun h => .inr ⟨.inr rfl, h⟩)) hns
    · subst h
      obtain ⟨d2, hd2, i, hi, h2⟩ := hB rfl
      obtain ⟨h8, h9⟩ := (o1.comp (off_line c h2)).eq o3
      have hd : d ∈ rookDirs := hkd'.resolve_right fun h => hns (.inr ⟨.inl rfl, h⟩)
      obtain ⟨w1, w2, -⟩ := dir_units c (List.mem_append_right rookDirs hd2)
      have b1 := bishop_units c hd'
      have b2 := bishop_units c hd2
      exact ok_bishop (a2.line _ _ _) hf hr u1 u2 u3 (rook_units c hd) ⟨v1, b1.1⟩ ⟨v2, b1.2⟩
        ⟨w1, b2.1⟩ ⟨w2, b2.2⟩ honn a4 a5 hl.1.1 hi h8 h9
    · exact absurd (hkd'.elim (fun h => .inl ⟨.inr rfl, h⟩) (fun h => .inr ⟨.inr rfl, h⟩)) hns

/-- Both checkers were discovered by a capture en passant. -/
theorem pair_ep {b' : Board} {c : Color} {k src cap x y : Sq} (hx : Via b' c k src x)
    (hy : Via b' c k cap y) (hne : x ≠ y) (h4 : rankOf c src = 4) (h4' : rankOf c cap = 4)
    (hadj : (file cap : Int) = file src + 1 ∨ (file cap : Int) = file src - 1) :
    okPair b' c k x y = true ∧ okPair b' c k y x = true := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6, o1, e1, -, -⟩ := hx.data
  obtain ⟨ke, d', n', j', b1, b2, b3, b4, b5, b6, o2, e2, -, -⟩ := hy.data
  obtain ⟨u1, u2, u3⟩ := dir_units c a2.king
  obtain ⟨v1, v2, v3⟩ := dir_units c b2.king
  have hdd : ¬(d.1 = d'.1 ∧ fwd c * d.2 = fwd c * d'.2) := by
    rintro ⟨h1, h2⟩
    have : d = d' := by
      apply Prod.ext h1
      cases c <;> simp only [fwd] at h2 <;> omega
    subst this
    exact hne (line_unique (by rw [a1]; simp) (by rw [b1]; simp) a3 b3)
  have key : fwd c * d.2 = 4 - rankOf c k ∧ fwd c * d'.2 = 4 - rankOf c k ∧
      (4 - rankOf c k = 1 ∨ 4 - rankOf c k = -1) ∧
      (d.1 - d'.1 = 1 ∨ d.1 - d'.1 = -1) := by
    generalize fwd c * d.2 = q at *
    generalize fwd c * d'.2 = q' at *
    generalize d.1 = p at *
    generalize d'.1 = p' at *
    unfold Off at o1 o2
    clear e1 e2 a6 b6
    rcases u2 with rfl | rfl | rfl <;> rcases v2 with rfl | rfl | rfl <;>
      first
        | (exfalso; omega)
        | (rcases u1 with rfl | rfl | rfl <;> rcases v1 with rfl | rfl | rfl <;> omega)
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hl1 := a2.line d.1 (fwd c * d.2) true
  have hl2 := b2.line d'.1 (fwd c * d'.2) true
  have hab1 : (d.1 - d'.1).natAbs = 1 := by omega
  have hab2 : (d'.1 - d.1).natAbs = 1 := by omega
  have hk3 : (4 - rankOf c k == 1 || 4 - rankOf c k == -1) = true := by simpa using k3
  have g1 : okEP (rankOf c k) (itemOf c k x kd) (itemOf c k y ke) = true := by
    rw [e1, e2]; unfold okEP; rw [hl1, hl2, hk3, k1, k2, hab1]; simp
  have g2 : okEP (rankOf c k) (itemOf c k y ke) (itemOf c k x kd) = true := by
    rw [e1, e2]; unfold okEP; rw [hl1, hl2, hk3, k1, k2, hab2]; simp
  unfold okPair okDouble
  rw [a1, b1]
  simp [g1, g2]

/-- The capturing pawn stood on its fifth rank. -/
theorem ep_rank {p : Position} {m : Move} (hI : Inv p) (hp : pseudoLegal p m = true)
    (hs : p.board m.src = some ⟨p.turn, .pawn⟩) (hd : p.board m.dst = none)
    (h : shift m.src (1, fwd p.turn) = some m.dst ∨ shift m.src (-1, fwd p.turn) = some m.dst) :
    rankOf p.turn m.src = 4 := by
  have hfr : file m.src ≠ file m.dst ∧ (rank m.dst : Int) = rank m.src + fwd p.turn := by
    rcases h with h | h <;> rw [shift_eq] at h <;> simp only at h <;> omega
  have hep : p.ep = some m.dst := by
    unfold pseudoLegal at hp
    simp only [hs, Bool.and_eq_true, pawnOk, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨-, -, (⟨h1, -⟩ | ⟨⟨⟨-, h1⟩, -⟩, -⟩) | ⟨-, h2⟩⟩ := hp
    · rw [shift_eq] at h1; simp only at h1; omega
    · rw [shift_eq] at h1; simp only at h1; omega
    · rcases h2 with h2 | h2
      · rw [hd] at h2; cases h2
      · exact h2
  obtain ⟨-, home, -, -, a1, a2, -⟩ := hI.ep _ hep
  rw [shift_eq] at a2
  have hv := hfr.2
  cases ht : p.turn <;> rw [ht] at a1 a2 hv <;>
    simp only [Color.opp, fwd, pawnRank, rankOf] at * <;> omega

theorem lastRank_seven {c : Color} {s : Sq} (h : rank s = lastRank c) : rankOf c s = 7 := by
  cases c <;> simp only [lastRank, rankOf] at * <;> omega

/-- The source square discovers `x`, and the man on the target square gives check. -/
theorem pair_moved {p : Position} {m : Move} (hI : Inv p) (hl : legal p m = true) {k x : Sq}
    (hk : moveBoard p m k = some ⟨p.turn.opp, .king⟩)
    (hx : Via (moveBoard p m) p.turn k m.src x)
    (hy : atkFrom (moveBoard p m) p.turn k m.dst = true) :
    okPair (moveBoard p m) p.turn k x m.dst = true ∧
      okPair (moveBoard p m) p.turn k m.dst x = true := by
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
  have hstep : ∀ t : Int, shift m.src (t, fwd p.turn) = some m.dst →
      Off p.turn m.src m.dst t 1 := by
    intro t h
    have := off_shift p.turn h
    rwa [fwd_sq] at this
  -- a pawn step, with or without promotion
  have pawn : ∀ kd, moveBoard p m m.dst = some ⟨p.turn, kd⟩ → Arrives p.turn m.dst kd →
      (∃ u, Unit3 u ∧ Off p.turn m.src m.dst u 1) →
      okPair (moveBoard p m) p.turn k x m.dst = true ∧
        okPair (moveBoard p m) p.turn k m.dst x = true := by
    rintro kd e hk ⟨u, hu, ho⟩
    rcases hk with ⟨rfl, -⟩ | ⟨h1, h2⟩
    · exact pair_pawn hx e hy (.inl ⟨u, hu, ho⟩)
    · exact pair_promo hx h1 e hy (lastRank_seven h2) hu ho
  cases hsh with
  | plain kd hkd hsrc _ e =>
    obtain ⟨h0, hg⟩ := hdelta _ e
    have hq : moveBoard p m m.dst = some ⟨p.turn, kd⟩ := by rw [e, mv_dst]
    have hking : kd ≠ .king := by
      rintro rfl; exact no_king_check hs hk hy hq
    unfold pseudoLegal at hp
    simp only [hsrc, Bool.and_eq_true] at hp
    refine pair_officer h0 hg hx hsrc hq hy hkd hking ?_ ?_ ?_
    · rintro rfl
      have h2 := hp.2
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h2
      exact h2.2
    · rintro rfl
      have h2 := hp.2
      simp only [Bool.and_eq_true] at h2
      obtain ⟨d, hd, i, h1, h2, -⟩ := slideOk_spec h2.2
      exact ⟨d, hd, i, h1.1, h2⟩
    · rintro rfl
      have h2 := hp.2
      simp only [Bool.and_eq_true] at h2
      obtain ⟨d, hd, i, h1, h2, -⟩ := slideOk_spec h2.2
      exact ⟨d, hd, i, h1.1, h2⟩
  | push kd _ _ h hk e =>
    exact pawn kd (by rw [e, mv_dst]) hk ⟨0, .inr (.inl rfl), hstep 0 h⟩
  | double _ _ _ _ _ _ h e =>
    refine pair_pawn hx (by rw [e, mv_dst]) hy (.inr ?_)
    have := off_shift p.turn h
    rwa [Int.mul_left_comm, fwd_sq] at this
  | capture kd _ _ _ h hk e =>
    refine pawn kd (by rw [e, mv_dst]) hk ?_
    rcases h with h | h
    · exact ⟨1, .inr (.inr rfl), hstep 1 h⟩
    · exact ⟨-1, .inl rfl, hstep (-1) h⟩
  | enPassant cap _ _ _ h hr e =>
    refine pawn .pawn (by rw [e, mv_dst]) (.inl ⟨rfl, hr⟩) ?_
    rcases h with h | h
    · exact ⟨1, .inr (.inr rfl), hstep 1 h⟩
    · exact ⟨-1, .inl rfl, hstep (-1) h⟩
  | castle r t _ _ _ _ _ _ _ _ _ hrd htd e =>
    have hq : moveBoard p m m.dst = some ⟨p.turn, .king⟩ := by
      rw [e, mv_ne _ _ hrd.symm htd.symm, mv_dst]
    exact absurd hq (no_king_check hs hk hy)

/-- Two different checkers form a possible double check. -/
theorem double_step {p : Position} {m : Move} (hI : Inv p) (hl : legal p m = true) {k x y : Sq}
    (hk : moveBoard p m k = some ⟨p.turn.opp, .king⟩)
    (hx : atkFrom (moveBoard p m) p.turn k x = true)
    (hy : atkFrom (moveBoard p m) p.turn k y = true) (hne : x ≠ y) :
    okPair (moveBoard p m) p.turn k x y = true := by
  rcases checker_cases hI hl hk with ⟨t, h⟩ | h | ⟨cap, h1, h2, h3, h4, h5, -, h⟩
  · exact absurd ((h x hx).trans (h y hy).symm) hne
  · rcases h.pair hx hy hne with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact (pair_moved hI hl hk h hx).2
    · exact (pair_moved hI hl hk h hy).1
    · exact h.elim
    · exact h.elim
  · have hr := ep_rank hI (by unfold legal at hl; simp at hl; exact hl.1) h1 h2 h3
    have hr' : rankOf p.turn cap = 4 := by
      rw [← hr]; unfold rankOf; rw [h5]
    have hadj : (file cap : Int) = file m.src + 1 ∨ (file cap : Int) = file m.src - 1 := by
      rcases h3 with h | h <;> rw [shift_eq] at h <;> simp only at h <;> omega
    rcases h.pair hx hy hne with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨-, g1, g2⟩ | ⟨-, g1, g2⟩
    · exact (pair_moved hI hl hk h hx).2
    · exact (pair_moved hI hl hk h hy).1
    · exact (pair_ep g1 g2 hne hr hr' hadj).1
    · exact (pair_ep g1 g2 hne.symm hr hr' hadj).2

theorem no_check_initial : checkers initial.board .black 4 = [] := by decide +kernel

theorem initial_king : ∀ k, initial.board k = some ⟨.white, .king⟩ → k = 4 := by decide +kernel

/-- Condition C(DK) holds in every reachable position, for every `DK`. -/
theorem reachable_double (DK : Nat) {p : Position} (h : Reachable p) : DoubleCheck DK p := by
  cases h with
  | start =>
    apply atKing_of
    intro k hk
    rw [initial_king k hk]
    have h0 : checkers initial.board initial.turn.opp 4 = [] := no_check_initial
    simp only [h0, List.filter_nil]
  | @step p m hp hl =>
    have hI := reachable_inv hp
    apply atKing_of
    intro k hk
    simp only [apply, opp_opp] at hk ⊢
    have hn := (checkers_nodup (moveBoard p m) p.turn k).sublist
      (List.filter_sublist (p := within (moveBoard p m) DK k))
    have hc : ∀ x ∈ (checkers (moveBoard p m) p.turn k).filter (within (moveBoard p m) DK k),
        atkFrom (moveBoard p m) p.turn k x = true := by
      intro x hx
      exact mem_checkers.1 (List.mem_filter.1 hx).1
    have h2 := length_le_two hn (fun x hx y hy z hz => by
      rcases checker_cases hI hl hk with ⟨t, h⟩ | h | ⟨cap, -, -, -, -, -, -, h⟩
      · exact .inl ((h x (hc x hx)).trans (h y (hc y hy)).symm)
      · exact h.three (hc x hx) (hc y hy) (hc z hz)
      · exact h.three (hc x hx) (hc y hy) (hc z hz))
    revert hn hc h2
    generalize (checkers (moveBoard p m) p.turn k).filter (within (moveBoard p m) DK k) = l
    intro hn hc h2
    match l, hn, hc, h2 with
    | [], _, _, _ => rfl
    | [_], _, _, _ => rfl
    | [x, y], hn, hc, _ =>
      exact double_step hI hl hk (hc x (by simp)) (hc y (by simp)) (by
        rintro rfl; simp at hn)
    | _ :: _ :: _ :: _, _, _, h2 => simp at h2

end Chess
