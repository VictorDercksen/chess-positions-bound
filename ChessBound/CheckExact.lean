import ChessBound.CheckDouble
import ChessBound.CheckPat
/-!
# The last move and the exact patterns of double checks

The cases of the last move are the same as in `CheckDouble.lean`, but the source square is kept: it is one
of the empty squares between the king and the discovered slider. All geometry is done on the board seen
from the side that gives check (`seen`), where its pawns move towards rank 7.
-/

namespace Chess.DC

/-! ## The board seen from one side -/

theorem file_flipR (s : Sq) : file (flipR s) = file s := by unfold file flipR; simp only; omega
theorem rank_flipR (s : Sq) : rank (flipR s) = 7 - rank s := by unfold rank flipR; simp only; omega

theorem file_side (c : Color) (s : Sq) : file (side c s) = file s := by
  cases c
  · rfl
  · exact file_flipR s

theorem rank_side (c : Color) (s : Sq) : (rank (side c s) : Int) = rankOf c s := by
  cases c
  · rfl
  · have := rank_lt s
    simp only [side, rank_flipR, rankOf]; omega

theorem side_side (c : Color) (s : Sq) : side c (side c s) = s := by
  cases c
  · rfl
  · apply sq_ext
    · simp only [side, file_flipR]
    · have := rank_lt s
      simp only [side, rank_flipR]; omega

theorem side_inj {c : Color} {s t : Sq} (h : side c s = side c t) : s = t := by
  rw [← side_side c s, h, side_side]

/-- The board seen from side `c`; the colors of the men are kept. -/
def seen (c : Color) (b : Board) : Board := fun s => b (side c s)

theorem seen_side (c : Color) (b : Board) (s : Sq) : seen c b (side c s) = b s := by
  unfold seen; rw [side_side]

/-- A direction seen from side `c`. -/
def dirS (c : Color) (d : Int × Int) : Int × Int := (d.1, fwd c * d.2)

theorem dirS_king (c : Color) : ∀ d ∈ kingDirs, dirS c d ∈ kingDirs := by cases c <;> decide
theorem dirS_rook (c : Color) : ∀ d ∈ rookDirs, dirS c d ∈ rookDirs := by cases c <;> decide
theorem dirS_bishop (c : Color) : ∀ d ∈ bishopDirs, dirS c d ∈ bishopDirs := by cases c <;> decide
theorem dirS_knight (c : Color) : ∀ d ∈ knightDirs, dirS c d ∈ knightDirs := by cases c <;> decide

theorem shift_side {c : Color} {s t : Sq} {d : Int × Int} :
    shift (side c s) (dirS c d) = some (side c t) ↔ shift s d = some t := by
  have h1 := rank_side c s
  have h2 := rank_side c t
  rw [shift_eq, shift_eq, file_side, file_side, h1, h2]
  have := rank_lt s
  have := rank_lt t
  cases c <;> simp only [dirS, fwd, rankOf] <;> omega

theorem dirS_mul (c : Color) (n : Int) (d : Int × Int) :
    dirS c (n * d.1, n * d.2) = (n * (dirS c d).1, n * (dirS c d).2) := by
  simp only [dirS, Int.mul_left_comm]

theorem _root_.Chess.LineAt.seen {b : Board} {k x : Sq} {d : Int × Int} {n : Int} (c : Color)
    (h : LineAt b k x d n) : LineAt (seen c b) (side c k) (side c x) (dirS c d) n := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [← dirS_mul]; exact shift_side.2 h.2.1
  · intro j h1 h2 u hu
    rw [← side_side c u, ← dirS_mul, shift_side] at hu
    exact h.2.2 j h1 h2 _ hu

theorem _root_.Chess.Slid.seen {kd : Kind} {d : Int × Int} (c : Color) (h : Slid kd d) : Slid kd (dirS c d) :=
  h.imp (fun h => ⟨h.1, dirS_rook c d h.2⟩) (fun h => ⟨h.1, dirS_bishop c d h.2⟩)

theorem dirS_dirS (c : Color) (d : Int × Int) : dirS c (dirS c d) = d := by
  cases c <;> simp [dirS, fwd]

theorem _root_.Chess.Via.seen {b : Board} {c : Color} {k s x : Sq} (h : Via b c k s x) :
    Via (seen c b) c (side c k) (side c s) (side c x) := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨kd, dirS c d, n, j, by rw [seen_side]; exact a1, a2.seen c, a3.seen c, a4, a5, ?_⟩
  rw [← dirS_mul]; exact shift_side.2 a6

/-- Hits are seen as those of White: pawns stand below the king. -/
theorem _root_.Chess.Hits.seen {b : Board} {c : Color} {k x : Sq} {kd : Kind} (h : Hits b c k x kd) :
    Hits (seen c b) .white (side c k) (side c x) kd := by
  rcases h with ⟨h, d, hd, h1⟩ | ⟨h, d, hd, h1⟩ | ⟨h, h1⟩ | ⟨d, n, h, h1⟩
  · exact .inl ⟨h, _, dirS_knight c d hd, shift_side.2 h1⟩
  · exact .inr (.inl ⟨h, _, dirS_king c d hd, shift_side.2 h1⟩)
  · refine .inr (.inr (.inl ⟨h, ?_⟩))
    have e : ∀ a : Int, dirS c (a, -fwd c) = (a, -fwd .white) := by
      intro a; cases c <;> simp [dirS, fwd]
    exact h1.imp (fun h => by rw [← e]; exact shift_side.2 h) (fun h => by rw [← e]; exact shift_side.2 h)
  · exact .inr (.inr (.inr ⟨_, n, h.seen c, h1.seen c⟩))

/-! ## The squares between -/

theorem mem_betw {K X s : Sq} (h : s ∈ betw K X) : ∃ d ∈ kingDirs, ∃ m j : Int, m ≤ 7 ∧ 1 ≤ j ∧ j < m ∧
    shift K (m * d.1, m * d.2) = some X ∧ shift K (j * d.1, j * d.2) = some s := by
  unfold betw at h
  simp only [List.mem_flatMap] at h
  obtain ⟨d, hd, m, hm, h⟩ := h
  split at h
  · rename_i hx
    simp only [List.mem_filterMap, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨j, ⟨hj, hjm⟩, hs⟩ := h
    exact ⟨d, hd, m, j, (mem_dists.1 hm).2, (mem_dists.1 hj).1, hjm, by simpa using hx, hs⟩
  · cases h

theorem betw_line {B : Board} {K X : Sq} {d : Int × Int} {n : Int} (hd : d ∈ kingDirs)
    (h : LineAt B K X d n) : ∀ s ∈ betw K X, B s = none := by
  intro s hs
  obtain ⟨e, he, m, j, h1, h2, h3, h4, h5⟩ := mem_betw hs
  have h6 := h.2.1
  have h7 := h.1
  rw [shift_eq] at h4 h6
  have : d = e := dir_eq hd he h7.1 (by omega : 1 ≤ m) (by simp only at h4 h6; omega)
    (by simp only at h4 h6; omega)
  subst this
  have hmn : m = n := by
    have key : ∀ d ∈ kingDirs, d.1 = 1 ∨ d.1 = -1 ∨ d.2 = 1 ∨ d.2 = -1 := by decide
    simp only at h4 h6
    rcases key d hd with e | e | e | e <;> rw [e] at h4 h6 <;> omega
  subst hmn
  exact h.2.2 j h2 h3 s h5

/-- Nothing is between the king and a knight or a pawn. -/
theorem betw_short {K Y : Sq} {e : Int × Int} (h : shift K e = some Y)
    (h1 : (e.1 = 1 ∨ e.1 = -1) ∨ (e.2 = 1 ∨ e.2 = -1)) : ∀ s, s ∉ betw K Y := by
  intro s hs
  obtain ⟨d, hd, m, j, -, h2, h3, h4, -⟩ := mem_betw hs
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := kingDirs_unit d hd
  rw [shift_eq] at h h4
  simp only at h4
  have a1 : m * d.1 = e.1 := by omega
  have a2 : m * d.2 = e.2 := by omega
  have b1 : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by omega
  have b2 : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by omega
  rcases b1 with b | b | b <;> rcases b2 with b' | b' | b' <;> rw [b] at a1 <;> rw [b'] at a2 <;> omega

/-! ## Membership in the list of patterns -/

theorem gd_some {t : Bool} {q : Pat} (h : t = true) : gd t q = some q := by unfold gd; rw [ite_eq_left h]

theorem srcs_of {n j : Int} {q : Int → Bool} (hn : n ≤ 7) (h1 : 1 ≤ j) (h2 : j < n) (h : q j = true) :
    srcs n q = true := by
  unfold srcs
  rw [List.any_eq_true]
  exact ⟨j, mem_dists.2 ⟨h1, by omega⟩, by rw [h, Bool.and_true]; exact decide_eq_true h2⟩

theorem mem_all {K X : Sq} {d : Int × Int} {n : Int} {q : Pat} (hd : d ∈ kingDirs) (h2 : 2 ≤ n)
    (h7 : n ≤ 7) (hX : shift K (n * d.1, n * d.2) = some X)
    (hq : q ∈ patN K d n X ∨ q ∈ patBR K d n X ∨ q ∈ patP K d n X ∨ q ∈ patPr K d n X ∨
      q ∈ patEp K d n X) : q ∈ allPats K := by
  unfold allPats
  rw [List.mem_flatMap]
  refine ⟨d, hd, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨n, mem_dists.2 ⟨by omega, h7⟩, ?_⟩
  simp only [hX, ite_eq_left h2, List.mem_append]
  exact hq

theorem isO_rook : ∀ d ∈ rookDirs, isO d = true := by decide
theorem isO_bishop : ∀ d ∈ bishopDirs, isO d = false := by decide

/-- The kinds of a slider on a rank or file, or on a diagonal. -/
theorem slid_kinds {kd : Kind} {d : Int × Int} (h : Slid kd d) :
    kd ∈ if isO d then [Kind.rook, .queen] else [.bishop, .queen] := by
  rcases h with ⟨h, hd⟩ | ⟨h, hd⟩
  · rw [isO_rook d hd]; simpa using h
  · rw [isO_bishop d hd]; simpa using h

theorem hits_kinds {B : Board} {K Y : Sq} {kd : Kind} (h : Hits B .white K Y kd) (h1 : kd ≠ .pawn)
    (h2 : kd ≠ .king) : kd ∈ kindsAt K Y := by
  unfold kindsAt
  rcases h with ⟨rfl, d, hd, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨d, n, hs, hl⟩
  · have := knightDirs_skew d hd
    rw [shift_eq] at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · exact absurd h h2
  · exact absurd h h1
  · have hl1 := hl.1
    have h := hl.2.1
    rw [shift_eq] at h
    simp only at h
    rcases hs with ⟨hk, hd⟩ | ⟨hk, hd⟩
    · have key : ∀ d ∈ rookDirs, d.1 = 0 ∨ d.2 = 0 := by decide
      rw [ite_eq_left (by rcases key d hd with e | e <;> rw [e] at h <;> omega)]
      simpa using hk
    · have key : ∀ d ∈ bishopDirs, (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1) := by decide
      obtain ⟨k1, k2⟩ := key d hd
      have e1 : ¬(file K = file Y ∨ rank K = rank Y) ∧
          ((file K : Int) - file Y).natAbs = ((rank K : Int) - rank Y).natAbs := by
        rcases k1 with e | e <;> rcases k2 with e' | e' <;> rw [e, e'] at h <;> omega
      rw [ite_eq_right e1.1, ite_eq_left e1.2]
      simpa using hk

/-! ## The patterns after a move, seen from the side of the attacker -/

/-- The board shows the pattern (`Pat.fits` on the board seen from the attacking side). -/
def Shows (B : Board) (c : Color) (K : Sq) (q : Pat) : Prop :=
  (∀ s ∈ q.empty K, B s = none) ∧ (∃ kd ∈ q.kx, B q.x = some ⟨c, kd⟩) ∧
    ∃ kd ∈ q.ky K, B q.y = some ⟨c, kd⟩

theorem fits_iff {b : Board} {c : Color} {k : Sq} {q : Pat} :
    q.fits b c k = true ↔ Shows (seen c b) c (side c k) q := by
  unfold Pat.fits Shows seen
  simp [List.all_eq_true, List.any_eq_true, and_assoc]

/-- Some pattern with `x` on `X` and `y` on `Y` is on the board. -/
def Found (B : Board) (c : Color) (K X Y : Sq) : Prop :=
  ∃ q ∈ allPats K, q.x = X ∧ q.y = Y ∧ Shows B c K q

section
variable {B : Board} {c : Color} {K S X Y : Sq}

theorem shows_of {ty : PTy} {kx ky : Kind} (hx : B X = some ⟨c, kx⟩) (hy : B Y = some ⟨c, ky⟩)
    (h1 : ∀ s ∈ betw K X, B s = none) (h2 : ∀ s ∈ betw K Y, B s = none)
    (h3 : kx ∈ (Pat.mk ty X Y).kx) (h4 : ky ∈ (Pat.mk ty X Y).ky K) : Shows B c K ⟨ty, X, Y⟩ :=
  ⟨fun s hs => (List.mem_append.1 hs).elim (h1 s) (h2 s), ⟨kx, h3, hx⟩, ⟨ky, h4, hy⟩⟩

theorem mem_bind {α : Type} {l : List α} {f : α → Option Sq} {g : α → Sq → Option Pat} {a : α} {q : Pat}
    (ha : a ∈ l) (h1 : f a = some Y) (h2 : g a Y = some q) :
    q ∈ l.filterMap fun a => (f a).bind (g a) :=
  List.mem_filterMap.2 ⟨a, ha, by rw [h1]; exact h2⟩

/-- A knight moved from `S` to `Y`. -/
theorem found_knight (hx : Via B c K S X) (hy : B Y = some ⟨c, .knight⟩)
    (hh : Hits B .white K Y .knight) (hm : ∃ d ∈ knightDirs, shift S d = some Y) : Found B c K X Y := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := hx
  obtain ⟨d2, hd2, h2⟩ := hm
  have hh' : ∃ e ∈ knightDirs, shift K e = some Y := by
    rcases hh with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, _, h, -⟩
    · exact h
    · cases h
    · cases h
    · exact absurd rfl h.kind.1
  obtain ⟨e, he, h⟩ := hh'
  have hsk := knightDirs_skew e he
  have hb : ∀ s ∈ betw K Y, B s = none := fun s hs => by
    have key : ∀ e ∈ knightDirs, (e.1 = 1 ∨ e.1 = -1) ∨ (e.2 = 1 ∨ e.2 = -1) := by decide
    exact absurd hs (betw_short h (key e he) s)
  refine ⟨⟨if isO d then .kO else .kD, X, Y⟩, ?_, rfl, rfl, ?_⟩
  · refine mem_all a2.king (by omega) a3.1.2 a3.2.1 (.inl (mem_bind he h (gd_some ?_)))
    refine srcs_of a3.1.2 a4 a5 ?_
    have hk : (e.1 - j * d.1).natAbs * (e.2 - j * d.2).natAbs = 2 := by
      have key : ∀ d ∈ knightDirs, d.1.natAbs * d.2.natAbs = 2 := by decide
      rw [shift_eq] at a6 h2 h
      simp only at a6
      rw [show e.1 - j * d.1 = d2.1 by omega, show e.2 - j * d.2 = d2.2 by omega]
      exact key d2 hd2
    rw [hk]; rfl
  · refine shows_of a1 hy (betw_line a2.king a3) hb ?_ ?_
    · have := slid_kinds a2
      revert this
      cases isO d <;> exact id
    · cases isO d <;> exact List.mem_singleton.2 rfl

/-- A bishop or rook moved from `S` to `Y`; it did not attack along the line of `X`. -/
theorem found_slider {ky : Kind} (hx : Via B c K S X) (hy : B Y = some ⟨c, ky⟩)
    (hh : Hits B .white K Y ky) (hns : ∀ kd d n j, Slid kd d → LineAt B K X d n → 1 ≤ j → j < n →
      shift K (j * d.1, j * d.2) = some S → ¬Slid ky d)
    (hm : (ky = .bishop ∧ ∃ d ∈ bishopDirs, ∃ i : Int, 1 ≤ i ∧ shift S (i * d.1, i * d.2) = some Y) ∨
      (ky = .rook ∧ ∃ d ∈ rookDirs, ∃ i : Int, 1 ≤ i ∧ shift S (i * d.1, i * d.2) = some Y)) :
    Found B c K X Y := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := hx
  have hns := hns kd d n j a2 a3 a4 a5 a6
  have hh' : ∃ e m, Slid ky e ∧ LineAt B K Y e m := by
    rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
    · rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    · rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    · rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    · exact h
  obtain ⟨e, m, hs, hl⟩ := hh'
  have hkd : d ∈ rookDirs ∨ d ∈ bishopDirs := List.mem_append.1 a2.king
  have hmem : ∀ q : Pat, gd (isO e != isO d && srcs n fun j =>
        if isO d then (m * e.1 - j * d.1).natAbs == (m * e.2 - j * d.2).natAbs
        else m * e.1 == j * d.1 || m * e.2 == j * d.2)
      ⟨if isO d then .bO else .rD, X, Y⟩ = some q → q ∈ allPats K := by
    intro q hq
    refine mem_all a2.king (by omega) a3.1.2 a3.2.1 (.inr (.inl ?_))
    unfold patBR
    rw [List.mem_flatMap]
    exact ⟨e, hs.king, mem_bind (mem_dists.2 hl.1) hl.2.1 hq⟩
  have hl1 := hl.2.1
  rcases hm with ⟨rfl, d2, hd2, i, hi, h2⟩ | ⟨rfl, d2, hd2, i, hi, h2⟩
  · have hd : isO d = true := isO_rook d (hkd.resolve_right fun h => hns (.inr ⟨.inl rfl, h⟩))
    have he : isO e = false := by
      rcases hs with ⟨h | h, -⟩ | ⟨-, h⟩
      · cases h
      · cases h
      · exact isO_bishop e h
    rw [hd, he] at hmem
    refine ⟨_, hmem _ (gd_some ?_), rfl, rfl, ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨rfl, srcs_of a3.1.2 a4 a5 ?_⟩
      have key : ∀ d ∈ bishopDirs, (d.1 = 1 ∨ d.1 = -1) ∧ (d.2 = 1 ∨ d.2 = -1) := by decide
      rw [shift_eq] at a6 h2 hl1
      simp only at a6 h2 hl1
      have e1 : m * e.1 - j * d.1 = i * d2.1 := by omega
      have e2 : m * e.2 - j * d.2 = i * d2.2 := by omega
      simp only [ite_true, beq_iff_eq]
      rw [e1, e2]
      obtain ⟨k1, k2⟩ := key d2 hd2
      rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rw [k1, k2] <;> omega
    · have hk := slid_kinds a2
      rw [hd] at hk
      exact shows_of a1 hy (betw_line a2.king a3) (betw_line hs.king hl) hk (List.mem_singleton.2 rfl)
  · have hd : isO d = false := isO_bishop d (hkd.resolve_left fun h => hns (.inl ⟨.inl rfl, h⟩))
    have he : isO e = true := by
      rcases hs with ⟨-, h⟩ | ⟨h | h, -⟩
      · exact isO_rook e h
      · cases h
      · cases h
    rw [hd, he] at hmem
    refine ⟨_, hmem _ (gd_some ?_), rfl, rfl, ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨rfl, srcs_of a3.1.2 a4 a5 ?_⟩
      have key : ∀ d ∈ rookDirs, d.1 = 0 ∨ d.2 = 0 := by decide
      rw [shift_eq] at a6 h2 hl1
      simp only at a6 h2 hl1
      simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, beq_iff_eq]
      rcases key d2 hd2 with k | k <;> rw [k] at h2 <;> omega
    · have hk := slid_kinds a2
      rw [hd] at hk
      exact shows_of a1 hy (betw_line a2.king a3) (betw_line hs.king hl) hk (List.mem_singleton.2 rfl)

/-- A pawn moved from `S` to `Y`. -/
theorem found_pawn (hx : Via B c K S X) (hy : B Y = some ⟨c, .pawn⟩) (hh : Hits B .white K Y .pawn)
    (hm : (∃ u, Unit3 u ∧ shift S (u, 1) = some Y) ∨ shift S (0, 2) = some Y) : Found B c K X Y := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := hx
  have hh' : ∃ v : Int, (v = 1 ∨ v = -1) ∧ shift K (v, -1) = some Y := by
    rcases hh with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨_, _, h, -⟩
    · cases h
    · cases h
    · exact ⟨1, .inl rfl, h⟩
    · exact ⟨-1, .inr rfl, h⟩
    · exact absurd rfl h.kind.2
  obtain ⟨v, hv, h⟩ := hh'
  have hnot : ¬((file Y : Int) = file K + 1 * d.1 ∧ (rank Y : Int) = rank K + 1 * d.2) := by
    intro h
    have := a3.2.2 1 (by omega) (by omega) Y (shift_eq.2 h)
    rw [hy] at this; cases this
  have hdir : (d = (0, -1)) ∧ j = 2 := by
    have hs : ∃ u w : Int, ((u = -1 ∨ u = 0 ∨ u = 1) ∧ w = 1 ∨ u = 0 ∧ w = 2) ∧
        (file Y : Int) = file S + u ∧ (rank Y : Int) = rank S + w := by
      rcases hm with ⟨u, hu, h⟩ | h <;> rw [shift_eq] at h
      · exact ⟨u, 1, .inl ⟨hu, rfl⟩, h⟩
      · exact ⟨0, 2, .inr ⟨rfl, rfl⟩, h⟩
    obtain ⟨u, w, huw, hs⟩ := hs
    rw [shift_eq] at h a6
    have hd := a2.king
    clear hm hh a3 a1 hy
    simp only [kingDirs, rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h a6 hnot <;>
      first
        | exact ⟨rfl, by omega⟩
        | (exfalso; omega)
  obtain ⟨rfl, rfl⟩ := hdir
  refine ⟨⟨.pO, X, Y⟩, ?_, rfl, rfl, ?_⟩
  · refine mem_all a2.king (by omega) a3.1.2 a3.2.1 (.inr (.inr (.inl ?_)))
    refine mem_bind (a := (v, -1)) (by rcases hv with rfl | rfl <;> simp) h (gd_some ?_)
    rw [Bool.and_eq_true]
    exact ⟨rfl, decide_eq_true a5⟩
  · exact shows_of a1 hy (betw_line a2.king a3)
      (fun s hs => absurd hs (betw_short h (.inr (.inr rfl)) s)) (slid_kinds a2) (List.mem_singleton.2 rfl)

/-- A pawn was promoted on `Y`. -/
theorem found_promo {ky : Kind} (hx : Via B c K S X) (hne : X ≠ Y) (hy : B Y = some ⟨c, ky⟩)
    (hh : Hits B .white K Y ky) (h1 : ky ≠ .pawn) (h2 : ky ≠ .king) (h7 : rank Y = 7)
    (hm : ∃ u, Unit3 u ∧ shift S (u, 1) = some Y) : Found B c K X Y := by
  obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := hx
  obtain ⟨u, hu, hm⟩ := hm
  have hky := hits_kinds hh h1 h2
  have hb : (∀ s ∈ betw K Y, B s = none) ∧ vis K d Y = true := by
    unfold vis
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    rcases hh with ⟨-, e, he, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨e, m, hs, hl⟩
    · refine ⟨fun s hs => ?_, .inl ⟨e, he, h⟩⟩
      have key : ∀ e ∈ knightDirs, (e.1 = 1 ∨ e.1 = -1) ∨ (e.2 = 1 ∨ e.2 = -1) := by decide
      exact absurd hs (betw_short h (key e he) s)
    · exact absurd h h2
    · exact absurd h h1
    · refine ⟨betw_line hs.king hl, .inr ⟨e, hs.king, ?_, m, mem_dists.2 hl.1, hl.2.1⟩⟩
      rintro rfl
      exact hne (line_unique (by rw [a1]; simp) (by rw [hy]; simp) a3 hl)
  refine ⟨⟨if isO d then .prO else .prD, X, Y⟩, ?_, rfl, rfl, ?_⟩
  · refine mem_all a2.king (by omega) a3.1.2 a3.2.1 (.inr (.inr (.inr (.inl ?_))))
    have hf := file_lt Y
    refine mem_bind (a := (file Y : Int)) ?_ (mkSq_eq.2 ⟨rfl, by omega⟩) (gd_some ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · rw [hb.2, Bool.and_true]
      refine srcs_of a3.1.2 a4 a5 ?_
      rw [shift_eq] at a6 hm
      simp only at a6 hm
      unfold Unit3 at hu
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
  · refine shows_of a1 hy (betw_line a2.king a3) hb.1 ?_ ?_
    · have := slid_kinds a2
      revert this
      cases isO d <;> exact id
    · cases isO d <;> exact hky

/-- Both were discovered by a capture en passant: `S` source square, `C` square of the captured pawn. -/
theorem found_ep {C : Sq} (hx : Via B c K S X) (hy : Via B c K C Y) (hne : X ≠ Y) (h4 : rank S = 4)
    (h4' : rank C = 4) (hadj : (file C : Int) = file S + 1 ∨ (file C : Int) = file S - 1) :
    Found B c K X Y ∨ Found B c K Y X := by
  -- the pattern, when the first line is the file
  have key : ∀ {S C X Y : Sq}, Via B c K S X → Via B c K C Y → rank S = 4 → rank C = 4 →
      ((file C : Int) = file S + 1 ∨ (file C : Int) = file S - 1) → file S = file K →
      rank K ≠ 4 → Found B c K X Y := by
    intro S C X Y hx hy h4 h4' hadj hf hr
    obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := hx
    obtain ⟨ke, e, m, i, b1, b2, b3, b4, b5, b6⟩ := hy
    have hd := a2.king
    have he := b2.king
    rw [shift_eq] at a6 b6
    have hk : (d.1 = 0 ∧ (d.2 = 1 ∨ d.2 = -1)) ∧ e.2 = d.2 ∧ (e.1 = 1 ∨ e.1 = -1) ∧
        (rank K : Int) + d.2 = 4 := by
      obtain ⟨⟨u1, u2⟩, u3, u4⟩ := kingDirs_unit d hd
      obtain ⟨⟨v1, v2⟩, v3, v4⟩ := kingDirs_unit e he
      have w1 : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by omega
      have w2 : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by omega
      have w3 : e.1 = -1 ∨ e.1 = 0 ∨ e.1 = 1 := by omega
      have w4 : e.2 = -1 ∨ e.2 = 0 ∨ e.2 = 1 := by omega
      simp only at a6 b6
      clear u1 u2 u3 u4 v1 v2 v3 v4 hd he a3 b3 a1 b1 a2 b2
      rcases w1 with w1 | w1 | w1 <;> rw [w1] at a6 ⊢ <;> try (exfalso; omega)
      rcases w2 with w2 | w2 | w2 <;> rw [w2] at a6 ⊢ <;> try (exfalso; omega)
      all_goals
        rcases w3 with w3 | w3 | w3 <;> rcases w4 with w4 | w4 | w4 <;> rw [w3, w4] at b6 <;> omega
    obtain ⟨⟨k1, k2⟩, k3, k4, k5⟩ := hk
    have hdO : isO d = true := by unfold isO; rw [k1]; rfl
    have heD : isO e = false := by
      unfold isO; rw [k3]
      rcases k4 with k4 | k4 <;> rcases k2 with k2 | k2 <;> rw [k4, k2] <;> rfl
    have g1 := slid_kinds a2
    have g2 := slid_kinds b2
    rw [hdO] at g1
    rw [heD] at g2
    refine ⟨⟨.ep, X, Y⟩, ?_, rfl, rfl,
      shows_of a1 b1 (betw_line hd a3) (betw_line he b3) g1 g2⟩
    refine mem_all hd (by omega) a3.1.2 a3.2.1 (.inr (.inr (.inr (.inr ?_))))
    unfold patEp
    rw [List.mem_flatMap]
    refine ⟨e.1, by rcases k4 with h | h <;> simp [h], ?_⟩
    refine mem_bind (a := m) (mem_dists.2 b3.1) ?_ (gd_some ?_)
    · have := b3.2.1; rwa [k3] at this
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
  -- one of the two squares is on the file of the king, and the king is not on their rank
  have hk : rank K ≠ 4 ∧ (file S = file K ∨ file C = file K) := by
    obtain ⟨kd, d, n, j, a1, a2, a3, a4, a5, a6⟩ := hx
    obtain ⟨ke, e, m, i, b1, b2, b3, b4, b5, b6⟩ := hy
    have hdd : d ≠ e := by
      rintro rfl
      exact hne (line_unique (by rw [a1]; simp) (by rw [b1]; simp) a3 b3)
    have hd := a2.king
    have he := b2.king
    rw [shift_eq] at a6 b6
    have nz : ∀ d ∈ kingDirs, d.1 ≠ 0 ∨ d.2 ≠ 0 := by decide
    have z1 := nz d hd
    have z2 := nz e he
    have hdd' : ¬(d.1 = e.1 ∧ d.2 = e.2) := fun h => hdd (Prod.ext h.1 h.2)
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := kingDirs_unit d hd
    obtain ⟨⟨v1, v2⟩, v3, v4⟩ := kingDirs_unit e he
    have w1 : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by omega
    have w2 : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by omega
    have w3 : e.1 = -1 ∨ e.1 = 0 ∨ e.1 = 1 := by omega
    have w4 : e.2 = -1 ∨ e.2 = 0 ∨ e.2 = 1 := by omega
    simp only at a6 b6
    clear u1 u2 u3 u4 v1 v2 v3 v4 hd he a3 b3 a1 b1 a2 b2 hdd key nz
    rcases w1 with w1 | w1 | w1 <;> rcases w2 with w2 | w2 | w2 <;> rw [w1, w2] at a6 hdd' <;>
      rcases w3 with w3 | w3 | w3 <;> rcases w4 with w4 | w4 | w4 <;> rw [w3, w4] at b6 hdd' <;>
      omega
  rcases hk.2 with h | h
  · exact .inl (key hx hy h4 h4' hadj h hk.1)
  · exact .inr (key hy hx h4' h4 (by omega) h hk.1)

end

end Chess.DC
