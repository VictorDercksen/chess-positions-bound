import ChessBound.InvariantFacing
/-!
# Geometry: shifts, rays and attacks
-/

namespace Chess

theorem file_lt (s : Sq) : file s < 8 := Nat.mod_lt _ (by decide)
theorem rank_lt (s : Sq) : rank s < 8 := by unfold rank; omega

theorem sq_ext {s t : Sq} (hf : file s = file t) (hr : rank s = rank t) : s = t := by
  apply Fin.ext
  unfold file rank at *
  omega

theorem mkSq_eq {f r : Int} {t : Sq} :
    mkSq f r = some t ↔ (file t : Int) = f ∧ (rank t : Int) = r := by
  have hf := file_lt t
  have hr := rank_lt t
  unfold mkSq
  split
  · rename_i h
    constructor
    · intro e
      have e := congrArg Fin.val (Option.some.inj e)
      simp only at e
      unfold file rank
      omega
    · rintro ⟨h1, h2⟩
      congr 1
      apply Fin.ext
      unfold file rank at *
      simp only
      omega
  · rename_i h
    constructor
    · intro e; cases e
    · rintro ⟨h1, h2⟩
      exact absurd (by omega) h

theorem shift_eq {s t : Sq} {d : Int × Int} :
    shift s d = some t ↔ (file t : Int) = file s + d.1 ∧ (rank t : Int) = rank s + d.2 := mkSq_eq

theorem shift_symm {s t : Sq} {d : Int × Int} (h : shift s d = some t) :
    shift t (-d.1, -d.2) = some s := by
  rw [shift_eq] at *
  simp only
  omega

theorem mkSq_exists {f r : Int} (h : 0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8) : ∃ t, mkSq f r = some t := by
  unfold mkSq
  rw [dite_eq_left h]
  exact ⟨_, rfl⟩

/-! ## Rays -/

/-- Walking along a ray: reaching `dst` through squares satisfying `Q`. -/
theorem takeWhile_split {f : Int → Option Sq} {Q : Sq → Bool} {dst : Sq} (l : List Int)
    (hl : l.Pairwise (· < ·)) (hm : dst ∈ l.filterMap f)
    (ha : ((l.filterMap f).takeWhile (· != dst)).all Q = true) :
    ∃ k ∈ l, f k = some dst ∧ ∀ j ∈ l, j < k → ∀ u, f j = some u → Q u = true := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons_none hfa] at hm ha
      obtain ⟨k, hk, h1, h2⟩ := ih hl.2 hm ha
      refine ⟨k, List.mem_cons_of_mem _ hk, h1, ?_⟩
      intro j hj hjk u hu
      cases hj with
      | head => rw [hfa] at hu; cases hu
      | tail _ hj => exact h2 j hj hjk u hu
    | some v =>
      rw [List.filterMap_cons_some hfa] at hm ha
      by_cases hv : v = dst
      · subst hv
        refine ⟨a, List.mem_cons_self, hfa, ?_⟩
        intro j hj hjk
        cases hj with
        | head => exact absurd hjk (Int.lt_irrefl _)
        | tail _ hj => exact absurd (hl.1 j hj) (by omega)
      · have hm' : dst ∈ l.filterMap f := by
          cases hm with
          | head => exact absurd rfl hv
          | tail _ h => exact h
        rw [List.takeWhile_cons_of_pos (by simpa using hv), List.all_cons, Bool.and_eq_true] at ha
        obtain ⟨k, hk, h1, h2⟩ := ih hl.2 hm' ha.2
        refine ⟨k, List.mem_cons_of_mem _ hk, h1, ?_⟩
        intro j hj hjk u hu
        cases hj with
        | head => rw [hfa] at hu; cases hu; exact ha.1
        | tail _ hj => exact h2 j hj hjk u hu

theorem firstMan_eq {f : Int → Option Sq} {b : Board} {s : Sq} {v : Piece} {k : Int}
    (l : List Int) (hl : l.Pairwise (· < ·)) (hk : k ∈ l) (hs : f k = some s) (hb : b s = some v)
    (he : ∀ j ∈ l, j < k → ∀ u, f j = some u → b u = none) :
    firstMan b (l.filterMap f) = some v := by
  unfold firstMan
  induction l with
  | nil => cases hk
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases hk with
    | head => rw [List.filterMap_cons_some hs, List.findSome?_cons, hb]
    | tail _ hk =>
      have ih' := ih hl.2 hk (fun j hj => he j (List.mem_cons_of_mem _ hj))
      cases hfa : f a with
      | none => rw [List.filterMap_cons_none hfa]; exact ih'
      | some u =>
        rw [List.filterMap_cons_some hfa, List.findSome?_cons,
          he a List.mem_cons_self (hl.1 k hk) u hfa]
        exact ih'

def steps : List Int := [1, 2, 3, 4, 5, 6, 7]

theorem steps_sorted : steps.Pairwise (· < ·) := by decide
theorem mem_steps {k : Int} : k ∈ steps ↔ 1 ≤ k ∧ k ≤ 7 := by
  simp [steps]; omega

theorem slideOk_spec {b : Board} {ds : List (Int × Int)} {src dst : Sq}
    (h : slideOk b ds src dst = true) : ∃ d ∈ ds, ∃ k : Int, (1 ≤ k ∧ k ≤ 7) ∧
      shift src (k * d.1, k * d.2) = some dst ∧
      ∀ j : Int, 1 ≤ j → j < k → ∀ u, shift src (j * d.1, j * d.2) = some u → b u = none := by
  unfold slideOk at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, h⟩ := h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨k, hk, h1, h2⟩ := takeWhile_split steps steps_sorted h.1 h.2
  rw [mem_steps] at hk
  refine ⟨d, hd, k, hk, h1, ?_⟩
  intro j hj hjk u hu
  have := h2 j (mem_steps.mpr (by omega)) hjk u hu
  simpa using this

/-- A slide seen from its destination. -/
theorem slide_back {b : Board} {src dst : Sq} {d : Int × Int} {k : Int} {v : Piece}
    (hk : 1 ≤ k ∧ k ≤ 7) (h1 : shift src (k * d.1, k * d.2) = some dst)
    (h2 : ∀ j : Int, 1 ≤ j → j < k → ∀ u, shift src (j * d.1, j * d.2) = some u → b u = none)
    (hs : b src = some v) : firstMan b (ray dst (-d.1, -d.2)) = some v := by
  refine firstMan_eq (k := k) (s := src) steps steps_sorted (mem_steps.mpr hk) ?_ hs ?_
  · rw [shift_eq] at *
    simp only [Int.mul_neg] at *
    omega
  · intro j hj hjk u hu
    rw [mem_steps] at hj
    apply h2 (k - j) (by omega) (by omega)
    rw [shift_eq] at *
    simp only [Int.mul_neg, Int.sub_mul] at *
    omega

/-! ## A king cannot be captured -/

theorem kingSafe_spec {b : Board} {c : Color} {s : Sq} (h : kingSafe b c = true)
    (hs : b s = some ⟨c, .king⟩) : attacked b c.opp s = false := by
  unfold kingSafe at h
  rw [List.all_eq_true] at h
  have := h s (mem_allSq s)
  rw [hs] at this
  simpa using this

theorem opp_opp (c : Color) : c.opp.opp = c := by cases c <;> rfl
theorem opp_ne (c : Color) : c.opp ≠ c := by cases c <;> decide
theorem eq_or_opp (c c' : Color) : c' = c ∨ c' = c.opp := by
  cases c <;> cases c' <;> simp [Color.opp]

theorem neg_mem_knight : ∀ d ∈ knightDirs, (-d.1, -d.2) ∈ knightDirs := by decide
theorem neg_mem_king : ∀ d ∈ kingDirs, (-d.1, -d.2) ∈ kingDirs := by decide
theorem neg_mem_rook : ∀ d ∈ rookDirs, (-d.1, -d.2) ∈ rookDirs := by decide
theorem neg_mem_bishop : ∀ d ∈ bishopDirs, (-d.1, -d.2) ∈ bishopDirs := by decide

theorem has_of {b : Board} {c : Color} {k : Kind} {src dst : Sq} {ds : List (Int × Int)}
    {d : Int × Int} (hs : b src = some ⟨c, k⟩) (hd : (-d.1, -d.2) ∈ ds)
    (h : shift src d = some dst) :
    (ds.any fun d => (shift dst d).any fun s => b s == some ⟨c, k⟩) = true := by
  rw [List.any_eq_true]
  refine ⟨_, hd, ?_⟩
  rw [shift_symm h]
  simp [hs]

theorem slides_of {b : Board} {c : Color} {k k' : Kind} {src dst : Sq} {ds ds' : List (Int × Int)}
    (hs : b src = some ⟨c, k'⟩) (hk : k' = k ∨ k' = .queen)
    (hds : ∀ d ∈ ds', (-d.1, -d.2) ∈ ds) (h : slideOk b ds' src dst = true) :
    (ds.any fun d =>
      let m := firstMan b (ray dst d)
      m == some ⟨c, k⟩ || m == some ⟨c, .queen⟩) = true := by
  obtain ⟨d, hd, j, hj, h1, h2⟩ := slideOk_spec h
  rw [List.any_eq_true]
  refine ⟨_, hds d hd, ?_⟩
  simp only [slide_back hj h1 h2 hs]
  rcases hk with rfl | rfl <;> simp

theorem slideOk_king {b : Board} {src dst : Sq} (h : slideOk b kingDirs src dst = true) :
    slideOk b rookDirs src dst = true ∨ slideOk b bishopDirs src dst = true := by
  unfold slideOk kingDirs at h
  rw [List.any_append, Bool.or_eq_true] at h
  exact h

/-- A castling destination is empty. -/
theorem isEmptyAt_spec {b : Board} {f r : Nat} {t : Sq} (h : isEmptyAt b f r = true)
    (hf : file t = f) (hr : rank t = r) : b t = none := by
  unfold isEmptyAt at h
  have : mkSq f r = some t := mkSq_eq.mpr (by omega)
  rw [this] at h
  simpa using h

/-- The unfolded content of a castling move. -/
theorem isCastle_spec {p : Position} {m : Move} (h : isCastle p m = true) :
    rank m.src = homeRank p.turn ∧ file m.src = 4 ∧ rank m.dst = homeRank p.turn ∧
    ((file m.dst = 6 ∧ p.castling.kingside p.turn = true ∧
        isEmptyAt p.board 5 (homeRank p.turn) = true ∧
        isEmptyAt p.board 6 (homeRank p.turn) = true) ∨
     (file m.dst = 2 ∧ p.castling.queenside p.turn = true ∧
        isEmptyAt p.board 2 (homeRank p.turn) = true ∧
        isEmptyAt p.board 3 (homeRank p.turn) = true)) := by
  unfold isCastle at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, _⟩, _⟩ | ⟨⟨⟨⟨⟨⟨a, b⟩, _⟩, c⟩, d⟩, _⟩, _⟩
  · exact .inl ⟨a, b, c, d⟩
  · exact .inr ⟨a, b, c, d⟩

theorem not_king {p : Position} {m : Move} (hI : Inv p) (h : pseudoLegal p m = true) (c : Color) :
    p.board m.dst ≠ some ⟨c, .king⟩ := by
  intro hK
  unfold pseudoLegal at h
  split at h
  · cases h
  rename_i c0 k hs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, hown⟩, h⟩ := h
  have hc : c = p.turn.opp := by
    rcases eq_or_opp p.turn c with rfl | h
    · rw [hK] at hown; simp at hown
    · exact h
  subst hc
  have hA := kingSafe_spec hI.safe hK
  rw [opp_opp] at hA
  unfold attacked at hA
  simp only [Bool.or_eq_false_iff] at hA
  obtain ⟨⟨⟨⟨aN, aK⟩, aP⟩, aR⟩, aB⟩ := hA
  cases k with
  | pawn =>
    simp only [pawnOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨-, (h | h) | ⟨h, -⟩⟩ := h
    · rw [hK] at h; cases h.2
    · rw [hK] at h; cases h.1.2
    · rcases h with h | h
      · rw [has_of hs (by simp) h] at aP; cases aP
      · rw [has_of hs (by simp) h] at aP; cases aP
  | knight =>
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨-, d, hd, h⟩ := h
    rw [has_of hs (neg_mem_knight d hd) h] at aN; cases aN
  | bishop =>
    simp only [Bool.and_eq_true] at h
    rw [slides_of hs (.inl rfl) neg_mem_bishop h.2] at aB; cases aB
  | rook =>
    simp only [Bool.and_eq_true] at h
    rw [slides_of hs (.inl rfl) neg_mem_rook h.2] at aR; cases aR
  | queen =>
    simp only [Bool.and_eq_true] at h
    rcases slideOk_king h.2 with h | h
    · rw [slides_of hs (.inr rfl) neg_mem_rook h] at aR; cases aR
    · rw [slides_of hs (.inr rfl) neg_mem_bishop h] at aB; cases aB
  | king =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨-, ⟨d, hd, h⟩ | h⟩ := h
    · rw [has_of hs (neg_mem_king d hd) h] at aK; cases aK
    · obtain ⟨-, -, hr, ⟨hf, -, -, he⟩ | ⟨hf, -, he, -⟩⟩ := isCastle_spec h
      · rw [isEmptyAt_spec he hf hr] at hK; cases hK
      · rw [isEmptyAt_spec he hf hr] at hK; cases hK

end Chess
