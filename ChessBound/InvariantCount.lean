import ChessBound.Inv
/-!
# Counting and facing under single-square updates
-/

namespace Chess

/-! ## Counts -/

/-- Number of squares whose (square, content) pair satisfies `P`. -/
def cntP (P : Sq → Option Piece → Bool) (b : Board) : Nat := cnt fun s => P s (b s)

theorem countP_update {α : Type} (l : List α) (f g : α → Bool) (s : α)
    (hn : l.Nodup) (hs : s ∈ l) (h : ∀ t, t ≠ s → f t = g t) :
    l.countP f + (g s).toNat = l.countP g + (f s).toNat := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    simp only [List.countP_cons]
    by_cases ha : a = s
    · subst ha
      have : l.countP f = l.countP g := by
        apply List.countP_congr
        intro x hx
        rw [h x (fun e => hn.1 (e ▸ hx))]
      rw [this]
      cases f a <;> cases g a <;> simp <;> omega
    · have hs' : s ∈ l := by
        cases hs with
        | head => exact absurd rfl ha
        | tail _ h => exact h
      have := ih hn.2 hs'
      rw [h a ha]
      omega

theorem allSq_nodup : allSq.Nodup := List.nodup_finRange 64
theorem mem_allSq (s : Sq) : s ∈ allSq := List.mem_finRange s

theorem setSq_same (b : Board) (s : Sq) (v : Option Piece) : setSq b s v s = v := by
  simp [setSq]

theorem setSq_ne (b : Board) {s t : Sq} (v : Option Piece) (h : t ≠ s) :
    setSq b s v t = b t := by simp [setSq, h]

theorem cntP_setSq (P : Sq → Option Piece → Bool) (b : Board) (s : Sq) (v : Option Piece) :
    cntP P (setSq b s v) + (P s (b s)).toNat = cntP P b + (P s v).toNat := by
  have := countP_update allSq (fun t => P t (setSq b s v t)) (fun t => P t (b t)) s
    allSq_nodup (mem_allSq s) (by intro t ht; simp [setSq_ne b v ht])
  simpa [cntP, cnt, setSq_same] using this

/-- Move the content of `s` to `d`, where it becomes `q`. -/
def mv (b : Board) (s d : Sq) (q : Piece) : Board := setSq (setSq b s none) d (some q)

theorem mv_dst (b : Board) (s d : Sq) (q : Piece) : mv b s d q d = some q := setSq_same ..

theorem mv_src (b : Board) {s d : Sq} (q : Piece) (h : s ≠ d) : mv b s d q s = none := by
  rw [mv, setSq_ne _ _ h, setSq_same]

theorem mv_ne (b : Board) {s d t : Sq} (q : Piece) (h : t ≠ s) (h' : t ≠ d) :
    mv b s d q t = b t := by rw [mv, setSq_ne _ _ h', setSq_ne _ _ h]

theorem cntP_mv (P : Sq → Option Piece → Bool) (hP : ∀ s, P s none = false) (b : Board)
    {s d : Sq} (q : Piece) (h : s ≠ d) :
    cntP P (mv b s d q) + (P s (b s)).toNat + (P d (b d)).toNat
      = cntP P b + (P d (some q)).toNat := by
  have h1 := cntP_setSq P b s none
  have h2 := cntP_setSq P (setSq b s none) d (some q)
  rw [setSq_ne _ _ (Ne.symm h)] at h2
  rw [hP] at h1
  simp only [mv, Bool.toNat_false] at *
  omega

@[simp] theorem piece_beq (c c' : Color) (k k' : Kind) :
    ((⟨c, k⟩ : Piece) == ⟨c', k'⟩) = (decide (c = c') && decide (k = k')) := by
  cases c <;> cases c' <;> cases k <;> cases k' <;> rfl

/-- The content test for one color and kind. -/
def isP (c : Color) (k : Kind) : Sq → Option Piece → Bool := fun _ x => x == some ⟨c, k⟩
def isB (c : Color) (dk : Bool) : Sq → Option Piece → Bool :=
  fun s x => x == some ⟨c, .bishop⟩ && isDark s == dk
def isM : Sq → Option Piece → Bool := fun _ x => x.isSome

theorem num_eq (b : Board) (c : Color) (k : Kind) : num b c k = cntP (isP c k) b := rfl
theorem bishopsOn_eq (b : Board) (c : Color) (dk : Bool) : bishopsOn b c dk = cntP (isB c dk) b :=
  rfl
theorem men_eq (b : Board) : men b = cntP isM b := rfl

/-- All counts of a color that enter `excess` are bounded by those of another board. -/
theorem excess_mono {b b' : Board} {c : Color}
    (hq : num b' c .queen ≤ num b c .queen) (hr : num b' c .rook ≤ num b c .rook)
    (hn : num b' c .knight ≤ num b c .knight)
    (h1 : bishopsOn b' c true ≤ bishopsOn b c true)
    (h2 : bishopsOn b' c false ≤ bishopsOn b c false) : excess b' c ≤ excess b c := by
  unfold excess
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.sub_le_sub_right hq _) (Nat.sub_le_sub_right hr _)) (Nat.sub_le_sub_right hn _))
    (Nat.sub_le_sub_right h1 _)) (Nat.sub_le_sub_right h2 _)

/-- What a relocation does to the mover's counts when the man keeps its kind. -/
theorem mv_own {b : Board} {s d : Sq} {c : Color} {k : Kind} (hs : b s = some ⟨c, k⟩)
    (hne : s ≠ d) (hd : ∀ k', b d ≠ some ⟨c, k'⟩) (hdark : k = .bishop → isDark s = isDark d) :
    num (mv b s d ⟨c, k⟩) c .king = num b c .king ∧
    num (mv b s d ⟨c, k⟩) c .pawn = num b c .pawn ∧
    excess (mv b s d ⟨c, k⟩) c ≤ excess b c := by
  have hk : ∀ k', num (mv b s d ⟨c, k⟩) c k' = num b c k' := by
    intro k'
    have := cntP_mv (isP c k') (fun _ => rfl) b ⟨c, k⟩ hne
    have e : isP c k' d (b d) = false := by simp [isP, hd k']
    rw [e, hs] at this
    simp only [num_eq, isP] at *
    simp at this
    omega
  have hb : ∀ dk, bishopsOn (mv b s d ⟨c, k⟩) c dk = bishopsOn b c dk := by
    intro dk
    have := cntP_mv (isB c dk) (fun _ => by simp [isB]) b ⟨c, k⟩ hne
    have e : isB c dk d (b d) = false := by simp [isB, hd .bishop]
    have e' : isB c dk s (some ⟨c, k⟩) = isB c dk d (some ⟨c, k⟩) := by
      by_cases hk : k = .bishop
      · simp [isB, hdark hk]
      · simp [isB, hk]
    rw [e, hs, e'] at this
    simp only [bishopsOn_eq]
    simp at this
    omega
  exact ⟨hk _, hk _, excess_mono (Nat.le_of_eq (hk _)) (Nat.le_of_eq (hk _))
    (Nat.le_of_eq (hk _)) (Nat.le_of_eq (hb _)) (Nat.le_of_eq (hb _))⟩

/-- What a promotion does to the mover's counts. -/
theorem mv_promo {b : Board} {s d : Sq} {c : Color} {k : Kind} (hs : b s = some ⟨c, .pawn⟩)
    (hne : s ≠ d) (hd : ∀ k', b d ≠ some ⟨c, k'⟩) (hk : isPromo (some k) = true) :
    num (mv b s d ⟨c, k⟩) c .king = num b c .king ∧
    num (mv b s d ⟨c, k⟩) c .pawn + 1 = num b c .pawn ∧
    excess (mv b s d ⟨c, k⟩) c ≤ excess b c + 1 := by
  have h1 : ∀ k', num (mv b s d ⟨c, k⟩) c k' + (decide (k' = .pawn)).toNat
      = num b c k' + (decide (k' = k)).toNat := by
    intro k'
    have := cntP_mv (isP c k') (fun _ => rfl) b ⟨c, k⟩ hne
    have e : isP c k' d (b d) = false := by simp [isP, hd k']
    rw [e, hs] at this
    simp only [num_eq]
    have e1 : isP c k' s (some ⟨c, .pawn⟩) = decide (k' = .pawn) := by
      cases k' <;> simp [isP]
    have e2 : isP c k' d (some ⟨c, k⟩) = decide (k' = k) := by
      simp [isP, eq_comm]
    rw [e1, e2] at this
    simpa using this
  have h2 : ∀ dk, bishopsOn (mv b s d ⟨c, k⟩) c dk
      = bishopsOn b c dk + (decide (k = .bishop) && isDark d == dk).toNat := by
    intro dk
    have := cntP_mv (isB c dk) (fun _ => by simp [isB]) b ⟨c, k⟩ hne
    have e : isB c dk d (b d) = false := by simp [isB, hd .bishop]
    rw [e, hs] at this
    have e1 : isB c dk s (some ⟨c, .pawn⟩) = false := by simp [isB]
    have e2 : isB c dk d (some ⟨c, k⟩) = (decide (k = .bishop) && isDark d == dk) := by
      simp [isB]
    rw [e1, e2] at this
    simpa [bishopsOn_eq] using this
  have hK := h1 .king
  have hP := h1 .pawn
  have hQ := h1 .queen
  have hR := h1 .rook
  have hN := h1 .knight
  have hT := h2 true
  have hF := h2 false
  cases k <;> simp [isPromo] at hk <;> simp at hK hP hQ hR hN hT hF <;>
    refine ⟨hK, hP, ?_⟩ <;> unfold excess <;> rw [hQ, hR, hN, hT, hF] <;>
    first
      | omega
      | (cases isDark d <;> simp <;> omega)

/-- What a relocation does to the other side: only the captured man disappears. -/
theorem mv_opp {b : Board} {s d : Sq} {c c' : Color} {q : Piece} (hq : q.color = c)
    (hc : c' ≠ c) (hs : ∀ k', b s ≠ some ⟨c', k'⟩)
    (hne : s ≠ d) (hd : b d ≠ some ⟨c', .king⟩) :
    num (mv b s d q) c' .king = num b c' .king ∧
    num (mv b s d q) c' .pawn + (b d == some ⟨c', .pawn⟩).toNat = num b c' .pawn ∧
    excess (mv b s d q) c' ≤ excess b c' := by
  have hq' : ∀ k', some q ≠ some ⟨c', k'⟩ := by
    intro k' e
    cases e
    exact hc hq
  have h1 : ∀ k', num (mv b s d q) c' k' + (b d == some ⟨c', k'⟩).toNat = num b c' k' := by
    intro k'
    have := cntP_mv (isP c' k') (fun _ => rfl) b q hne
    simp only [isP, beq_eq_false_iff_ne.mpr (hs k'), beq_eq_false_iff_ne.mpr (hq' k')] at this
    simpa [num_eq] using this
  have h2 : ∀ dk, bishopsOn (mv b s d q) c' dk ≤ bishopsOn b c' dk := by
    intro dk
    have := cntP_mv (isB c' dk) (fun _ => by simp [isB]) b q hne
    simp only [isB, beq_eq_false_iff_ne.mpr (hs _), beq_eq_false_iff_ne.mpr (hq' _)] at this
    simp at this
    simp only [bishopsOn_eq]
    unfold isB at *
    omega
  have h3 := fun k' => Nat.le.intro (h1 k')
  refine ⟨?_, h1 _, excess_mono (h3 _) (h3 _) (h3 _) (h2 _) (h2 _)⟩
  have := h1 .king
  rw [beq_eq_false_iff_ne.mpr hd] at this
  simpa using this

theorem mv_men {b : Board} {s d : Sq} {q : Piece} (hs : (b s).isSome) (hne : s ≠ d) :
    men (mv b s d q) + (b d).isSome.toNat = men b := by
  have := cntP_mv isM (fun _ => rfl) b q hne
  simp only [isM, hs] at this
  simp at this
  simp only [men_eq]
  unfold isM at *
  omega

/-- What deleting a pawn does. -/
theorem rm_pawn {b : Board} {s : Sq} {c : Color} (hs : b s = some ⟨c, .pawn⟩) (c' : Color) :
    num (setSq b s none) c' .king = num b c' .king ∧
    num (setSq b s none) c' .pawn + (decide (c' = c)).toNat = num b c' .pawn ∧
    excess (setSq b s none) c' ≤ excess b c' ∧
    men (setSq b s none) + 1 = men b := by
  have h1 : ∀ k', num (setSq b s none) c' k' + (b s == some ⟨c', k'⟩).toNat = num b c' k' :=
    fun k' => cntP_setSq (isP c' k') b s none
  have h2 : ∀ dk, bishopsOn (setSq b s none) c' dk ≤ bishopsOn b c' dk := by
    intro dk
    have := cntP_setSq (isB c' dk) b s none
    rw [show isB c' dk s none = false by simp [isB]] at this
    simp only [bishopsOn_eq]
    simp at this
    omega
  have h3 := fun k' => Nat.le.intro (h1 k')
  refine ⟨?_, ?_, excess_mono (h3 _) (h3 _) (h3 _) (h2 _) (h2 _), ?_⟩
  · have := h1 .king
    rw [hs] at this
    simp at this
    exact this
  · have := h1 .pawn
    rw [hs] at this
    have e : (some (⟨c, .pawn⟩ : Piece) == some ⟨c', .pawn⟩) = decide (c' = c) := by
      cases c <;> cases c' <;> rfl
    rwa [e] at this
  · have := cntP_setSq isM b s none
    rw [hs] at this
    simpa [men_eq, isM] using this

end Chess
