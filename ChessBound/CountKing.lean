import ChessBound.CountPos
/-!
# What king safety says about the squares seen from the king
-/

namespace Chess.Count

theorem shift_sq (f r g y : Fin 8) (d : Int × Int) (h1 : (f.val : Int) + d.1 = g.val)
    (h2 : (r.val : Int) + d.2 = y.val) : shift (sq f r) d = some (sq g y) := by
  have hf : file (sq f r) = f.val := by simp only [file, sq]; omega
  have hr : rank (sq f r) = r.val := by simp only [rank, sq]; omega
  unfold shift mkSq
  rw [hf, hr, h1, h2]
  have : (0 : Int) ≤ g.val ∧ (g.val : Int) < 8 ∧ (0 : Int) ≤ y.val ∧ (y.val : Int) < 8 := by omega
  rw [dite_eq_left this]
  congr 1

theorem findSome_skip {α β : Type} (f : α → Option β) (l₁ l₂ : List α) (a : α) (v : β)
    (h1 : ∀ x ∈ l₁, f x = none) (h2 : f a = some v) :
    (l₁ ++ a :: l₂).findSome? f = some v := by
  induction l₁ with
  | nil => simp [h2]
  | cons x l ih =>
    rw [List.cons_append, List.findSome?_cons, h1 x (by simp)]
    exact ih fun y hy => h1 y (by simp [hy])

theorem findSome_filterMap {α β γ : Type} (g : α → Option β) (b : β → Option γ) (l : List α) :
    (l.filterMap g).findSome? b = l.findSome? fun k => (g k).bind b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : g a with
    | none => rw [List.filterMap_cons, h, List.findSome?_cons, h]; exact ih
    | some v =>
      rw [List.filterMap_cons, h, List.findSome?_cons, List.findSome?_cons, h, ih]; rfl

/-- The first man on a ray is the one behind a run of empty squares. -/
theorem firstMan_ray (b : Board) (s t : Sq) (d : Int × Int) (i : Nat) (h1 : 1 ≤ i) (h7 : i ≤ 7)
    (he : ∀ j : Nat, 1 ≤ j → j < i → ∀ u, shift s ((j : Int) * d.1, (j : Int) * d.2) = some u →
      b u = none)
    (ht : shift s ((i : Int) * d.1, (i : Int) * d.2) = some t) (p : Piece) (hp : b t = some p) :
    firstMan b (ray s d) = some p := by
  unfold firstMan ray
  rw [findSome_filterMap]
  have hlist : ∃ l₂ : List Int, [1, 2, 3, 4, 5, 6, 7] =
      ((List.range (i - 1)).map fun j => ((j + 1 : Nat) : Int)) ++ (i : Int) :: l₂ := by
    have : ∀ i : Nat, 1 ≤ i → i ≤ 7 → ∃ l₂ : List Int, [1, 2, 3, 4, 5, 6, 7] =
      ((List.range (i - 1)).map fun j => ((j + 1 : Nat) : Int)) ++ (i : Int) :: l₂ := by
      intro i h1 h7
      match i, h1, h7 with
      | 1, _, _ => exact ⟨[2, 3, 4, 5, 6, 7], by decide⟩
      | 2, _, _ => exact ⟨[3, 4, 5, 6, 7], by decide⟩
      | 3, _, _ => exact ⟨[4, 5, 6, 7], by decide⟩
      | 4, _, _ => exact ⟨[5, 6, 7], by decide⟩
      | 5, _, _ => exact ⟨[6, 7], by decide⟩
      | 6, _, _ => exact ⟨[7], by decide⟩
      | 7, _, _ => exact ⟨[], by decide⟩
    exact this i h1 h7
  obtain ⟨l₂, hl⟩ := hlist
  rw [hl]
  apply findSome_skip
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hj
    cases hs : shift s (((j + 1 : Nat) : Int) * d.1, ((j + 1 : Nat) : Int) * d.2) with
    | none => rfl
    | some u => simpa using he (j + 1) (by omega) (by omega) u hs
  · rw [ht]; simpa using hp

/-- Consequences of the king on `s` not being attacked by the other side. -/
structure Unatt (b : Board) (c : Color) (s : Sq) : Prop where
  knight : ∀ d ∈ knightDirs, ∀ t, shift s d = some t → b t ≠ some ⟨c.opp, .knight⟩
  king : ∀ d ∈ kingDirs, ∀ t, shift s d = some t → b t ≠ some ⟨c.opp, .king⟩
  pawn : ∀ d : Int, d = 1 ∨ d = -1 → ∀ t, shift s (d, -fwd c.opp) = some t →
    b t ≠ some ⟨c.opp, .pawn⟩
  rook : ∀ d ∈ rookDirs, firstMan b (ray s d) ≠ some ⟨c.opp, .rook⟩ ∧
    firstMan b (ray s d) ≠ some ⟨c.opp, .queen⟩
  bishop : ∀ d ∈ bishopDirs, firstMan b (ray s d) ≠ some ⟨c.opp, .bishop⟩ ∧
    firstMan b (ray s d) ≠ some ⟨c.opp, .queen⟩

theorem unatt_of_safe {b : Board} {c : Color} {s : Sq} (h : kingSafe b c = true)
    (hs : b s = some ⟨c, .king⟩) : Unatt b c s := by
  unfold kingSafe at h
  have h1 := List.all_eq_true.1 h s (by simp [allSq])
  have h2 : attacked b c.opp s = false := by
    simpa [hs] using h1
  unfold attacked at h2
  simp only [Bool.or_eq_false_iff] at h2
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd t ht hb
    have := List.any_eq_false.1 a1 d hd
    simp [ht, hb] at this
  · intro d hd t ht hb
    have := List.any_eq_false.1 a2 d hd
    simp [ht, hb] at this
  · intro d hd t ht hb
    have hd : (d, -fwd c.opp) ∈ [((1 : Int), -fwd c.opp), (-1, -fwd c.opp)] := by
      rcases hd with rfl | rfl <;> simp
    have := List.any_eq_false.1 a3 _ hd
    simp [ht, hb] at this
  · intro d hd
    have := List.any_eq_false.1 a4 d hd
    simpa using this
  · intro d hd
    have := List.any_eq_false.1 a5 d hd
    simpa using this

end Chess.Count
