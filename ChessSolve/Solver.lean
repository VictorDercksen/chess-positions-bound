import ChessSolve.FastPos

/-! # A checker that runs on any position

`accept` takes any position and any strategy tree and says whether the tree proves a forced win. It is meant to be
compiled. `accept_sound` holds for every position and every tree, so nothing about the program that found the tree has
to be trusted. -/

namespace Chess

/-- A strategy tree that lists moves only. -/
inductive Tree
  | mate
  | move (m : Move) (t : Tree)
  | reply (l : List (Move × Tree))
  deriving Inhabited

mutual
/-- `accept c t p`: the tree `t` proves that `c` wins from `p`. -/
def accept (c : Color) : Tree → FPos → Bool
  | .mate, p => p.turn == c.opp && !kingSafeV p.arr p.turn && allV p fun _ => false
  | .move m t, p => p.turn == c && legalV p m && accept c t (applyV p m)
  | .reply l, p => p.turn == c.opp && !l.isEmpty && acceptAll c l p &&
      allV p fun m => l.any fun x => x.1 == m
/-- Every listed move is legal and answered. -/
def acceptAll (c : Color) : List (Move × Tree) → FPos → Bool
  | [], _ => true
  | (m, t) :: l, p => legalV p m && accept c t (applyV p m) && acceptAll c l p
end

mutual
/-- **A tree that is accepted proves a forced win, for every position.** -/
theorem accept_sound (c : Color) : ∀ (t : Tree) (p : FPos), accept c t p = true → Wins c p.pos
  | .mate, p, h => by
    simp only [accept, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, kingSafeV_eq] at h
    refine .mate h.1.1 ⟨fun m => ?_, h.1.2⟩
    cases hl : legal p.pos m with
    | false => rfl
    | true => have := allV_spec h.2 m hl; cases this
  | .move m t, p, h => by
    simp only [accept, Bool.and_eq_true, beq_iff_eq, legalV_eq] at h
    exact .move h.1.1 h.1.2 (applyV_eq p m ▸ accept_sound c t _ h.2)
  | .reply l, p, h => by
    simp only [accept, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    have hs := acceptAll_sound c l p h.1.2
    refine .reply h.1.1.1 ?_ fun m hl => ?_
    · cases l with
      | nil => simp at h
      | cons x l => exact ⟨x.1, (hs x (by simp)).1⟩
    · obtain ⟨x, hx, e⟩ := List.any_eq_true.1 (allV_spec h.2 m hl)
      have e : x.1 = m := by simpa using e
      rw [← e]; exact (hs x hx).2
theorem acceptAll_sound (c : Color) : ∀ (l : List (Move × Tree)) (p : FPos),
    acceptAll c l p = true → ∀ x ∈ l, legal p.pos x.1 = true ∧ Wins c (apply p.pos x.1)
  | [], _, _ => by simp
  | (m, t) :: l, p, h => by
    simp only [acceptAll, Bool.and_eq_true, legalV_eq] at h
    intro x hx
    cases List.mem_cons.1 hx with
    | inl e => rw [e]; exact ⟨h.1.1, applyV_eq p m ▸ accept_sound c t _ h.1.2⟩
    | inr e => exact acceptAll_sound c l p h.2 x e
end

/-- The winner named by a tree, if the tree is accepted. -/
def solve (t : Tree) (p : Position) : Option Color :=
  let q := FPos.of p
  if accept .white t q then some .white else if accept .black t q then some .black else none

theorem solve_sound {t p c} (h : solve t p = some c) : Wins c p ∧ ¬ Wins c.opp p := by
  have hw : Wins c p := by
    simp only [solve] at h
    split at h
    · cases h; exact FPos.pos_of p ▸ accept_sound _ t _ (by assumption)
    · split at h
      · cases h; exact FPos.pos_of p ▸ accept_sound _ t _ (by assumption)
      · cases h
  exact ⟨hw, not_both c hw⟩

end Chess
