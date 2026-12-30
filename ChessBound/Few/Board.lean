import ChessBound.Few.Distance
import ChessBound.Few.Seed

namespace Chess.Few

/-- The first square belongs to the side about to move. -/
def bare (c : Color) (x y : Sq) : Position :=
  ⟨fun s => if s = x then some ⟨c, .king⟩ else
      if s = y then some ⟨c.opp, .king⟩ else none, c, Low.noC, none⟩

variable {x y z : Sq} {c : Color}

/-- Separated squares are distinct. -/
theorem apart (h : far x y = true) : x ≠ y := by
  rintro rfl
  simp [far] at h
  omega

/-- The arithmetic test agrees with the king directions in the rules. -/
theorem step_iff (s t : Sq) :
    step s t = true ↔ (kingDirs.any fun d => shift s d == some t) = true := by
  have eq : s = t ↔ file s = file t ∧ rank s = rank t :=
    ⟨by rintro rfl; simp, fun h => sq_ext h.1 h.2⟩
  simp [step, far, kingDirs, rookDirs, bishopDirs, shift_eq, eq]
  omega

/-- On a bare board, only kings can occupy squares. -/
theorem onlyKings {s : Sq} {a : Color} {k : Kind}
    (h : (bare c x y).board s = some ⟨a, k⟩) : k = .king := by
  simp only [bare] at h
  split at h
  · cases h; rfl
  split at h <;> cases h
  rfl

/-- Locate the king of the side to play. -/
theorem current (s : Sq) : (bare c x y).board s = some ⟨c, .king⟩ ↔ s = x := by
  simp [bare, opp_ne]

/-- Locate the king of the side that just moved. -/
theorem previous (h : x ≠ y) (s : Sq) :
    (bare c x y).board s = some ⟨c.opp, .king⟩ ↔ s = y := by
  by_cases e : s = x
  · simp [bare, e, h, (opp_ne c).symm]
  simp [bare, e]

/-- The last mover is attacked exactly when the kings are neighbours. -/
theorem attack : attacked (bare c x y).board c y = true ↔ step y x = true := by
  have slider : ∀ (l : List Sq) (k : Kind),
      firstMan (bare c x y).board l = some ⟨c, k⟩ → k = .king := by
    intro l k e
    obtain ⟨_, _, _, _, h, _⟩ := List.findSome?_eq_some_iff.mp e
    exact onlyKings h
  rw [step_iff]
  simp only [attacked, Bool.or_eq_true, List.any_eq_true, Option.any_eq_true, beq_iff_eq]
  constructor
  · rintro ((((⟨d, _, _, _, h⟩ | ⟨d, hd, s, hs, h⟩) | ⟨d, _, _, _, h⟩) |
        ⟨d, _, h⟩) | ⟨d, _, h⟩)
    · cases onlyKings h
    · exact ⟨d, hd, (current s).mp h ▸ hs⟩
    · cases onlyKings h
    all_goals rcases h with h | h <;> cases slider _ _ h
  · rintro ⟨d, hd, hs⟩
    exact .inl (.inl (.inl (.inr ⟨d, hd, x, hs, (current x).mpr rfl⟩)))

/-- Separated kings leave the last mover safe. -/
theorem safe (h : far x y = true) : kingSafe (bare c x y).board c.opp = true := by
  apply Low.kingSafe_of _ _ y (fun s hs => (previous (apart h) s).mp hs)
  rw [opp_opp, Bool.eq_false_iff]
  intro ha
  have hs := attack.mp ha
  simp [step, far] at h hs
  omega

end Chess.Few
