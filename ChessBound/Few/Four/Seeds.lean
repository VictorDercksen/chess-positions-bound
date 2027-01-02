import ChessBound.Few.Four.Pawns

namespace Chess.Few.Four
open Three

/-- Interpret an encoded game as a singleton of the appropriate colour. -/
theorem seed (l : Pair) (w b : Sq) (t : Bool) {n : Nat} (hr : Reachable (Low.dec n))
    (ok : far w b && l.p != l.q && w != l.p && b != l.p && w != l.q && b != l.q &&
      Low.same (Low.dec n) (pos l w b t) = true) : Side l t (2 ^ ix w b) := by
  intro x y he
  obtain ⟨rfl,rfl⟩ := single.mp he
  simp only [Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨a,d⟩,e⟩,f⟩,g⟩,h⟩,k⟩ := ok
  exact ⟨⟨a,d,e,f,g,h⟩, Low.eq_of_same k ▸ hr⟩

theorem empty (l : Pair) (t : Bool) : Side l t 0 := by
  intro w b h
  simp [Has] at h

theorem join {l : Pair} {t : Bool} {x y : Nat} (a : Side l t x) (b : Side l t y) :
    Side l t (x ||| y) := fun w s h => (hit_or.mp h).elim (a w s) (b w s)

end Chess.Few.Four
