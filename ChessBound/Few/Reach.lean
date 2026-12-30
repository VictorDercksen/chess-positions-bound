import ChessBound.Few.Board

namespace Chess.Few

/-- A non-touching king step is a legal move and exchanges the two roles. -/
theorem advance {x y z : Sq} {c : Color} (hx : far z x = true) (hy : far x y = true)
    (hs : step z y = true) (hr : Reachable (bare c.opp z x)) : Reachable (bare c x y) := by
  let m : Move := ⟨z, y, none⟩
  have zx := apart hx
  have xy := apart hy
  have zy : z ≠ y := by simp [step] at hs; exact hs.1
  have hc : file z = 4 → file y ≠ 6 ∧ file y ≠ 2 := by
    simp [step, far] at hs
    omega
  have src : (bare c.opp z x).board z = some ⟨c.opp, .king⟩ := (current z).mpr rfl
  have dst : (bare c.opp z x).board y = none := by simp [bare, zy.symm, xy.symm]
  have hp : pseudoLegal (bare c.opp z x) m = true := by
    unfold pseudoLegal
    simp only [m, src, dst]
    simp [(step_iff z y).mp hs, bare]
  have hb : moveBoard (bare c.opp z x) m = (bare c x y).board := by
    have h6 : (file z == 4 && file y == 6) = false := by simp; exact fun h => (hc h).1
    have h2 : (file z == 4 && file y == 2) = false := by simp; exact fun h => (hc h).2
    simp [moveBoard, m, src, h6, h2]
    funext s
    by_cases a : s = y
    · simp [bare, setSq, a, xy.symm]
    by_cases b : s = z
    · simp [bare, setSq, b, zx, zy]
    simp [bare, setSq, a, b, opp_opp]
  have hl : legal (bare c.opp z x) m = true := by
    rw [legal, hp, hb]
    exact safe hy
  have he : apply (bare c.opp z x) m = bare c x y := by
    have ep : newEp (bare c.opp z x) m = none := by simp [newEp, m, src]
    rw [apply, hb, ep]
    simp [bare, opp_opp, newCastling, Low.noC]
  rw [← he]
  exact .step hr hl

/-- Seven more plies exchange the king colours and put Black on move. -/
theorem seed (c : Color) : Reachable (bare c 4 29) := by
  cases c with
  | white =>
    rw [show bare .white 4 29 = Low.dec kingsPos from Low.eq_of_same (by decide +kernel)]
    exact kings_reachable
  | black =>
    let n := 115792089237316195423570985008687907853270483126138983382909922935560735555584
    have h : Reachable (Low.dec n) := Low.play_next kings_reachable
      (l := [⟨4,12,none⟩, ⟨29,22,none⟩, ⟨12,19,none⟩, ⟨22,13,none⟩,
             ⟨19,28,none⟩, ⟨13,4,none⟩, ⟨28,29,none⟩]) (by decide +kernel)
    rwa [show bare .black 4 29 = Low.dec n from Low.eq_of_same (by decide +kernel)]

/-- All separated ordered pairs are reachable with either side on move. -/
theorem reach (c : Color) (x y : Sq) (h : far x y = true) : Reachable (bare c x y) := by
  generalize he : depth x y = n
  induction n using Nat.strongRecOn generalizing c x y with
  | ind n ih =>
    rcases parent h with ⟨rfl, rfl⟩ | ⟨z, hz, hs, lt⟩
    · exact seed c
    · exact advance hz h hs (ih _ (he ▸ lt) c.opp z x hz rfl)

end Chess.Few
