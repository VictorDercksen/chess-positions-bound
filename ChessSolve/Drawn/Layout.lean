import ChessSolve.Drawn.Count
import ChessSolve.Drawn.Stalemate
import ChessSolve.Drawn.Opening

namespace Chess.Drawn
open Chess.Reg

def darkCells := top.filter dk
def lightCells := top.filter fun s => !dk s
def number (i : Key) := ways i 20 20
def value := (families.map number).sum

/-- Read the b2 guard and the mobile material directly from a board. -/
def identify (b : Board) : Key :=
  let v := inventory b top
  ⟨b 9 == some ⟨.white,.knight⟩, v.count 5, v.count 2, v.count 4⟩

/-- Each listed material choice has thirteen pieces and satisfies the window limits. -/
theorem sizes : ∀ i ∈ families, Fits i ∧ 38 - i.q - i.n - i.r = 27 := by decide +kernel

/-- Counts distinguish every family, even when the two guards share an inventory. -/
theorem identify_eq {b i} (hi : i ∈ families) (t : Target i b) : identify b = i := by
  have a : ∀ j ∈ families,
      let v := material j 27
      Key.mk (floorBoard j.knight 9 == some ⟨.white,.knight⟩) (v.count 5) (v.count 2) (v.count 4) = j :=
    by decide +kernel
  simp only [identify]
  rw [t.off 9 (by decide +kernel), t.perm.count_eq 5, t.perm.count_eq 2, t.perm.count_eq 4]
  exact a i hi

/-- Choose both bishops and then all the other men on the forty squares. -/
theorem counted (i : Key) (hi : i ∈ families) : Mny (Target i) (number i) := by
  have h := arrange i darkCells lightCells (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (floorBoard i.knight)
  rw [show darkCells.length = 20 by decide +kernel, show lightCells.length = 20 by decide +kernel,
    show 20 + 20 - 2 = 38 by decide, (sizes i hi).2] at h
  have p : (darkCells ++ lightCells).Perm top := by decide +kernel
  exact (reorder p h).mono (Nat.le_refl _) fun _ t => ⟨t.off,t.perm⟩

/-- The last capture changes only c3, which was empty on both stripped boards. -/
theorem recover {i j a b} (ha : Target i a) (hb : Target j b)
    (e : finish a = finish b) : a = b := by
  funext s
  by_cases hs : s = 18
  · subst s
    rw [ha.off 18 (by decide +kernel), hb.off 18 (by decide +kernel)]
    cases i.knight <;> cases j.knight <;> rfl
  · have h := congrArg (fun p : Position => p.board s) e
    simpa [finish,setSq,hs] using h

/-- Distinct rearrangements yield distinct reachable stalemates. -/
theorem positions : Low.Many value (fun p =>
    Reachable p ∧ ¬ Wins .white p ∧ ¬ Wins .black p ∧ p.board 8 = some ⟨.black,.pawn⟩) := by
  obtain ⟨f,inj,h⟩ := Mny.sum identify number Target families (by decide +kernel)
    counted (fun _ hi _ t => identify_eq hi t)
  refine ⟨fun i => finish (f i), ?_, ?_⟩
  · intro i j e
    obtain ⟨_,_,a⟩ := h i
    obtain ⟨_,_,b⟩ := h j
    exact inj i j (recover a b e)
  · intro i
    obtain ⟨j,hj,t⟩ := h i
    have safe := drawn t.off (fun _ => t.upper)
    refine ⟨t.capture (seeded j hj) (sizes j hj).1,safe .white,safe .black, ?_⟩
    have a : f i 8 = some ⟨.black,.pawn⟩ := by
      rw [t.off 8 (by decide +kernel)]
      cases j.knight <;> rfl
    simp [finish,setSq,a]

end Chess.Drawn
