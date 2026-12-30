import ChessBound.HomePawns.Transfer

namespace Chess.HomePawns.Bits

def replace (t : Tuple) (i : Axis) (x : Cell) : Tuple := fun j => if j = i then x else t j

theorem replace_num (t i x) :
    num (replace t i x) + (t i).val * stride i = num t + x.val * stride i := by
  rcases axes i with rfl|rfl|rfl|rfl <;>
    simp [num,replace,stride,show (3 : Axis).val = 3 by rfl] <;> omega

def Jump (i : Axis) (t u : Tuple) : Prop :=
  (∀ j, j ≠ i → loc t j = loc u j) ∧ loc t i ≠ loc u i ∧
    travel .knight (loc t i) (loc u i) = true

theorem shift_sound (i up d x u) (e : has (shiftSet i up d x) u) :
    ∃ t, has x t ∧ Jump i t u := by
  simp only [shiftSet,band,line_bit,allowed,Bool.and_eq_true] at e
  obtain ⟨shifted,dir,jump⟩ := e
  let a := origin up d (u i)
  refine ⟨replace u i a,?_,?_,?_,?_⟩
  · have eq := replace_num u i a
    unfold has at shifted
    unfold has
    cases up with
    | true =>
      have p : (u i).val = a.val+d := beq_iff_eq.mp dir
      rw [p,Nat.add_mul] at eq
      simp only [ite_true,Nat.testBit_shiftLeft,Bool.and_eq_true] at shifted
      rw [show num (replace u i a) = num u - d*stride i by omega]
      exact shifted.2
    | false =>
      have p : a.val = (u i).val+d := beq_iff_eq.mp dir
      rw [p,Nat.add_mul] at eq
      rw [show num (replace u i a) = d*stride i + num u by omega]
      simpa [Nat.testBit_shiftRight] using shifted
  · intro j ne; simp [loc,replace,ne]
  · have ne : ∀ s, travel .knight s s = false := by decide +kernel
    simp only [loc,replace,ite_true,a]
    intro e
    rw [e,ne] at jump
    contradiction
  · simpa [loc,replace,a] using jump

theorem jumps_sound {i x u} (e : has (jumps i x) u) :
    ∃ t, has x t ∧ Jump i t u := by
  obtain ⟨d,_,h⟩ := (join_bit _ _ _).mp e
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with f|f
  · exact shift_sound i true d x u f
  · exact shift_sound i false d x u f

end Chess.HomePawns.Bits
