import ChessBound.HomePawns.Turn

namespace Chess.HomePawns.Bits

@[simp] theorem x0 (z) : loc (coords z) 0 = (squares z.w).1 := square_cell _ (pair_spec _).1
@[simp] theorem x1 (z) : loc (coords z) 1 = (squares z.w).2 := square_cell _ (pair_spec _).2.1
@[simp] theorem x2 (z) : loc (coords z) 2 = (squares z.b).1 := square_cell _ (pair_spec _).1
@[simp] theorem x3 (z) : loc (coords z) 3 = (squares z.b).2 := square_cell _ (pair_spec _).2.1

theorem coords_ord (z) : has ordered (coords z) = true := by
  simp [ordered_bit,(pair_spec _).2.2]

theorem key_inj {z y : Key} (r : z.r = y.r) (h : coords z = coords y) : z = y := by
  have w : z.w = y.w := squares_inj (Prod.ext
    (by rw [← x0 z,← x0 y,h]) (by rw [← x1 z,← x1 y,h]))
  have b : z.b = y.b := squares_inj (Prod.ext
    (by rw [← x2 z,← x2 y,h]) (by rw [← x3 z,← x3 y,h]))
  cases z; cases y; congr

theorem coords_board (z) : board z.r (coords z) = z.board := by
  funext s
  simp [board,Key.board,base,covers]; simp only [@eq_comm Sq]

theorem coords_pos (z) : pos z.r (coords z) (moving z.r (coords z)) = decode z := by
  simp [pos,moving,coords_board,decode]

theorem empty_iff (r t a) :
    base r (loc t a) = none ↔ ∀ i, loc t a ≠ place r i := by
  have f : wall (loc t a) = none := free _
  have test : ∀ r i, wing (place r i) = i := by decide +kernel
  simp [base,f]
  exact ⟨fun h i e => h (by rw [e,test]),fun h => h _⟩

theorem coords_fits (z) : Fits z.r (coords z) ↔ Clear z := by
  have w (s) : covers z.w s = true ↔ loc (coords z) 0 = s ∨ loc (coords z) 1 = s := by
    simp [covers]; simp only [@eq_comm Sq]
  have b (s) : covers z.b s = true ↔ loc (coords z) 2 = s ∨ loc (coords z) 3 = s := by
    simp [covers]; simp only [@eq_comm Sq]
  constructor
  · intro h
    constructor
    · intro s hw hb
      rcases (w s).mp hw with e|e <;> rcases (b s).mp hb with f|f <;>
        have := h.inj (e.trans f.symm) <;> contradiction
    · intro i; rw [Bool.eq_false_iff, ne_eq,w]; exact not_or_intro
        ((empty_iff _ _ _).mp (h.clear _) i) ((empty_iff _ _ _).mp (h.clear _) i)
    · intro i; rw [Bool.eq_false_iff, ne_eq,b]; exact not_or_intro
        ((empty_iff _ _ _).mp (h.clear _) i) ((empty_iff _ _ _).mp (h.clear _) i)
  · intro h
    have sep (i j : Axis) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
        loc (coords z) i ≠ loc (coords z) j := by
      intro e
      refine h.apart (loc (coords z) j) ((w _).mpr ?_) ((b _).mpr ?_)
      · rcases hi with rfl|rfl <;> exact (by first | exact Or.inl e | exact Or.inr e)
      · rcases hj with rfl|rfl <;> simp
    have xy : loc (coords z) 0 ≠ loc (coords z) 1 :=
      Fin.ne_of_lt ((ordered_bit _).mp (coords_ord z)).1
    have uv : loc (coords z) 2 ≠ loc (coords z) 3 :=
      Fin.ne_of_lt ((ordered_bit _).mp (coords_ord z)).2
    constructor
    · intro i j e
      rcases axes i with rfl|rfl|rfl|rfl <;> rcases axes j with rfl|rfl|rfl|rfl <;>
        first | rfl | contradiction | exact False.elim (xy e.symm) | exact False.elim (uv e.symm) |
          exact False.elim (sep _ _ (by decide) (by decide) e) |
          exact False.elim (sep _ _ (by decide) (by decide) e.symm)
    · intro a
      rw [empty_iff]
      intro i e
      have hw := mt (w _).mpr (Bool.eq_false_iff.mp (h.white i))
      have hb := mt (b _).mpr (Bool.eq_false_iff.mp (h.black i))
      rcases axes a with rfl|rfl|rfl|rfl
      · exact hw (.inl e)
      · exact hw (.inr e)
      · exact hb (.inl e)
      · exact hb (.inr e)

theorem holes_bit (z) : has (holes z.r) (coords z) = true ↔ index z ∈ blocked := by
  have fold (x) : Nat.testBit x (num (coords z)) = has x (coords z) := rfl
  rw [has,holes,join_bit]
  constructor
  · rintro ⟨i, hi, e⟩
    split at e
    · rename_i r
      simp only [fold,variants,bor,Bool.or_eq_true,bone] at e
      obtain ⟨h,k⟩ := (ordered_bit _).mp (coords_ord z)
      obtain ⟨x,y⟩ := (ordered_bit _).mp (coords_ord (unpack i))
      rcases e with ((e|e)|e)|e
      · rw [key_inj r.symm e,index_unpack]; exact hi
      · rw [e] at h; exact False.elim (Fin.lt_asymm x h)
      · rw [e] at k; exact False.elim (Fin.lt_asymm y k)
      · rw [e] at k; exact False.elim (Fin.lt_asymm y k)
    · simp at e
  · intro h
    exact ⟨index z,h,by simp [unpack_index,fold,variants]⟩

end Chess.HomePawns.Bits
