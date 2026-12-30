import ChessBound.HomePawns.Placement

namespace Chess.HomePawns.Bits

def man (a : Axis) : Piece := ⟨owner a,.knight⟩
def put (t : Tuple) (a : Axis) (b : Board) := setSq b (loc t a) (some (man a))

theorem painted (r t) :
    board r t = put t 0 (put t 1 (put t 2 (put t 3 (base r)))) := by
  funext s
  simp only [board,put,setSq]
  by_cases x : loc t 0 = s
  · rw [ite_eq_left (Or.inl x),ite_eq_left x.symm]; rfl
  rw [ite_eq_right (Ne.symm x)]
  by_cases y : loc t 1 = s
  · rw [ite_eq_left (Or.inr y),ite_eq_left y.symm]; rfl
  rw [ite_eq_right (not_or_intro x y),ite_eq_right (Ne.symm y)]
  by_cases z : loc t 2 = s
  · rw [ite_eq_left (Or.inl z),ite_eq_left z.symm]; rfl
  rw [ite_eq_right (Ne.symm z)]
  by_cases w : loc t 3 = s
  · rw [ite_eq_left (Or.inr w),ite_eq_left w.symm]; rfl
  rw [ite_eq_right (not_or_intro z w),ite_eq_right (Ne.symm w)]

theorem Fits.sum {r t} (h : Fits r t) :
    darkCount (board r t) = darkCount (base r) +
      (isDark (loc t 3)).toNat + (isDark (loc t 2)).toNat +
      (isDark (loc t 1)).toNat + (isDark (loc t 0)).toNat := by
  have add (a) (b : Board) (e : b (loc t a) = none) :
      darkCount (put t a b) = darkCount b + (isDark (loc t a)).toNat := by
    simpa [darkCount,put,e] using cntP_setSq (fun s v => isDark s && v.isSome)
      b (loc t a) (some (man a))
  rw [painted, add, add, add, add]
  all_goals simp [put,setSq,h.clear,show ∀ i j, loc t i = loc t j ↔ i = j from
    fun _ _ => ⟨@h.inj _ _,congrArg _⟩]

private theorem xor_sum (n : Nat) (a b c d : Bool) :
    ((decide (n % 2 ≠ 0) ^^ a ^^ b ^^ c ^^ d) = true) ↔
    (n+d.toNat+c.toNat+b.toNat+a.toNat)%2 ≠ 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> omega

theorem Fits.black_bit {r t} (h : Fits r t) :
    has (Bits.black r) t = true ↔ darkCount (board r t) % 2 ≠ 0 := by
  have eq : has (if darkCount (base r) % 2 = 0 then 0 else whole) t =
      decide (darkCount (base r) % 2 ≠ 0) := by
    split <;> simp_all [show has 0 t = false by simp [has]]
  rw [h.sum,← xor_sum]
  simp only [Bits.black,dark,bxor,line_bit,eq,loc]

def moving (r : RookId) (t : Tuple) : Color :=
  if darkCount (board r t) % 2 = 0 then .white else .black

theorem Fits.turn {r t} (h : Fits r t) (c) : has (turnSet r c) t = true ↔ moving r t = c := by
  have eq := h.black_bit
  cases c <;> unfold moving <;> split <;> simp_all [turnSet]

end Chess.HomePawns.Bits
