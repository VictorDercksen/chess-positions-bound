import ChessBound.HomePawns.Masks

namespace Chess.HomePawns.Bits

structure Fits (r : RookId) (t : Tuple) : Prop where
  inj : Function.Injective (loc t)
  clear : ∀ a, base r (loc t a) = none

@[simp] theorem valid_bit (r t) : has (valid r) t = true ↔ Fits r t := by
  have eq (a b) : has (distinct a b) t = true ↔ loc t a ≠ loc t b := by
    simp [distinct,loc,square_inj]
  have avail (a) : has (available r a) t = true ↔ base r (loc t a) = none := by
    simp [available,line_bit,loc]
  simp only [valid,band,Bool.and_eq_true,eq,avail]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩,a⟩,b⟩,c⟩,d⟩
    constructor
    · intro i j e
      rcases axes i with rfl|rfl|rfl|rfl <;> rcases axes j with rfl|rfl|rfl|rfl <;>
        first | rfl | contradiction | exact False.elim (ab e.symm) |
          exact False.elim (ac e.symm) | exact False.elim (ad e.symm) |
          exact False.elim (bc e.symm) | exact False.elim (bd e.symm) | exact False.elim (cd e.symm)
    · intro i; rcases axes i with rfl|rfl|rfl|rfl <;> assumption
  · intro h
    repeat' first | constructor | exact h.clear _ | exact fun e => absurd (h.inj e) (by decide)

theorem Fits.diff {r t} (h : Fits r t) {i j : Axis} (e : i ≠ j) : loc t i ≠ loc t j :=
  fun f => e (h.inj f)

theorem before_bit (a b t) : has (before a b) t = true ↔ loc t a < loc t b := by
  have limit : size ≤ 40*stride b*2^(if b = 3 then 0 else 16-5*b.val) := by revert b; decide +kernel
  have eq : (t b).val = num t % (40 * stride b) / stride b := by
    rw [Nat.mod_mul_left_div_self]; exact congrArg Fin.val (congrFun (read_num t).symm b)
  have ord : ∀ x y, square x < square y ↔ x.val < y.val := by decide +kernel
  have fold (x) : Nat.testBit x (num t) = has x t := rfl
  rw [before,has,join_bit,loc,loc,ord]
  simp only [fold,band,line_bit,Bool.and_eq_true,beq_iff_eq,List.mem_finRange,true_and,bneg,
    Bool.not_eq_true']
  simp only [exists_eq_left',has,tiles_bit,decide_eq_true (Nat.lt_of_lt_of_le (bound t) limit),
    Bool.true_and,low_bit, decide_eq_false_iff_not, Nat.not_lt]
  rw [eq,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0 < stride b from Nat.pow_pos (by decide))]

@[simp] theorem ordered_bit (t) : has ordered t = true ↔
    loc t 0 < loc t 1 ∧ loc t 2 < loc t 3 := by
  simp only [ordered,band,Bool.and_eq_true,before_bit]

theorem base_no (r s c) : base r s ≠ some ⟨c,.knight⟩ := by
  have h : ∀ u : Sq, ∀ k : Color, wall u ≠ some ⟨k,.knight⟩ := by
    intro u k; cases k <;> revert u <;> decide +kernel
  unfold base
  split
  · simp [rook]
  · exact h _ _

theorem Fits.white {r t} (_ : Fits r t) (s) :
    (board r t s == some ⟨.white,.knight⟩) = has (hit 0 1 s) t := by
  apply Bool.eq_iff_iff.mpr
  by_cases w : loc t 0 = s ∨ loc t 1 = s
  · simp [board, w, hit, ← show ∀ a, loc t a = square (t a) from fun a => rfl]
  · by_cases b : loc t 2 = s ∨ loc t 3 = s <;> simp [board,w,b,hit,base_no, ← show ∀ a, loc t a = square (t a) from fun a => rfl]

theorem Fits.black {r t} (h : Fits r t) (s) :
    (board r t s == some ⟨.black,.knight⟩) = has (hit 2 3 s) t := by
  apply Bool.eq_iff_iff.mpr
  have sep : loc t 2 = s ∨ loc t 3 = s → ¬(loc t 0 = s ∨ loc t 1 = s) := by
    rintro (e|e) (f|f) <;> have := h.inj (e.trans f.symm) <;> contradiction
  by_cases b : loc t 2 = s ∨ loc t 3 = s
  · simp [board,b,sep b,hit, ← show ∀ a, loc t a = square (t a) from fun a => rfl]
  · by_cases w : loc t 0 = s ∨ loc t 1 = s <;> simp [board,w,b,hit,base_no, ← show ∀ a, loc t a = square (t a) from fun a => rfl]

theorem Fits.danger {r t} (h : Fits r t) (c) :
    danger (board r t) c = has (check c) t := by
  cases c <;> simp only [HomePawns.danger,h.white,h.black,check,bor]

theorem Fits.both {r t} (h : Fits r t) (c) :
    both (pos r t c) = has (double c) t := by
  cases c <;> simp only [HomePawns.both,pos,h.white,h.black,double,band]

end Chess.HomePawns.Bits
