import ChessBound.Few.Masks

namespace Chess.Few.Three

/-- Split a bit string into equal halves, reducing each to a numeral before recursing. -/
noncomputable def pop : Nat → Nat → Nat
  | 0, x => (x.testBit 0).toNat
  | n+1, x => Low.force (2^n) fun m =>
      (Low.force (x % 2^m) fun a => pop n a) + (Low.force (x >>> m) fun b => pop n b)

theorem pop_eq (n x : Nat) :
    pop n x = (List.range (2^n)).countP x.testBit := by
  induction n generalizing x with
  | zero => simp [pop,List.range_one,List.countP_cons,Bool.toNat]
  | succ n ih =>
    rw [pop, Low.force_eq, Low.force_eq, Low.force_eq, ih, ih, Nat.pow_succ, Nat.mul_two,
        List.range_add,List.countP_append,List.countP_map]
    congr 1
    · apply List.countP_congr
      intro i hi
      simp [Nat.testBit_mod_two_pow, List.mem_range.mp hi]
    · apply List.countP_congr
      intro i _
      simp [Nat.testBit_shiftRight]

/-- A bitmap of all possibilities before analysing the last move. -/
def staticOK (l : Layer) (u v : Nat) : Bool :=
  ok l && onMove l == u && allowed l == v

structure Static (l : Layer) (u v : Nat) : Prop where
  good : ok l = true
  up : onMove l = u
  down : allowed l = v

theorem static_of {l : Layer} {u v : Nat} (h : staticOK l u v = true) : Static l u v := by
  simp [staticOK] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

end Chess.Few.Three
