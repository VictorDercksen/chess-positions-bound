import ChessBound.R7Pair
/-!
# Files that are the same for two squares of `D`'s king, from the files written out
-/

namespace Chess.R7
open R5 R6

/-- The last `k` files are the same. -/
def FEq (k : Nat) (fl fl' : Nat → Fr) : Prop := ∀ d < k, fl (7 - d) = fl' (7 - d)
theorem FEq.zero (fl fl' : Nat → Fr) : FEq 0 fl fl' := fun _ h => absurd h (Nat.not_lt_zero _)
theorem FEq.succ {k : Nat} {fl fl' : Nat → Fr} {f : Fr} (h : FEq k fl fl') (h1 : fl (7 - k) = f) (h2 : fl' (7 - k) = f) : FEq (k + 1) fl fl' := fun d hd => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h3 | rfl
  · exact h d h3
  · rw [h1, h2]

theorem VecS.congrF {p m : Nat} {L : List Nat} {V : Nat → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl fl' : Nat → Fr} {k e : Nat}
    (h : VecP p m L V (HC7 B top fl k) e) (hf : FEq k fl fl') : VecP p m L V (HC7 B top fl' k) e := by
  rwa [← HC7_congr B top fl fl' k hf]

end Chess.R7
