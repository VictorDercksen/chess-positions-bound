import ChessBound.SplitCount.Basic

/-! Split all reachable positions first by C9, then by C10 within the complement. -/
namespace Chess.SplitCount

def Sparse (p : Position) : Prop :=
  allSq.countP (fun s => (p.board s).isSome) ≤ 3

def Dense (p : Position) : Prop :=
  allSq.countP (fun s => (p.board s).isSome) = 32 ∧
  (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
  (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩)

def Residual (p : Position) : Prop := ¬ Sparse p ∧ ¬ Dense p

/-- The C10 material count alone excludes the C9 class. -/
theorem dense_not_sparse {p : Position} (h : Dense p) : ¬ Sparse p := by
  unfold Sparse
  rw [h.1]
  decide

/-- Restricting C10 to the complement of C9 drops no positions. -/
theorem dense_inside (p : Position) : (¬ Sparse p ∧ Dense p) ↔ Dense p :=
  ⟨And.right, fun h => ⟨dense_not_sparse h, h⟩⟩

abbrev Lower (P : Position → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → {p // P p}, Function.Injective f

abbrev Upper (P : Position → Prop) (n : Nat) : Prop :=
  ∃ f : {p // P p} → Fin n, Function.Injective f

abbrev Exact (P : Position → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → {p // P p}, Function.Injective f ∧ Function.Surjective f

variable {s d r : Nat}

/-- Apply any of the three split rules twice, with True at the root. -/
private theorem three_way (C : (Position → Prop) → Nat → Prop)
    (split : ∀ (A B : Position → Prop) (m n : Nat),
      C (fun p => Reachable p ∧ A p ∧ B p) m →
      C (fun p => Reachable p ∧ A p ∧ ¬ B p) n →
      C (fun p => Reachable p ∧ A p) (m + n))
    (hs : C (fun p => Reachable p ∧ Sparse p) s)
    (hd : C (fun p => Reachable p ∧ Dense p) d)
    (hr : C (fun p => Reachable p ∧ Residual p) r) :
    C Reachable (s + (d + r)) := by
  have inner := split (fun p => ¬ Sparse p) Dense d r
  have outer := split (fun _ => True) Sparse s (d + r)
  simp only [dense_inside] at inner
  simp only [true_and, and_true] at outer
  exact outer hs (inner hd hr)

/-- Combine lower bounds for C9, C10 and all remaining reachable positions. -/
theorem three_way_lower
    (hs : Lower (fun p => Reachable p ∧ Sparse p) s)
    (hd : Lower (fun p => Reachable p ∧ Dense p) d)
    (hr : Lower (fun p => Reachable p ∧ Residual p) r) :
    Lower Reachable (s + (d + r)) :=
  three_way Lower reachable_split_lower hs hd hr

/-- Combine upper bounds for C9, C10 and all remaining reachable positions. -/
theorem three_way_upper
    (hs : Upper (fun p => Reachable p ∧ Sparse p) s)
    (hd : Upper (fun p => Reachable p ∧ Dense p) d)
    (hr : Upper (fun p => Reachable p ∧ Residual p) r) :
    Upper Reachable (s + (d + r)) :=
  three_way Upper reachable_split_upper hs hd hr

/-- Combine exact counts for C9, C10 and all remaining reachable positions. -/
theorem three_way_exact
    (hs : Exact (fun p => Reachable p ∧ Sparse p) s)
    (hd : Exact (fun p => Reachable p ∧ Dense p) d)
    (hr : Exact (fun p => Reachable p ∧ Residual p) r) :
    Exact Reachable (s + (d + r)) :=
  three_way Exact reachable_split_exact hs hd hr

end Chess.SplitCount
