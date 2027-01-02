import ChessBound.Few.Four.Partition
import ChessBound.Few.Four.TwoRights

namespace Chess.Few.Four
open SplitCount

/-- The two-right enumeration belongs wholly to the no-target remainder. -/
theorem bothRemaining :
    Exact (fun p => Reachable p ∧ Remaining p ∧ 2 ≤ rightsCount p.castling) 78 := by
  have e : (fun p => Reachable p ∧ Remaining p ∧ 2 ≤ rightsCount p.castling) =
      (fun p => Reachable p ∧ men p.board ≤ 4 ∧ 2 ≤ rightsCount p.castling) := by
    funext p
    apply propext
    constructor
    · exact fun h => ⟨h.1,Nat.le_of_eq h.2.1.1,h.2.2⟩
    rintro ⟨hr,n,r⟩
    obtain ⟨c,e⟩ := Wings.owner hr n r
    obtain ⟨s,free,rfl⟩ := Wings.shape hr n e
    have hk := Wings.complete c s free (reachable_inv hr).safe
    have h := List.all_eq_true.mp Wings.fields _ hk
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨hr,⟨h.1,rfl⟩,r⟩
  rw [e]
  exact Wings.card

/-- Two disjoint material counts suffice after removing the two-right games. -/
theorem byRights {n m : Nat}
    (one : Exact (fun p => Reachable p ∧ Remaining p ∧ rightsCount p.castling = 1) n)
    (zero : Exact (fun p => Reachable p ∧ Remaining p ∧ rightsCount p.castling = 0) m) :
    Exact (fun p => Reachable p ∧ Remaining p) (78 + (n + m)) := by
  apply reachable_split_exact Remaining (fun p => 2 ≤ rightsCount p.castling) 78 (n+m)
    bothRemaining
  apply reachable_split_exact _ (fun p => rightsCount p.castling = 1) n m
  · have e (p : Position) :
        ((Remaining p ∧ ¬ 2 ≤ rightsCount p.castling) ∧ rightsCount p.castling = 1) ↔
          (Remaining p ∧ rightsCount p.castling = 1) := by
      simp only [and_assoc]; exact and_congr_right fun _ => by omega
    change Exact _ _
    simp only [e]
    exact one
  · have e (p : Position) :
        ((Remaining p ∧ ¬ 2 ≤ rightsCount p.castling) ∧ ¬ rightsCount p.castling = 1) ↔
          (Remaining p ∧ rightsCount p.castling = 0) := by
      simp only [and_assoc]; exact and_congr_right fun _ => by omega
    change Exact _ _
    simp only [e]
    exact zero

end Chess.Few.Four
