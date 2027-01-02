import ChessBound.Few.Four.Counts
import ChessBound.Few.Four.CountWK
import ChessBound.Few.Four.CountWQ
import ChessBound.Few.Four.CountBK
import ChessBound.Few.Four.CountBQ

/-! The two counts without a target that completed K = 4: no right and one right. -/
namespace Chess.Few.Four
open SplitCount Grid

theorem rights_none {r : Castling} : rightsCount r = 0 ↔ r = no := by
  obtain ⟨a,b,c,d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem rights_one {r : Castling} : rightsCount r = 1 ↔
    r = ⟨true,false,false,false⟩ ∨ r = ⟨false,true,false,false⟩ ∨
    r = ⟨false,false,true,false⟩ ∨ r = ⟨false,false,false,true⟩ := by
  obtain ⟨a,b,c,d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Positions with four men, no right and no target. -/
theorem zero_card : Exact (fun p => Reachable p ∧ Remaining p ∧ rightsCount p.castling = 0) 1026864320 := by
  simp only [rights_none]
  exact exact_table (T := table) (by decide +kernel) (by decide +kernel) total

/-- Counts for two different sets of rights add up. -/
theorem add_rights {A B C : Castling → Prop} {m n : Nat}
    (a : Exact (fun p => Reachable p ∧ Remaining p ∧ A p.castling) m)
    (b : Exact (fun p => Reachable p ∧ Remaining p ∧ B p.castling) n)
    (e : ∀ r, C r ↔ A r ∨ B r) (d : ∀ r, A r → ¬ B r) :
    Exact (fun p => Reachable p ∧ Remaining p ∧ C p.castling) (m + n) := by
  refine reachable_split_exact (fun p => Remaining p ∧ C p.castling) (fun p => A p.castling) m n ?_ ?_
  · have h (p : Position) : ((Remaining p ∧ C p.castling) ∧ A p.castling) ↔ (Remaining p ∧ A p.castling) :=
      ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(e _).mpr (.inl h.2)⟩,h.2⟩⟩
    change Exact _ _
    simp only [h]
    exact a
  · have h (p : Position) : ((Remaining p ∧ C p.castling) ∧ ¬ A p.castling) ↔ (Remaining p ∧ B p.castling) :=
      ⟨fun h => ⟨h.1.1,((e _).mp h.1.2).resolve_left h.2⟩,
        fun h => ⟨⟨h.1,(e _).mpr (.inr h.2)⟩,fun q => d _ q h.2⟩⟩
    change Exact _ _
    simp only [h]
    exact b

/-- Positions with four men, exactly one right and no target. -/
theorem one_card : Exact (fun p => Reachable p ∧ Remaining p ∧ rightsCount p.castling = 1) 159716 := by
  have a := exact_table (T := tableWK) (m := 40331) (by decide +kernel) (by decide +kernel) totalWK
  have b := exact_table (T := tableWQ) (m := 39527) (by decide +kernel) (by decide +kernel) totalWQ
  have c := exact_table (T := tableBK) (m := 40331) (by decide +kernel) (by decide +kernel) totalBK
  have d := exact_table (T := tableBQ) (m := 39527) (by decide +kernel) (by decide +kernel) totalBQ
  have cd := add_rights (A := (· = _)) (B := (· = _)) c d (fun _ => Iff.rfl) (by intro r h k; rw [h] at k; cases k)
  have bcd := add_rights (A := (· = _))
    (B := fun r => r = ⟨false,false,true,false⟩ ∨ r = ⟨false,false,false,true⟩) b cd (fun _ => Iff.rfl)
    (by intro r h k; rw [h] at k; rcases k with k|k <;> cases k)
  exact add_rights (A := (· = _)) (B := fun r => r = ⟨false,true,false,false⟩ ∨ r = ⟨false,false,true,false⟩ ∨
    r = ⟨false,false,false,true⟩) a bcd (fun _ => rights_one)
    (by intro r h k; rw [h] at k; rcases k with k|k|k <;> cases k)

end Chess.Few.Four
