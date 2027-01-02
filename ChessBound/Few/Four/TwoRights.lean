import ChessBound.Few.Four.WingShape
import ChessBound.Few.Four.Wings0
import ChessBound.Few.Four.Wings1

namespace Chess.Few.Four

def rightsCount (r : Castling) : Nat := r.wk.toNat + r.wq.toNat + r.bk.toNat + r.bq.toNat

namespace Wings

/-- With two rights the complete mask is determined by their owner. -/
theorem owner {u : Position} (hu : Reachable u) (n : men u.board ≤ 4)
    (h : 2 ≤ rightsCount u.castling) : ∃ c, u.castling = flags c := by
  have disjoint := oneSide hu n
  generalize u.castling = r at h disjoint ⊢
  have masks : ∀ a b d e : Bool, 2 ≤ rightsCount ⟨a,b,d,e⟩ →
      ((a = true ∨ b = true) → (d = true ∨ e = true) → False) →
      (⟨a,b,d,e⟩ : Castling) = flags .white ∨ (⟨a,b,d,e⟩ : Castling) = flags .black :=
    by decide +kernel
  cases r
  rcases masks _ _ _ _ h disjoint with e|e
  · exact ⟨.white,e⟩
  · exact ⟨.black,e⟩

def all := keys0 ++ keys1

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Test the safety of the king that just moved on each possible square. -/
theorem complete (c : Color) : ∀ s : Sq, s ∉ held c →
    kingSafe (pos (c,s)).board c.opp = true → (c,s) ∈ all := by
  cases c <;> decide +kernel

/-- Check the size and number of rights of each replay target. -/
theorem fields : all.all (fun k =>
    men (pos k).board == 4 && 2 ≤ rightsCount (pos k).castling) = true := by decide +kernel

/-- The mask owner and the lone king can both be read back from the position. -/
theorem unique : Function.Injective pos := by
  rintro ⟨c,s⟩ ⟨d,t⟩ h
  have cd : c = d := congrArg Position.turn h
  subst d
  have eq := congrArg (fun u => u.board s) h
  by_cases ne : s = t
  · rw [ne]
  simp [pos,ne] at eq
  split at eq
  · exact (opp_ne c (congrArg Piece.color (Option.some.inj eq))).elim
  · split at eq <;> simp at eq

/-- Exactly 78 reachable positions with at most four men retain at least two rights. -/
theorem card :
    ∃ g : Fin 78 → {u : Position // Reachable u ∧
      allSq.countP (fun s => (u.board s).isSome) ≤ 4 ∧
      2 ≤ u.castling.wk.toNat + u.castling.wq.toNat + u.castling.bk.toNat + u.castling.bq.toNat},
      Function.Injective g ∧ Function.Surjective g := by
  have good (k : Key) (hk : k ∈ all) :
      Reachable (pos k) ∧ men (pos k).board ≤ 4 ∧ 2 ≤ rightsCount (pos k).castling := by
    have a := List.all_eq_true.mp fields k hk
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
    refine ⟨?_,Nat.le_of_eq a.1,a.2⟩
    rcases List.mem_append.mp hk with g|g
    · exact covered0 k g
    · exact covered1 k g
  refine enumerate (l := all) (by decide +kernel) (by decide +kernel)
    (fun k => ⟨pos k.val,good _ k.property⟩) ?_ ?_
  · exact fun _ _ e => Subtype.ext (unique (congrArg Subtype.val e))
  · rintro ⟨u,hu,n,r⟩
    obtain ⟨c,e⟩ := owner hu n r
    obtain ⟨s,f,rfl⟩ := shape hu n e
    exact ⟨⟨(c,s),complete c s f (reachable_inv hu).safe⟩,rfl⟩

end Wings
end Chess.Few.Four
