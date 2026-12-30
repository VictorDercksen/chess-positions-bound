import ChessBound.HomePawns.Compact

/-! C10. A numerical upper bound and a reduction to counting the
reachable indices of a finite graph. No external count is assumed. -/
namespace Chess
open HomePawns

/-- An injection into the 81 × 630 × 561 non-overlapping placements. -/
theorem reachable_home_pawns_upper :
    ∃ f : {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩)} →
      Fin 28627830, Function.Injective f := by
  refine ⟨fun p => compact (encode p.val)
    (clear_encode p.property.1 ((dense_iff _).mpr p.property.2)), ?_⟩
  rintro ⟨p,hp,dp⟩ ⟨q,hq,dq⟩ eq
  have e := compact_inj (clear_encode hp ((dense_iff _).mpr dp))
    (clear_encode hq ((dense_iff _).mpr dq)) eq
  apply Subtype.ext
  exact (decode_encode hp ((dense_iff _).mpr dp)).symm.trans
    ((congrArg decode e).trans (decode_encode hq ((dense_iff _).mpr dq)))

/-- To obtain the exact C10 conclusion it suffices to count a closed set
of indices with a strictly decreasing parent certificate. -/
theorem HomePawns.card_of_ranked {N : Nat} {selected : Index → Prop} {distance : Index → Nat}
    (cert : Ranked selected distance)
    (count : ∃ f : Fin N → {i // selected i}, Function.Injective f ∧ Function.Surjective f) :
    ∃ g : Fin N → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩)},
      Function.Injective g ∧ Function.Surjective g := by
  have eq : selected = Seen := funext fun i => propext (cert.exact i)
  rw [eq] at count
  obtain ⟨f,inj,sur⟩ := count
  have pred : (fun p : Position => Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩)) =
      (fun p => Reachable p ∧ Dense p) :=
    funext fun p => propext (and_congr_right fun _ => (dense_iff p).symm)
  rw [pred]
  refine ⟨fun i => fromIndex (f i), fun _ _ e => inj (indexed_bijection.1 e), ?_⟩
  intro p
  obtain ⟨i,rfl⟩ := indexed_bijection.2 p
  obtain ⟨j,rfl⟩ := sur i
  exact ⟨j,rfl⟩

end Chess
