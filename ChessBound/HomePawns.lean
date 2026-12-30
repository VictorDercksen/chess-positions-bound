import ChessBound.HomePawns.Paths
import ChessBound.HomePawns.Coverage
import ChessBound.HomePawns.Rows

/-! C10. Exact count of reachable positions with 32 men and all pawns at home. No external count is assumed. -/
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

private theorem count_seen {N : Nat}
    (count : ∃ f : Fin N → {i // Seen i}, Function.Injective f ∧ Function.Surjective f) :
    ∃ g : Fin N → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white, .pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black, .pawn⟩)},
      Function.Injective g ∧ Function.Surjective g := by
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
  exact count_seen count

/-- The waiting king was safe before the last move, so two enemy knights
cannot be giving check at the same time. -/
theorem reachable_home_pawns_no_double {p : Position} (hp : Reachable p)
    (n : allSq.countP (fun s => (p.board s).isSome) = 32)
    (w : ∀ s : Sq, rank s = 1 → p.board s = some ⟨.white,.pawn⟩)
    (b : ∀ s : Sq, rank s = 6 → p.board s = some ⟨.black,.pawn⟩) :
    (p.turn = .white → ¬(p.board 19 = some ⟨.black,.knight⟩ ∧ p.board 21 = some ⟨.black,.knight⟩)) ∧
    (p.turn = .black → ¬(p.board 43 = some ⟨.white,.knight⟩ ∧ p.board 45 = some ⟨.white,.knight⟩)) := by
  have ok := no_double hp ((dense_iff _).mpr ⟨n,w,b⟩)
  constructor <;> rintro turn ⟨left,right⟩ <;> simp [both,turn,left,right] at ok

/-- At least 51 distinct unreachable boards in this class pass both
king-safety tests. Each fails the necessary last-move test. -/
theorem home_pawns_blocked :
    ∃ f : Fin 51 → {p : Position // ¬ Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white,.pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black,.pawn⟩) ∧
      kingSafe p.board .white = true ∧ kingSafe p.board .black = true}, Function.Injective f := by
  have ok (i : Fin 51) := blocked_valid (listed_blocked i)
  refine ⟨fun i => ⟨position (blockedIndex i), blocked_unreachable (listed_blocked i), ?_⟩, ?_⟩
  · obtain ⟨_, dense, safe⟩ := ok i
    obtain ⟨n,w,b⟩ := (dense_iff _).mp dense
    exact ⟨n,w,b,safe⟩
  · intro i j e
    exact blocked_distinct (congrArg Subtype.val e)

/-- Alternative reduction using a single decreasing rank on indices. -/
theorem HomePawns.card_of_rows_and_parents
    (rows : ∀ r, ∃ xs, Row r xs) (distance : Index → Nat)
    (earlier : ∀ i, Candidate i → i ≠ root →
      ∃ j m, Candidate j ∧ arc j m = true ∧ child j m = i ∧ distance j < distance i) :
    ∃ g : Fin 25452174 → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white,.pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black,.pawn⟩)},
      Function.Injective g ∧ Function.Surjective g :=
  card_of_ranked (ranked_of_parents earlier) (assemble rows)

/-- Count every placement surviving the necessary conditions exactly once. -/
theorem HomePawns.candidate_card :
    ∃ f : Fin 25452174 → {i // Candidate i}, Function.Injective f ∧ Function.Surjective f :=
  assemble Bits.rows

theorem reachable_home_pawns_filtered_upper :
    ∃ f : {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white,.pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black,.pawn⟩)} →
      Fin 25452174, Function.Injective f := by
  obtain ⟨f,_,sur⟩ := candidate_card
  have enter (p : Position) (hp : Reachable p) (h : Dense p) : Candidate (readIndex p) :=
    (visit_index ((visit_iff p).mpr ⟨hp,h⟩)).candidate
  refine ⟨fun p => Classical.choose (sur ⟨_,enter p.val p.property.1
    ((dense_iff _).mpr p.property.2)⟩), ?_⟩
  rintro ⟨p,hp,dp⟩ ⟨q,hq,dq⟩ e
  have a := (dense_iff _).mpr dp
  have b := (dense_iff _).mpr dq
  have k : readIndex p = readIndex q := congrArg Subtype.val
    ((Classical.choose_spec (sur ⟨_,enter p hp a⟩)).symm.trans
      ((congrArg f e).trans (Classical.choose_spec (sur ⟨_,enter q hq b⟩))))
  exact Subtype.ext ((position_read hp a).symm.trans ((congrArg position k).trans (position_read hq b)))

/-- The finite paths from the opening establish sufficiency of the filter. -/
theorem HomePawns.candidate_iff (i) : Candidate i ↔ Seen i := by
  refine ⟨?_,Seen.candidate⟩
  intro h
  have ok := (Bits.target_bit (unpack i)).mpr (by rw [index_unpack]; exact h)
  have v := (Bits.all_paths Bits.coverage _ _ ok).2
  rw [Bits.coords_pos] at v
  exact (seen_iff i).mpr ⟨h.1,(visit_iff _).mp v⟩

/-- All rights configurations included, with interchangeable knights counted once. -/
theorem reachable_home_pawns_card :
    ∃ g : Fin 25452174 → {p : Position // Reachable p ∧
      allSq.countP (fun s => (p.board s).isSome) = 32 ∧
      (∀ s : Sq, rank s = 1 → p.board s = some ⟨.white,.pawn⟩) ∧
      (∀ s : Sq, rank s = 6 → p.board s = some ⟨.black,.pawn⟩)},
      Function.Injective g ∧ Function.Surjective g := by
  have e : Candidate = Seen := funext fun i => propext (candidate_iff i)
  have count := candidate_card
  rw [e] at count
  exact count_seen count

end Chess
