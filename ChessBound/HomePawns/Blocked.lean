import ChessBound.HomePawns.Last

/-! Indices from the blocked line of research/home_pawns/rank.cpp.
The kernel checks each obstruction independently of the traversal. -/
namespace Chess.HomePawns

def blocked : List Index := [
  486345, 1517844, 1733224, 3343044, 4215321, 4224699, 4898277,
  5961945, 7208824, 9690921, 9700299, 11557060, 12213899, 12356750,
  14039099, 14181950, 14768473, 15376873, 16330899, 16913145, 18160024,
  20642121, 20651499, 22388745, 23635624, 26117721, 26127099, 27983860,
  32757699, 34120201, 34263052, 34486578, 35945401, 36088252, 36311778,
  36674775, 36920178, 37283175, 37528578, 38233299, 43708899, 44257195,
  44865595, 45535678, 45537243, 46082395, 46690795, 48020121, 48027153,
  48028718, 49124395]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem blocked_test : blocked.all (fun i => !retreat (position i)) = true := by
  decide +kernel

/-- No index on this list can be reached from the opening. -/
theorem blocked_unseen {i : Index} (h : i ∈ blocked) : ¬ Seen i := by
  intro v
  have fail := List.all_eq_true.mp blocked_test i h
  obtain ⟨_, hp, hd⟩ := (seen_iff i).mp v
  simp [can_retreat hp hd] at fail

/-- These are genuine boards, not collisions or boards rejected by king safety. -/
def inspect (i : Index) : Bool :=
  let p := position i
  readIndex p == i && men p.board == 32 &&
  (allSq.all fun x =>
    (rank x != 1 || p.board x == some ⟨.white,.pawn⟩) &&
    (rank x != 6 || p.board x == some ⟨.black,.pawn⟩)) &&
  kingSafe p.board .white && kingSafe p.board .black

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem inspected : blocked.all inspect = true := by decide +kernel

theorem blocked_valid {i : Index} (h : i ∈ blocked) :
    readIndex (position i) = i ∧ Dense (position i) ∧
    kingSafe (position i).board .white = true ∧ kingSafe (position i).board .black = true := by
  have yes := List.all_eq_true.mp inspected i h
  simp only [inspect, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at yes
  obtain ⟨⟨⟨⟨r, n⟩, atSq⟩, w⟩, b⟩ := yes
  refine ⟨r, (dense_iff _).mpr ⟨n, ?_, ?_⟩, w, b⟩
  · intro x rankX
    simpa [rankX] using (atSq x (mem_allSq x)).1
  · intro x rankX
    simpa [rankX] using (atSq x (mem_allSq x)).2

theorem blocked_unreachable {i : Index} (h : i ∈ blocked) : ¬ Reachable (position i) := by
  intro hp
  have bad := List.all_eq_true.mp blocked_test i h
  simp [can_retreat hp (blocked_valid h).2.1] at bad

def blockedIndex (i : Fin 51) : Index :=
  blocked[i.val]'(by rw [show blocked.length = 51 by rfl]; exact i.isLt)

theorem listed_blocked (i : Fin 51) : blockedIndex i ∈ blocked :=
  List.getElem_mem (l := blocked) (n := i.val) (by rw [show blocked.length = 51 by rfl]; exact i.isLt)

theorem blocked_distinct : Function.Injective (fun i => position (blockedIndex i)) := by
  intro x y eq
  have e := congrArg readIndex eq
  rw [(blocked_valid (listed_blocked x)).1, (blocked_valid (listed_blocked y)).1] at e
  have asc : blocked.Pairwise (· < ·) := by decide +kernel
  have lt (i : Fin 51) : i.val < blocked.length := i.isLt
  have bound := List.pairwise_iff_getElem.mp asc
  apply Fin.ext
  rcases Nat.lt_trichotomy x.val y.val with a|a|a
  · exact (Fin.ne_of_lt (bound _ _ (lt x) (lt y) a) e).elim
  · exact a
  · exact (Fin.ne_of_lt (bound _ _ (lt y) (lt x) a) e.symm).elim

end Chess.HomePawns
