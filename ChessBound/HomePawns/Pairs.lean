import ChessBound.HomePawns.Material

/-! Use the order of the 40 squares and 780 unordered pairs in rank.cpp.
Within a pair the smaller square number comes first. -/
namespace Chess.HomePawns

def freeSquares : List Sq :=
  (allSq.filter fun s => 16 ≤ s.val && s.val < 48) ++ [0,1,7,6,56,57,63,62]

def pairs : List (Sq × Sq) := freeSquares.flatMap fun a =>
  (freeSquares.filter (fun b => a < b)).map (fun b => (a,b))

theorem pair_count : pairs.length = 780 := by decide +kernel

theorem free_iff (s : Sq) : s ∈ freeSquares ↔ wall s = none := by
  revert s; decide +kernel

theorem mem_pairs (a b : Sq) :
    (a,b) ∈ pairs ↔ wall a = none ∧ wall b = none ∧ a < b := by
  simp [pairs, List.mem_flatMap, free_iff, and_assoc]
  exact ⟨by rintro ⟨_,ha,_,hb,lt,rfl,rfl⟩; exact ⟨ha,hb,lt⟩,
    fun h => ⟨a,h.1,b,h.2.1,h.2.2,rfl,rfl⟩⟩

theorem distinct_pairs : pairs.Nodup := by
  have free : freeSquares.Nodup := by decide +kernel
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply (free.filter _).imp
    exact fun h eq => h (congrArg Prod.snd eq)
  · apply free.imp
    intro a b ne x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact fun eq => ne (congrArg Prod.fst eq)

abbrev PairId := Fin 780

def squares (i : PairId) : Sq × Sq := pairs[i.val]'(by rw [pair_count]; exact i.isLt)

def pairId (b : Board) (c : Color) : PairId :=
  match horses b c with
  | [x,y] => Fin.ofNat 780 (pairs.idxOf (x,y))
  | _ => 0

theorem squares_inj : Function.Injective squares := by
  intro i j eq
  have h := List.pairwise_iff_getElem.mp distinct_pairs
  have lt (a : PairId) : a.val < pairs.length := by rw [pair_count]; exact a.isLt
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with a|a|a
  · exact (h _ _ (lt i) (lt j) a eq).elim
  · exact a
  · exact (h _ _ (lt j) (lt i) a eq.symm).elim

theorem pair_spec (i : PairId) :
    wall (squares i).1 = none ∧ wall (squares i).2 = none ∧ (squares i).1 < (squares i).2 := by
  apply (mem_pairs _ _).mp
  exact List.getElem_mem (l := pairs) (n := i.val) (by rw [pair_count]; exact i.isLt)

theorem pair_of {b : Board} {c : Color} {x y : Sq} (e : horses b c = [x,y])
    (mem : (x,y) ∈ pairs) : squares (pairId b c) = (x,y) := by
  have lt := List.idxOf_lt_length_of_mem mem
  have n := lt
  rw [pair_count] at n
  have k : (pairId b c).val = pairs.idxOf (x,y) := by
    simp [pairId, e, Fin.ofNat, Nat.mod_eq_of_lt n]
  unfold squares
  simp only [k, List.getElem_idxOf]

theorem knight_free {b : Board} (hb : Layout b) {s : Sq} {c : Color}
    (h : b s = some ⟨c,.knight⟩) : wall s = none := by
  have test : ∀ x : Sq, (wall x).all (fun a => a.kind != .knight) = true := by decide +kernel
  cases e : wall s with
  | none => rfl
  | some a =>
    have bad := test s
    rw [e, (hb.fixed _ _ e).symm.trans h] at bad
    contradiction

/-- The sorted knight list is recovered from its pair number. -/
theorem pair_roundtrip {p : Position} (hp : Reachable p) (h : Dense p) (c : Color) :
    let a := squares (pairId p.board c)
    horses p.board c = [a.1, a.2] := by
  have two := two_knights hp h c
  have sorted : (horses p.board c).Pairwise (· < ·) := (List.pairwise_lt_finRange 64).filter _
  have free (s : Sq) (hs : s ∈ horses p.board c) := knight_free (layout hp h) (mem_horses.mp hs)
  have shape : ∃ x y, horses p.board c = [x,y] := by
    cases e : horses p.board c with
    | nil => simp [e] at two
    | cons x xs =>
      rw [e, List.length_cons] at two
      obtain ⟨y, eq⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
      exact ⟨x,y,by rw [eq]⟩
  obtain ⟨x,y,eq⟩ := shape
  rw [eq] at sorted
  have mem := (mem_pairs x y).mpr ⟨free x (by simp [eq]), free y (by simp [eq]),
    by simpa using sorted⟩
  simp only [eq, pair_of eq mem]

end Chess.HomePawns
