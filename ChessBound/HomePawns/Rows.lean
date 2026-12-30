import ChessBound.HomePawns.Canonical
import ChessBound.HomePawns.Totals

namespace Chess.HomePawns.Bits

theorem target_bit (z) : has (target z.r) (coords z) = true ↔ Candidate (index z) := by
  rw [target,band,band,Bool.and_eq_true,Bool.and_eq_true,valid_bit,bneg,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,holes_bit,Candidate,position,unpack_index]
  by_cases h : Fits z.r (coords z)
  · have side_iff (c) : has (side z.r c) (coords z) = true ↔
        moving z.r (coords z) = c ∧ danger (board z.r (coords z)) c.opp = false ∧
        both (pos z.r (coords z) c) = false := by
      simp only [side,band,Bool.and_eq_true,bneg,Bool.not_eq_true',h.turn,h.danger,h.both,and_assoc]
    rw [bor,Bool.or_eq_true,side_iff,side_iff,← coords_pos]
    have hc := (coords_fits z).mp h
    cases e : moving z.r (coords z) <;> simp [h,hc,pos,and_assoc]
  · simp [h,mt (coords_fits z).mpr h]

def findPair (x y : Sq) := Fin.ofNat 780 (pairs.idxOf (x,y))
def key (r : RookId) (t : Tuple) : Key :=
  ⟨r,findPair (loc t 0) (loc t 1),findPair (loc t 2) (loc t 3)⟩

theorem find_spec (t i j) (h : loc t i < loc t j) :
    squares (findPair (loc t i) (loc t j)) = (loc t i,loc t j) := by
  have mem := (mem_pairs _ _).mpr ⟨free (t i),free (t j),h⟩
  have n := List.idxOf_lt_length_of_mem mem
  rw [pair_count] at n
  unfold squares
  simp only [findPair,loc,Fin.ofNat,Nat.mod_eq_of_lt n,List.getElem_idxOf]

theorem coords_key (r t) (h : has ordered t) : coords (key r t) = t := by
  obtain ⟨a,b⟩ := (ordered_bit _).mp h
  funext i
  simp only [coords,key,find_spec t _ _ a,find_spec t _ _ b]; simp only [loc,cell_square]
  rcases axes i with rfl|rfl|rfl|rfl <;> rfl

theorem key_coords (z) : key z.r (coords z) = z :=
  key_inj rfl (coords_key _ _ (coords_ord z))

def label (r : RookId) (n : Nat) := index (key r (read n))
def code (i : Index) := num (coords (unpack i))

theorem row_sound (r n) (h : Nat.testBit (rowBits r) n) :
    code (label r n) = n ∧ (unpack (label r n)).r = r ∧ Candidate (label r n) := by
  have lt : n < size := by
    simp only [rowBits,whole,Nat.testBit_and,low_bit,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  have b : has (rowBits r) (read n) := by rw [has,num_read lt]; exact h
  simp only [rowBits,band,Bool.and_eq_true,full] at b
  have eq := coords_key r _ b.2.1
  refine ⟨?_,?_,(target_bit (key r (read n))).mp ?_⟩
  · rw [code,label,unpack_index,eq,num_read lt]
  · rw [label,unpack_index]; rfl
  · rw [eq]; exact b.2.2

theorem row_complete {r i} (hr : (unpack i).r = r) (h : Candidate i) :
    label r (code i) = i ∧ Nat.testBit (rowBits r) (code i) := by
  subst r
  constructor
  · rw [label,code,read_num,key_coords,index_unpack]
  · change has (rowBits _) (coords (unpack i)) = true
    simp only [rowBits,band,full,coords_ord,Bool.true_and,target_bit,index_unpack,h]

theorem build_row (r : RookId) (n : Nat) (large : size ≤ n)
    (len : ((List.range n).filter (rowBits r).testBit).length = proposed r) :
    ∃ xs, Row r xs := by
  let l := (List.range n).filter (rowBits r).testBit
  have good (x) (hx : x ∈ l) := row_sound r x (List.mem_filter.mp hx).2
  refine ⟨l.map (label r), (List.length_map _).trans len, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    have nd : l.Nodup := List.nodup_range.filter _
    apply nd.imp_of_mem
    intro x y hx hy ne e
    exact ne ((good x hx).1.symm.trans ((congrArg code e).trans (good y hy).1))
  · intro i
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (good x hx).2
    · rintro ⟨hr,h⟩
      have a := row_complete hr h
      exact ⟨code i,List.mem_filter.mpr ⟨List.mem_range.mpr
        (Nat.lt_of_lt_of_le (bound _) large),a.2⟩,a.1⟩

theorem rows (r) : ∃ xs, Row r xs :=
  build_row r (2^22) (by decide) ((pop_spec (rowBits r)).symm.trans (totals r))

end Chess.HomePawns.Bits
