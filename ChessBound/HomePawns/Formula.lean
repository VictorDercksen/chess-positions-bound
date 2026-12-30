import ChessBound.HomePawns.Candidates
import ChessBound.HomePawns.Compact

/-! An arithmetic target for each of the 81 rook configurations.
The arithmetic is checked. The interpretation as a count of Candidate
is an explicit premise of the assembly theorem below. -/
namespace Chess.HomePawns

/-- Unordered pairs with i dark members out of d dark and l light sites. -/
def ways (d l : Nat) : Nat → Nat
  | 0 => l * (l-1) / 2
  | 1 => d * l
  | 2 => d * (d-1) / 2
  | _ => 0

def sum3 (f : Nat → Nat) := f 0 + f 1 + f 2

/-- Proposed contribution before removing the explicit blocked list.
Choose the moving pair first, excluding its two checking squares.
A simultaneous double check by the other pair fixes both its squares. -/
def contribution (d turn : Nat) : Nat :=
  let l := 36 - d
  sum3 fun i =>
    let first := if turn = 0 then ways (d-2) l i else ways d (l-2) i
    let second := sum3 fun j =>
      if (20-d+i+j) % 2 = turn then ways (d-i) (l-(2-i)) j else 0
    let bothChecks := if (20-d+i) % 2 = turn then ways (d-2) (l-2) i else 0
    first * second - bothChecks

def proposed (r : RookId) : Nat :=
  let d := (remaining r).countP isDark
  contribution d 0 + contribution d 1 - blocked.countP (fun i => (unpack i).r == r)

set_option maxHeartbeats 5000000 in
/-- This equality concerns the formula alone. -/
theorem sum_proposed : ((List.finRange 81).map proposed).sum = 25452174 := by
  decide +kernel

def Row (r : RookId) (xs : List Index) : Prop :=
  xs.length = proposed r ∧ xs.Nodup ∧
    ∀ i, i ∈ xs ↔ (unpack i).r = r ∧ Candidate i

/-- The rows are disjoint by construction. Only their individual
sizes, membership and internal uniqueness remain to be supplied. -/
theorem assemble (rows : ∀ r, ∃ xs, Row r xs) :
    ∃ f : Fin 25452174 → {i // Candidate i}, Function.Injective f ∧ Function.Surjective f := by
  let part (r : RookId) := Classical.choose (rows r)
  have spec (r) : Row r (part r) := Classical.choose_spec (rows r)
  let xs := (List.finRange 81).flatMap part
  have mem (i) : i ∈ xs ↔ Candidate i := by
    constructor
    · intro hi
      obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hi
      exact ((spec r).2.2 i).mp hr |>.2
    · intro hi
      exact List.mem_flatMap.mpr ⟨_, List.mem_finRange (unpack i).r,
        ((spec _).2.2 i).mpr ⟨rfl,hi⟩⟩
  have length : xs.length = 25452174 := by
    have lengths : ∀ l : List RookId, (l.flatMap part).length = (l.map proposed).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih, (spec a).1]
    exact (lengths _).trans sum_proposed
  have nd : xs.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => (spec a).2.1, (List.nodup_finRange 81).imp ?_⟩
    intro a b ne x hx y hy eq
    have r := (((spec a).2.2 x).mp hx).1
    have s := (((spec b).2.2 y).mp hy).1
    rw [eq, s] at r
    exact ne r.symm
  have lt (n : Fin 25452174) : n.val < xs.length := length.symm ▸ n.isLt
  refine ⟨fun n => ⟨xs[n.val]'(lt n), (mem _).mp (List.getElem_mem (lt n))⟩, ?_, ?_⟩
  · intro i j eq
    have e : xs[i.val]'(lt i) = xs[j.val]'(lt j) := congrArg Subtype.val eq
    have diff := List.pairwise_iff_getElem.mp nd
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with a|a|a
    · exact (diff _ _ (lt i) (lt j) a e).elim
    · exact a
    · exact (diff _ _ (lt j) (lt i) a e.symm).elim
  · rintro ⟨i, hi⟩
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem ((mem i).mpr hi)
    exact ⟨⟨j,by omega⟩, Subtype.ext eq⟩

end Chess.HomePawns
