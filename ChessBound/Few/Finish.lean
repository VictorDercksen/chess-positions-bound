import ChessBound.Few.Retro
import ChessBound.Few.Forward

/-! For each layer, subtract the forward masks from the static masks.
Only the difference needs the last-move test. -/
namespace Chess.Few.Three

abbrev Key := Sq × Sq × Bool

def decode (t : Bool) (i : Nat) : Key := (Fin.ofNat 64 i, Fin.ofNat 64 (i/64), t)
def row (t : Bool) (x : Nat) : List Key :=
  ((List.range 4096).filter x.testBit).map (decode t)

theorem inverse (i : Nat) (hi : i < 4096) :
    ix (decode t i).1 (decode t i).2.1 = i := by
  simp [decode,ix,Fin.ofNat]
  omega

theorem row_distinct (t : Bool) (x : Nat) : (row t x).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ List.nodup_range)
  intro i j hi hj ne e
  have a := inverse (t := t) i (List.mem_range.mp (List.mem_filter.mp hi).1)
  have b := inverse (t := t) j (List.mem_range.mp (List.mem_filter.mp hj).1)
  rw [e,b] at a
  exact ne a.symm

theorem row_mem {t u : Bool} {w b : Sq} {x : Nat} :
    (w,b,t) ∈ row u x ↔ t = u ∧ Has x w b := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    obtain ⟨hi,hx⟩ := List.mem_filter.mp hi
    have a := inverse (t := u) i (List.mem_range.mp hi)
    rw [e] at a
    exact ⟨(congrArg (fun k : Key => k.2.2) e).symm,by unfold Has; rw [a]; exact hx⟩
  · rintro ⟨rfl,hx⟩
    apply List.mem_map.mpr
    refine ⟨ix w b,List.mem_filter.mpr ⟨List.mem_range.mpr (by unfold ix; omega),hx⟩,?_⟩
    simp [decode,ix,Fin.ext_iff,Fin.ofNat]
    omega

theorem row_size (t : Bool) (x : Nat) : (row t x).length = pop 12 x := by
  rw [row,List.length_map,← List.countP_eq_length_filter,pop_eq]

def Done (l : Layer) (n : Nat) : Prop :=
  ok l = true ∧ ∃ xs : List Key, xs.length = n ∧ xs.Nodup ∧
    ∀ w b t, (w,b,t) ∈ xs ↔ Real l w b t

def covered (l : Layer) (t : Bool) (u x : Nat) (xs : List (Sq × Sq)) : Bool :=
  (x &&& u == x) && (diff u x == union xs (fun a => 2^ix a.1 a.2)) &&
    xs.all fun a => !(if t then ownerUndo l a.1 a.2 else defUndo l a.1 a.2)

variable {l : Layer} {u v x y n : Nat} {t : Bool} {w b : Sq}

theorem static_mem (st : Static l u v) :
    (Has (if t then v else u) w b → (l.right = true → w = home l.c)) ∧
    (Real l w b t → Has (if t then v else u) w b) := by
  rw [← st.down,← st.up]
  cases t
  · simp only [Bool.false_eq_true,ite_false,on_iff st.good]
    refine ⟨fun a => a.1.2, fun h => ⟨⟨h.1,h.2.1⟩,?_⟩⟩
    have safe := (reachable_inv h.2.2).safe
    simp only [pos,Bool.false_eq_true,ite_false] at safe
    exact no_check safe h.1.defender (extra l w b)
  · simp only [ite_true,allowed_iff st.good]
    exact ⟨fun a => a.2, fun h => ⟨h.1,h.2.1⟩⟩

theorem exact_row (st : Static l u v) (fw : Side l t x) {xs : List (Sq × Sq)}
    (test : covered l t (if t then v else u) x xs = true) :
    Has x w b ↔ Real l w b t := by
  simp only [covered,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true'] at test
  obtain ⟨⟨sub,missing⟩,bad⟩ := test
  constructor
  · intro hx
    obtain ⟨fit,hr⟩ := fw w b hx
    refine ⟨fit,?_,hr⟩
    have a := (hit_and.mp (by rw [sub]; exact hx : Has (x &&& (if t then v else u)) w b)).2
    exact (static_mem st).1 a
  · intro h
    have a := (static_mem st).2 h
    apply Classical.byContradiction
    intro hn
    have hm := hit_diff.mpr ⟨a,hn⟩
    rw [missing] at hm
    obtain ⟨⟨i,j⟩,mem,hij⟩ := (in_union (xs:=xs) (f:=fun a => 2^ix a.1 a.2) (i:=ix w b)).mp hm
    obtain ⟨rfl,rfl⟩ := (single (x:=i) (y:=j) (w:=w) (b:=b)).mp hij
    exact Bool.noConfusion ((bad _ mem).symm.trans (needed st.good h))

theorem finish (st : Static l u v) (fw : Side l false x) (bw : Side l true y)
    (xs ys : List (Sq × Sq))
    (test : covered l false u x xs = true ∧ covered l true v y ys = true ∧ pop 12 x + pop 12 y = n) :
    Done l n := by
  refine ⟨st.good,row false x ++ row true y,?_,?_,?_⟩
  · rw [List.length_append,row_size,row_size,test.2.2]
  · apply List.pairwise_append.mpr
    refine ⟨row_distinct ..,row_distinct ..,?_⟩
    rintro ⟨w,b,t⟩ h _ g rfl
    exact Bool.noConfusion ((row_mem.mp h).1.symm.trans (row_mem.mp g).1)
  intro w b t
  rw [List.mem_append,row_mem,row_mem]
  cases t <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
    true_and,false_and,false_or,or_false]
  · exact exact_row (w:=w) (b:=b) (xs:=xs) st fw test.1
  · exact exact_row (w:=w) (b:=b) (xs:=ys) st bw test.2.1

end Chess.Few.Three
