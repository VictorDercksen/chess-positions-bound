import ChessSolve.Drawn.Region
import ChessBound.RegMny

namespace Chess.Drawn
open Chess.Reg

/-- Split on exactly k occurrences of one square-sensitive code. -/
theorem select (i n : Nat) (Q : Board → Prop) : ∀ (l : List Sq) (k : Nat), l.Nodup →
    (∀ x y : List Sq, (x ++ y).Perm l → x.length = k →
      Mny (fun b => Q b ∧ (∀ s ∈ x, ccod (b s) s = i) ∧ ∀ s ∈ y, ccod (b s) s ≠ i) n) →
    Mny Q (ch l.length k * n)
  | [], 0, _, h => (h [] [] (by simp) rfl).mono (by simp [ch]) (fun _ h => h.1)
  | [], _+1, _, _ => by simp only [List.length_nil,ch,Nat.zero_mul]; exact Mny.zero _
  | a :: l, k, nd, h => by
    have skip := select i n (fun b => Q b ∧ ccod (b a) a ≠ i) l k
      (List.nodup_cons.mp nd).2 (fun x y p e =>
        (h x (a :: y) (List.perm_middle.trans (p.cons a)) e).mono (Nat.le_refl _)
          fun b t => ⟨⟨t.1,t.2.2 a (by simp)⟩, t.2.1, fun s hs => t.2.2 s (by simp [hs])⟩)
    cases k with
    | zero => exact skip.mono (by simp [ch]) fun _ h => h.1
    | succ k =>
      have take := select i n (fun b => Q b ∧ ccod (b a) a = i) l k
        (List.nodup_cons.mp nd).2 (fun x y p e =>
          (h (a :: x) y (p.cons a) (by simp [e])).mono (Nat.le_refl _)
            fun b t => ⟨⟨t.1,t.2.1 a (by simp)⟩, fun s hs => t.2.1 s (by simp [hs]), t.2.2⟩)
      rw [List.length_cons,ch,Nat.add_mul]
      exact take.add skip (fun _ t s => s.2 t.2) (fun _ h => h.1) (fun _ h => h.1)

structure Pack (base : Board) (l : List Sq) (v : List Nat) (b : Board) : Prop where
  off : ∀ s, s ∉ l → b s = base s
  perm : (inventory b l).Perm v

/-- Choose k squares in x, leaving the others and y to the next choice. -/
theorem place {x y : List Sq} {k i n : Nat} {v : List Nat} (p : Piece)
    (nd : (x ++ y).Nodup) (code : ∀ s ∈ x, ccod (some p) s = i) (ne : i ∉ v)
    (next : ∀ (t : List Sq), (t ++ y).Nodup → t.length + k = x.length →
      ∀ base, Mny (Pack base (t ++ y) v) n) (base : Board) :
    Mny (Pack base (x ++ y) (List.replicate k i ++ v)) (ch x.length k * n) := by
  apply select i n _ x k (List.nodup_append.mp nd).1
  intro r t perm len
  have eq : (r ++ (t ++ y)).Perm (x ++ y) := by
    rw [← List.append_assoc]
    exact perm.append_right y
  have dn := List.nodup_append.mp (eq.symm.nodup nd)
  let f : Board := fun s => if s ∈ r then some p else base s
  refine (next t dn.2.1 (by have := perm.length_eq; rw [List.length_append] at this; omega)
    f).mono (Nat.le_refl _) ?_
  intro b h
  have onR : ∀ s ∈ r, ccod (b s) s = i := by
    intro s hs
    rw [h.off s (fun e => dn.2.2 s hs s e rfl)]
    simp only [f,hs,ite_true]
    exact code s (perm.subset (by simp [hs]))
  refine ⟨⟨?_,?_⟩, onR, ?_⟩
  · intro s hs
    have no := mt eq.mem_iff.mp hs
    rw [List.mem_append,not_or] at no
    rw [h.off s no.2]
    simp [f,no.1]
  · refine (eq.symm.map (fun s => ccod (b s) s)).trans ?_
    rw [List.map_append,List.map_eq_replicate_iff.mpr onR,len]
    exact h.perm.append_left _
  · intro s hs e
    exact ne (h.perm.subset (List.mem_map.mpr ⟨s,by simp [hs],e⟩))

/-- Reordering the list of available squares preserves the count. -/
theorem reorder {x y : List Sq} {base v n} (p : x.Perm y)
    (h : Mny (Pack base x v) n) : Mny (Pack base y v) n :=
  h.mono (Nat.le_refl _) fun _ t =>
    ⟨fun s hs => t.off s (mt p.mem_iff.mp hs), (p.symm.map _).trans t.perm⟩

/-- A non-bishop may use any remaining square. -/
theorem anySquare {x : List Sq} {k i n : Nat} {v : List Nat} (p : Piece)
    (nd : x.Nodup) (code : ∀ s, ccod (some p) s = i) (ne : i ∉ v)
    (next : ∀ t : List Sq, t.Nodup → t.length + k = x.length →
      ∀ base, Mny (Pack base t v) n) (base : Board) :
    Mny (Pack base x (List.replicate k i ++ v)) (ch x.length k * n) := by
  refine reorder (x := x ++ []) (by simp) (place p (by simpa) (fun s _ => code s) ne ?_ base)
  simpa

def material (m : Nat) :=
  List.replicate 1 3 ++ (List.replicate 1 19 ++ (List.replicate 4 5 ++
    (List.replicate 4 2 ++ (List.replicate 3 4 ++ List.replicate m 0))))

def ways (d l : Nat) := ch d 1 * (ch l 1 * (ch (d+l-2) 4 *
  (ch (d+l-6) 4 * (ch (d+l-10) 3 * 1))))

/-- Choose one bishop on each colour first, then queens, knights and rooks. -/
theorem arrange (d l : List Sq) (nd : (d ++ l).Nodup) (dark : ∀ s ∈ d, dk s = true)
    (light : ∀ s ∈ l, dk s = false) (base : Board) :
    Mny (Pack base (d ++ l) (material (d.length+l.length-13))) (ways d.length l.length) := by
  unfold ways material
  refine place ⟨.white,.bishop⟩ nd (fun s h => by simp [ccod,cod,isB,dark s h])
    (by simp) ?_ base
  intro a hn ha f
  refine reorder List.perm_append_comm (place ⟨.white,.bishop⟩
    (List.perm_append_comm.nodup hn) (fun s h => by simp [ccod,cod,isB,light s h]) (by simp) ?_ f)
  intro b hb hl g
  rw [show d.length + l.length - 2 = (b ++ a).length by simp; omega]
  refine anySquare ⟨.white,.queen⟩ hb (fun _ => rfl) (by simp) ?_ g
  intro c hc he j
  rw [List.length_append] at he
  rw [show d.length + l.length - 6 = c.length by omega]
  refine anySquare ⟨.white,.knight⟩ hc (fun _ => rfl) (by simp) ?_ j
  intro t ht he' o
  rw [show d.length + l.length - 10 = t.length by omega]
  refine anySquare ⟨.white,.rook⟩ ht (fun _ => rfl) (by simp) ?_ o
  intro r _ hr u
  let z : Board := fun s => if s ∈ r then none else u s
  refine Mny.one (b := z) ⟨fun s hs => by simp [z,hs], ?_⟩
  rw [show d.length + l.length - 13 = r.length by omega]
  exact List.Perm.of_eq (List.map_eq_replicate_iff.mpr (by intro s hs; simp [z,hs,ccod,cod,isB]))

end Chess.Drawn
