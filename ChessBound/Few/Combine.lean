import ChessBound.Few.Placement
import ChessBound.Few.Batch

namespace Chess.Few.Three

def unpack (a : Entry) := pos a.1 a.2.1 a.2.2.1 a.2.2.2

theorem triples {n : Nat} (count : Batch allLayers n) :
    ∃ xs : List Position, xs.length = n ∧ xs.Nodup ∧
      ∀ q, q ∈ xs ↔ Reachable q ∧ men q.board = 3 := by
  obtain ⟨xs,len,nd,mem⟩ := count all_distinct
  refine ⟨xs.map unpack,by rw [List.length_map,len],?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨l,w,b,t⟩ ⟨a,x,y,u⟩ h g ne e
    obtain ⟨hl,h⟩ := (mem ..).mp h
    obtain ⟨ha,g⟩ := (mem ..).mp g
    exact ne (readBack (all_mem.mp hl) (all_mem.mp ha) h.1 g.1 e)
  intro q
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨l,w,b,t⟩,h,rfl⟩
    have a := ((mem ..).mp h).2
    exact ⟨a.2.2,a.1.count⟩
  · rintro ⟨hr,hm⟩
    obtain ⟨l,w,b,t,good,h,e⟩ := place hr hm
    exact ⟨(l,w,b,t),(mem ..).mpr ⟨all_mem.mpr good,h⟩,e⟩

theorem doubles :
    ∃ xs : List Position, xs.length = 7224 ∧ xs.Nodup ∧
      ∀ q, q ∈ xs ↔ Reachable q ∧ men q.board ≤ 2 := by
  refine ⟨keys.attach.map (fun a => (realise a).val),by simp [size],?_,?_⟩
  · apply List.pairwise_map.mpr
    have aux {α : Type} (xs : List α) (nd : xs.Nodup) : (xs.attach.map Subtype.val).Nodup := by simpa using nd
    have a := aux keys distinct
    exact (List.pairwise_map.mp a).imp fun ne e => ne (congrArg Subtype.val (unique (Subtype.ext e)))
  intro q
  rw [List.mem_map]
  constructor
  · rintro ⟨a,_,rfl⟩
    exact (realise a).property
  · intro h
    obtain ⟨a,ha⟩ := complete ⟨q,h⟩
    exact ⟨a,List.mem_attach ..,congrArg Subtype.val ha⟩

theorem combine {n : Nat} (count : Batch allLayers n) :
    ∃ g : Fin (7224+n) → {p : Position // Reachable p ∧ men p.board ≤ 3},
      Function.Injective g ∧ Function.Surjective g := by
  obtain ⟨xs,xlen,xnd,xmem⟩ := doubles
  obtain ⟨ys,ylen,ynd,ymem⟩ := triples count
  have len : (xs ++ ys).length = 7224+n := by rw [List.length_append,xlen,ylen]
  have nd : (xs ++ ys).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨xnd,ynd,?_⟩
    rintro p hp _ hq rfl
    have a := ((xmem p).mp hp).2
    have b := ((ymem p).mp hq).2
    omega
  have mem (p : Position) : p ∈ xs ++ ys ↔ Reachable p ∧ men p.board ≤ 3 := by
    rw [List.mem_append,xmem,ymem,← and_or_left]
    exact and_congr_right fun _ => by omega
  refine enumerate len nd (fun a => ⟨a.val,(mem _).mp a.property⟩) ?_ ?_
  · intro a b e
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  · exact fun p => ⟨⟨p.val,(mem _).mpr p.property⟩,rfl⟩

end Chess.Few.Three
