import ChessBound.Few.Two
import ChessBound.Few.Finish

namespace Chess.Few.Three

abbrev Entry := Layer × Key

/-- Defer the distinctness of the layer labels until the entire list is assembled. -/
def Batch (ls : List Layer) (n : Nat) : Prop :=
  ls.Nodup → ∃ xs : List Entry, xs.length = n ∧ xs.Nodup ∧
    ∀ l w b t, (l,w,b,t) ∈ xs ↔ l ∈ ls ∧ Real l w b t

theorem one {l : Layer} {n : Nat} (h : Done l n) : Batch [l] n := by
  intro _
  obtain ⟨_,xs,len,nd,mem⟩ := h
  refine ⟨xs.map (Prod.mk l), by rw [List.length_map,len],?_,?_⟩
  · apply List.pairwise_map.mpr
    exact nd.imp fun h e => h (congrArg Prod.snd e)
  intro a w b t
  by_cases e : a = l
  · simp [e,mem]
  simp [e,Ne.symm e]

theorem cat {ls rs : List Layer} {m n : Nat} (a : Batch ls m) (b : Batch rs n) :
    Batch (ls ++ rs) (m+n) := by
  intro h
  obtain ⟨hl,hr,sep⟩ := List.pairwise_append.mp h
  obtain ⟨xs,xlen,xnd,xmem⟩ := a hl
  obtain ⟨ys,ylen,ynd,ymem⟩ := b hr
  refine ⟨xs ++ ys,by rw [List.length_append,xlen,ylen],?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨xnd,ynd,?_⟩
    rintro ⟨l,w,b,t⟩ hx _ hy rfl
    exact sep l ((xmem ..).mp hx).1 l ((ymem ..).mp hy).1 rfl
  intro l w b t
  rw [List.mem_append,List.mem_append,xmem,ymem,or_and_right]

abbrev Label := Color × Kind × Bool × Sq

def labels : List Label :=
  grid [.white,.black] fun _ =>
    grid [.pawn,.knight,.bishop,.rook,.queen] fun _ =>
      grid [false,true] fun _ => allSq

def layerOf (a : Label) : Layer := ⟨a.1,a.2.1,a.2.2.2,a.2.2.1⟩
def allLayers := (labels.map layerOf).filter ok

theorem all_distinct : allLayers.Nodup := by
  have hn : labels.Nodup :=
    grid_nodup (by decide) fun _ =>
      grid_nodup (by decide) fun _ =>
        grid_nodup (by decide) fun _ => allSq_nodup
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact hn.imp fun ne e => ne (congrArg (fun l => (l.c,l.k,l.right,l.p)) e)

theorem all_mem {l : Layer} : l ∈ allLayers ↔ ok l = true := by
  rw [allLayers,List.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  refine List.mem_map.mpr ⟨(l.c,l.k,l.right,l.p),?_,rfl⟩
  have nk := notKing h
  simp only [labels,grid_mem,mem_allSq]
  refine ⟨by cases l.c <;> simp, ?_, by cases l.right <;> simp, trivial⟩
  cases e : l.k <;> simp_all

theorem castBatch {ls : List Layer} {n : Nat} (h : Batch ls n) (e : ls = allLayers) :
    Batch allLayers n := e ▸ h

end Chess.Few.Three
