import ChessBound.Few.Four.Trace

/-! Combine the disjoint en passant layers. -/
namespace Chess.Few.Four
open Three

def labels : List Pair :=
  ((grid [.white,.black] fun c => grid (allSq.filter fun p => rank p == pawnRank c)
    fun _ => allSq).map (fun a => Pair.mk a.1 a.2.1 a.2.2)).filter valid

theorem memberLabel {l : Pair} : l ∈ labels ↔ valid l = true := by
  rw [labels,List.mem_filter]
  refine ⟨And.right,fun v => ⟨List.mem_map.mpr ⟨(l.c,l.p,l.q),?_,rfl⟩,v⟩⟩
  simp only [grid_mem,List.mem_filter,mem_allSq]
  simp only [valid,Bool.and_eq_true] at v
  exact ⟨by cases l.c <;> simp,⟨trivial,v.1.1.1⟩,trivial⟩

abbrev Entry := Pair × Three.Key
def value (e : Entry) := target e.1 e.2.1 e.2.2.1

def Rows (ls : List Pair) (n : Nat) : Prop :=
  ls.Nodup → ∃ xs : List Entry, xs.length = n ∧ xs.Nodup ∧
    (∀ l w b t, (l,w,b,t) ∈ xs ↔ l ∈ ls ∧ t = false ∧ Has (mask l) w b) ∧
    ∀ e ∈ xs, Reachable (value e)

/-- Check both coverage by real games and the number of mask bits. -/
theorem certify {l : Pair} {x y z : Nat} (a : Side l false x) (b : Side l true y)
    (extra : Side l false z) (n : Nat)
    (test : valid l = true ∧
      mask l &&& ((sweep (quiet l) (quiet l) 12 x y).1 ||| z) = mask l ∧
      pop 12 (mask l) = n) : Rows [l] n := by
  intro _
  obtain ⟨v,sub,cnt⟩ := test
  refine ⟨(row false (mask l)).map (Prod.mk l),?_,?_,?_,?_⟩
  · rw [List.length_map,row_size,cnt]
  · apply List.pairwise_map.mpr
    exact (row_distinct ..).imp fun ne e => ne (congrArg Prod.snd e)
  · intro j w k t
    by_cases e : j = l
    · simp [e,row_mem]
    simp [e,Ne.symm e]
  · intro e he
    obtain ⟨⟨w,k,t⟩,mem,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,h⟩ := row_mem.mp mem
    have fw := join (grow (paths v).1 12 a b).1 extra
    apply advance v h
    exact (fw w k (hit_and.mp (by rw [sub]; exact h : Has (mask l &&&
      ((sweep (quiet l) (quiet l) 12 x y).1 ||| z)) w k)).2).2

/-- Join two disjoint groups without counting the same key twice. -/
theorem append {ls rs : List Pair} {m n : Nat} (a : Rows ls m) (b : Rows rs n) :
    Rows (ls ++ rs) (m+n) := by
  intro h
  obtain ⟨hl,hr,sep⟩ := List.pairwise_append.mp h
  obtain ⟨xs,xlen,xnd,xmem,xr⟩ := a hl
  obtain ⟨ys,ylen,ynd,ymem,yr⟩ := b hr
  refine ⟨xs ++ ys,by rw [List.length_append,xlen,ylen],?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨xnd,ynd,?_⟩
    rintro ⟨l,w,b,t⟩ hx _ hy rfl
    exact sep l ((xmem ..).mp hx).1 l ((ymem ..).mp hy).1 rfl
  · intro l w b t
    rw [List.mem_append,List.mem_append,xmem,ymem,or_and_right]
  · intro e he
    exact (List.mem_append.mp he).elim (xr e) (yr e)

theorem finalFit {l : Pair} {w b : Sq} (v : valid l = true) (h : Has (mask l) w b) :
    Fit (after l) w b := by
  obtain ⟨⟨f,_⟩,_,wl,bl⟩ := (mask_iff v).mp h
  exact ⟨f.sep,(paths v).2.2.2.2.1,wl,bl,f.wq,f.bq⟩

/-- The turn identifies the mover. The target determines its home square.
The board then identifies the kings and the adjacent pawn. -/
theorem uniqueKey {l j : Pair} {w b x y : Sq} (v : valid l = true) (u : valid j = true)
    (h : Has (mask l) w b) (e : target l w b = target j x y) :
    (l,w,b) = (j,x,y) := by
  have turn : l.c.opp = j.c.opp := congrArg Position.turn e
  have c : l.c = j.c := by simpa only [opp_opp] using congrArg Color.opp turn
  have mt : mid l = mid j := Option.some.inj (congrArg Position.ep e)
  have f := finalFit v h
  simp only [valid,Bool.and_eq_true,beq_iff_eq,shift_eq] at v u
  have p : l.p = j.p := by
    apply sq_ext
    · have a := v.1.1.2.1
      rw [mt] at a
      have := u.1.1.2.1
      omega
    · rw [v.1.1.1,u.1.1.1,c]
  have eq : board (after l) w b = board (after j) x y := congrArg Position.board e
  have hw := f.first
  have hb := f.second
  have hq := otherPawn (l:=after l) (w:=w) (b:=b)
  rw [eq] at hw hb hq
  have a := occupants hw
  have d := occupants hb
  have g := occupants hq
  simp [after,c,opp_ne,(opp_ne j.c).symm] at a d g
  have lj : l = j := by cases l; cases j; simp_all only
  rw [lj,a,d]

/-- Index all positions having an en passant target in the sparse row. -/
theorem finish {ls : List Pair} {n : Nat} (a : Rows ls n) (e : ls = labels) (nd : ls.Nodup) :
    ∃ g : Fin n → {p : Position // Reachable p ∧ men p.board ≤ 4 ∧ p.ep ≠ none},
      Function.Injective g ∧ Function.Surjective g := by
  obtain ⟨xs,len,distinct,mem,reach⟩ := a nd
  simp only [e,memberLabel] at mem
  have ok (z : {e // e ∈ xs}) : Reachable (value z.val) ∧
      men (value z.val).board ≤ 4 ∧ (value z.val).ep ≠ none := by
    obtain ⟨⟨l,w,b,t⟩,hz⟩ := z
    obtain ⟨v,_,bit⟩ := (mem ..).mp hz
    exact ⟨reach _ hz, Nat.le_of_eq (finalFit v bit).count,by simp [value,target]⟩
  refine enumerate len distinct (fun z => ⟨value z.val,ok z⟩) ?_ ?_
  · rintro ⟨⟨l,w,b,t⟩,h⟩ ⟨⟨j,x,y,s⟩,k⟩ eq
    obtain ⟨v,rfl,bit⟩ := (mem ..).mp h
    obtain ⟨u,rfl,_⟩ := (mem ..).mp k
    have key := uniqueKey v u bit (x:=x) (y:=y) (congrArg Subtype.val eq)
    simp only [Prod.mk.injEq] at key
    exact Subtype.ext (by simp [key.1,key.2.1,key.2.2])
  · rintro ⟨p,hr,n,ne⟩
    obtain ⟨t,he⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨l,w,b,v,bit,eq⟩ := trace hr n he
    exact ⟨⟨(l,w,b,false),(mem ..).mpr ⟨v,rfl,bit⟩⟩,Subtype.ext eq⟩

end Chess.Few.Four
