import ChessBound.Few.Four.ByRights

/-! Canonical coordinates for both outstanding rows. The kings are in
turn order. The extra pieces are in square order, even for like men. -/
namespace Chess.Few.Four

structure Layout where
  turn : Color
  rights : Castling
  x : Sq
  y : Sq
  s : Sq
  d : Sq
  a : Piece
  b : Piece
  deriving DecidableEq

namespace Layout

def pos (l : Layout) : Position :=
  ⟨setSq (setSq (bare l.turn l.x l.y).board l.s (some l.a)) l.d (some l.b),
    l.turn,l.rights,none⟩

structure Fits (l : Layout) : Prop where
  order : l.s < l.d
  xy : l.x ≠ l.y
  sx : l.s ≠ l.x
  sy : l.s ≠ l.y
  dx : l.d ≠ l.x
  dy : l.d ≠ l.y
  first : l.a.kind ≠ .king
  second : l.b.kind ≠ .king

variable {l r : Layout}

theorem Fits.king (h : l.Fits) : l.pos.board l.x = some ⟨l.turn,.king⟩ := by
  simp [pos,setSq,bare,h.sx.symm,h.dx.symm]

theorem Fits.other (h : l.Fits) : l.pos.board l.y = some ⟨l.turn.opp,.king⟩ := by
  simp [pos,setSq,bare,h.sy.symm,h.dy.symm,h.xy.symm]

theorem Fits.left (h : l.Fits) : l.pos.board l.s = some l.a := by
  simp [pos,setSq,Fin.ne_of_lt h.order]

theorem right (l : Layout) : l.pos.board l.d = some l.b := setSq_same ..

/-- The four cells account for the full material count. -/
theorem Fits.count (h : l.Fits) : men l.pos.board = 4 := by
  let f := (bare l.turn l.x l.y).board
  have a := cntP_setSq isM f l.s (some l.a)
  have b := cntP_setSq isM (setSq f l.s (some l.a)) l.d (some l.b)
  have s : f l.s = none := by simp [f,bare,h.sx,h.sy]
  have d : setSq f l.s (some l.a) l.d = none := by
    simp [f,bare,h.dx,h.dy,setSq,(Fin.ne_of_lt h.order).symm]
  rw [s] at a
  rw [d] at b
  simp only [← men_eq,isM,Option.isSome_some,Option.isSome_none,
    Bool.toNat_true,Bool.toNat_false] at a b
  have n : men f = 2 := two h.xy
  change men (setSq (setSq f l.s (some l.a)) l.d (some l.b)) = 4
  omega

/-- Non-kings in the decoded board occupy one of the two labelled squares. -/
theorem extra {z : Sq} {p : Piece} (hp : l.pos.board z = some p)
    (nk : p.kind ≠ .king) : z = l.s ∨ z = l.d := by
  by_cases a : z = l.s
  · exact .inl a
  by_cases b : z = l.d
  · exact .inr b
  simp only [pos,setSq_ne _ _ b,setSq_ne _ _ a] at hp
  exact (nk (onlyKings hp)).elim

/-- No two fitting layouts decode to the same reachable position. -/
theorem unique (hl : l.Fits) (hr : r.Fits) (reach : Reachable l.pos)
    (e : l.pos = r.pos) : l = r := by
  have t : l.turn = r.turn := congrArg Position.turn e
  have cr : l.rights = r.rights := congrArg Position.castling e
  have x := hr.king
  have y := hr.other
  rw [← e,← t] at x y
  have inv := (reachable_inv reach).board
  have ex := Three.onlyKing inv hl.king x
  have ey := Three.onlyKing inv hl.other y
  have a := hl.left
  have b := right l
  rw [e] at a b
  have sa := extra a hl.first
  have db := extra b hl.second
  have so := hl.order
  have ro := hr.order
  simp only [Fin.lt_def,Fin.ext_iff] at so ro sa db
  have s : l.s = r.s := by apply Fin.ext; omega
  have d : l.d = r.d := by apply Fin.ext; omega
  rw [s,hr.left] at a
  rw [d,right] at b
  cases l; cases r
  simp only [Layout.mk.injEq] at *
  exact ⟨t,cr,ex.symm,ey.symm,s,d,Option.some.inj a.symm,Option.some.inj b.symm⟩

/-- Removing the two kings leaves two distinct squares in canonical order. -/
private theorem pair {f : Board} (n : men f = 2) :
    ∃ s d : Sq, s < d ∧ ∀ i, (f i).isSome = true ↔ i = s ∨ i = d := by
  let u := allSq.filter (fun i => (f i).isSome)
  have len : u.length = 2 := by
    unfold men cnt at n
    rwa [List.countP_eq_length_filter] at n
  have nd : u.Nodup := List.Pairwise.filter _ allSq_nodup
  have get : ∃ a b, u = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two u len⟩
  obtain ⟨a,b,e⟩ := get
  rw [e] at nd
  have ne : a ≠ b := by simpa using nd
  have mem (i : Sq) : (f i).isSome = true ↔ i = a ∨ i = b := by
    have h : i ∈ u ↔ (f i).isSome = true := by simp [u,mem_allSq]
    rw [← h,e]; simp
  by_cases h : a < b
  · exact ⟨a,b,h,mem⟩
  · exact ⟨b,a,Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun z => ne (Fin.ext z.symm)),
      fun i => (mem i).trans or_comm⟩

/-- Recover the unique layout from a four-man game without a target. -/
theorem recover {u : Position} (hr : Reachable u) (h : Remaining u) :
    ∃ l : Layout, l.Fits ∧ l.pos = u := by
  have inv := reachable_inv hr
  obtain ⟨x,hx⟩ := locate inv.board u.turn
  obtain ⟨y,hy⟩ := locate inv.board u.turn.opp
  have xy : x ≠ y := by
    rintro rfl
    exact opp_ne u.turn (congrArg Piece.color (Option.some.inj (hy.symm.trans hx)))
  let f := setSq (setSq u.board x none) y none
  have n : men f = 2 := by
    have a : men f + 2 = men u.board := eraseKings xy hx hy
    rw [h.1] at a
    omega
  obtain ⟨s,d,sd,mem⟩ := pair n
  have read (i : Sq) (hi : (f i).isSome = true) :
      ∃ a : Piece, u.board i = some a ∧ i ≠ x ∧ i ≠ y ∧ a.kind ≠ .king := by
    have ix : i ≠ x := by intro e; simp [f,setSq,e] at hi
    have iy : i ≠ y := by intro e; simp [f,setSq,e] at hi
    simp only [f,setSq_ne _ _ iy,setSq_ne _ _ ix] at hi
    obtain ⟨⟨c,k⟩,pc⟩ := Option.isSome_iff_exists.mp hi
    refine ⟨_,pc,ix,iy,?_⟩
    change k ≠ .king
    rintro rfl
    rcases Three.other c u.turn with rfl|rfl
    · exact ix (Three.onlyKing inv.board hx pc)
    · exact iy (Three.onlyKing inv.board hy pc)
  obtain ⟨a,ha,sx,sy,ak⟩ := read s ((mem s).mpr (.inl rfl))
  obtain ⟨b,hb,dx,dy,bk⟩ := read d ((mem d).mpr (.inr rfl))
  let l : Layout := ⟨u.turn,u.castling,x,y,s,d,a,b⟩
  have good : l.Fits := ⟨sd,xy,sx,sy,dx,dy,ak,bk⟩
  have board : l.pos.board = u.board := by
    funext i
    by_cases p : i = s
    · rw [p,ha]; exact good.left
    by_cases q : i = d
    · rw [q,hb]; exact right l
    by_cases w : i = x
    · rw [w,hx]; exact good.king
    by_cases z : i = y
    · rw [z,hy]; exact good.other
    have empty : f i = none := by
      have bad := mem i
      simp [p,q] at bad
      exact bad
    simp [f,setSq,w,z] at empty
    simp [l,pos,setSq,bare,w,z,p,q,empty]
  refine ⟨l,good,?_⟩
  change Position.mk l.pos.board u.turn u.castling none = _
  rw [board,← h.2]

/-- Turn, rights and the two non-kings fix a row of 4,096 king pairs. -/
structure Row where
  turn : Color
  rights : Castling
  s : Sq
  d : Sq
  a : Piece
  b : Piece
  deriving DecidableEq

def row (l : Layout) : Row := ⟨l.turn,l.rights,l.s,l.d,l.a,l.b⟩

def Row.fill (r : Row) (x y : Sq) : Layout :=
  ⟨r.turn,r.rights,x,y,r.s,r.d,r.a,r.b⟩

def Row.entries (r : Row) (mask : Nat) : List Layout :=
  (Three.row false mask).map fun k => r.fill k.1 k.2.1

theorem Row.mem {r : Row} {mask : Nat} :
    l ∈ r.entries mask ↔ l.row = r ∧ Three.Has mask l.x l.y := by
  constructor
  · intro h
    obtain ⟨⟨x,y,t⟩,g,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,(Three.row_mem.mp g).2⟩
  · rintro ⟨rfl,h⟩
    exact List.mem_map.mpr ⟨(l.x,l.y,false),Three.row_mem.mpr ⟨rfl,h⟩,rfl⟩

theorem Row.distinct (r : Row) (mask : Nat) : (r.entries mask).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (Three.row_distinct ..)
  rintro ⟨x,y,t⟩ ⟨w,b,u⟩ h g ne eq
  have a := (Three.row_mem.mp h).1
  have z := (Three.row_mem.mp g).1
  apply ne
  exact Prod.ext (congrArg Layout.x eq)
    (Prod.ext (congrArg Layout.y eq) (a.trans z.symm))

/-- Count the set bits once per row. Completeness includes any omitted rows. -/
theorem countRows (rs : List Row) (mask : Row → Nat) (rights n : Nat)
    (nd : rs.Nodup)
    (spec : ∀ l : Layout, (l.row ∈ rs ∧ Three.Has (mask l.row) l.x l.y) ↔
      l.Fits ∧ Reachable l.pos ∧ rightsCount l.rights = rights)
    (pop : (rs.map fun r => Three.pop 12 (mask r)).sum = n) :
    SplitCount.Exact (fun p => Reachable p ∧ Remaining p ∧ rightsCount p.castling = rights) n := by
  let xs := rs.flatMap fun r => r.entries (mask r)
  have length : xs.length = n := by
    simp only [xs,List.length_flatMap,Row.entries,List.length_map,Three.row_size]
    exact pop
  have distinct : xs.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun r _ => Row.distinct r _,?_⟩
    apply List.Pairwise.imp _ nd
    rintro a b ne l ha _ hb rfl
    exact ne ((Row.mem.mp ha).1.symm.trans (Row.mem.mp hb).1)
  have mem (l : Layout) : l ∈ xs ↔ l.Fits ∧ Reachable l.pos ∧ rightsCount l.rights = rights := by
    rw [← spec]
    simp only [xs,List.mem_flatMap,Row.mem]
    constructor
    · rintro ⟨_,h,rfl,b⟩; exact ⟨h,b⟩
    · exact fun h => ⟨_,h.1,rfl,h.2⟩
  refine enumerate length distinct (fun l => ⟨l.val.pos,?_⟩) ?_ ?_
  · obtain ⟨fits,reach,count⟩ := (mem _).mp l.property
    exact ⟨reach,⟨fits.count,rfl⟩,count⟩
  · intro a b e
    have x := (mem _).mp a.property
    have y := (mem _).mp b.property
    exact Subtype.ext (unique x.1 y.1 x.2.1 (congrArg Subtype.val e))
  · rintro ⟨p,hr,h,nr⟩
    obtain ⟨l,hf,rfl⟩ := recover hr h
    exact ⟨⟨l,(mem _).mpr ⟨hf,hr,nr⟩⟩,rfl⟩

end Layout
end Chess.Few.Four
