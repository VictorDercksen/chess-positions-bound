import ChessBound.Few.Four.Grid.Final
import ChessBound.Few.Four.Grid.Source
import ChessBound.Few.Four.Corner

/-! Every reachable decoded board has a predecessor of one of the forms listed here. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three

variable {D E R : List Man} {w b w' b' : Sq} {c t : Color} {m : Man} {f g : Board}

def Prev (E : List Man) (w b : Sq) (c : Color) : Prop := ∃ r e, Reachable ⟨brd E w b,c,r,e⟩

/-- Recognise a board from the contents of the named squares. -/
theorem recognise (nd : (sqs E).Nodup) (nk : ∀ m ∈ E, m.k ≠ .king)
    (men : ∀ m ∈ E, ∃ s : Sq, s.val = m.s ∧ f s = some m.p)
    (hw : f w = some ⟨.white,.king⟩) (hb : f b = some ⟨.black,.king⟩)
    (rest : ∀ i : Sq, f i ≠ none → i.val ∈ sqs E ∨ i = w ∨ i = b) (sep : far w b = true) :
    WF E ∧ Fit E w b ∧ f = brd E w b := by
  have h : WF E := ⟨fun m hm => by obtain ⟨s,e,_⟩ := men m hm; omega,nd,nk⟩
  have off {x : Sq} {c : Color} (hx : f x = some ⟨c,.king⟩) : ∀ m ∈ E, m.s ≠ x.val := by
    intro m hm e
    obtain ⟨s,e',hs⟩ := men m hm
    have : s = x := Fin.ext (e'.trans e)
    rw [this,hx] at hs
    exact nk m hm (congrArg Piece.kind (Option.some.inj hs)).symm
  have ft : Fit E w b := ⟨sep,off hw,off hb⟩
  refine ⟨h,ft,?_⟩
  funext i
  by_cases q : ∃ m ∈ E, m.s = i.val
  · obtain ⟨m,hm,e⟩ := q
    obtain ⟨s,e',hs⟩ := men m hm
    have : s = i := Fin.ext (e'.trans e)
    rw [← this,hs,brd_man h hm e'.symm]
  by_cases iw : i = w
  · rw [iw,hw,ft.white]
  by_cases ib : i = b
  · rw [ib,hb,ft.black]
  have e : f i = none := by
    apply Classical.byContradiction
    intro n
    rcases rest i n with a|a|a
    · exact q (List.mem_map.mp a)
    · exact iw a
    · exact ib a
  rw [e,brd_off (fun m hm e => q ⟨m,hm,e⟩),ite_eq_right iw,ite_eq_right ib]

/-- Each man together with the others. -/
def picks : List Man → List (Man × List Man)
  | [] => []
  | a :: L => (a,L) :: (picks L).map fun q => (q.1,a :: q.2)

theorem picks_perm {m : Man} {R : List Man} : ∀ {D : List Man}, (m,R) ∈ picks D → D.Perm (m :: R)
  | [], h => by cases h
  | a :: L, h => by
    rcases List.mem_cons.mp h with h|h
    · cases h; exact .refl _
    · obtain ⟨⟨n,S⟩,hq,e⟩ := List.mem_map.mp h
      cases e
      exact ((picks_perm hq).cons a).trans (.swap ..)

theorem mem_picks {m : Man} : ∀ {D : List Man}, m ∈ D → ∃ R, (m,R) ∈ picks D
  | a :: L, h => by
    rcases List.mem_cons.mp h with h|h
    · subst h; exact ⟨L,List.mem_cons_self⟩
    · obtain ⟨R,hR⟩ := mem_picks h
      exact ⟨a :: R,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hR,rfl⟩)⟩

/-- The king of the other colour, in any reachable board. -/
theorem sep_of (safe : kingSafe f t = true) (hw : f w = some ⟨.white,.king⟩)
    (hb : f b = some ⟨.black,.king⟩) : far w b = true := by
  cases t with
  | black => exact separate (c := .white) safe hb hw
  | white =>
    have h := separate (c := .black) safe hw hb
    simp [far] at *; omega

/-- Undo a move of a man other than a king. -/
theorem unman {x y : Sq} {kk k : Kind} {V : Option Kind} (h : WF D) (ft : Fit D w b)
    (eq : brd D w b = mv f x y ⟨t.opp,k⟩) (xy : x ≠ y) (nk : k ≠ .king) (nkk : kk ≠ .king)
    (nV : V ≠ some .king) (hx : f x = some ⟨t.opp,kk⟩) (hy : f y = V.map fun k => ⟨t,k⟩) :
    ∃ R, ((⟨t.opp,k,y.val⟩ : Man),R) ∈ picks D ∧
      WF (withCap t V y.val (⟨t.opp,kk,x.val⟩ :: R)) ∧
      Fit (withCap t V y.val (⟨t.opp,kk,x.val⟩ :: R)) w b ∧
      f = brd (withCap t V y.val (⟨t.opp,kk,x.val⟩ :: R)) w b := by
  have gy : brd D w b y = some ⟨t.opp,k⟩ := by rw [eq,mv_dst]
  have gx : brd D w b x = none := by rw [eq,mv_src _ _ xy]
  have old {i : Sq} (a : i ≠ x) (e : i ≠ y) : f i = brd D w b i := by rw [eq,mv_ne _ _ a e]
  have hm : (⟨t.opp,k,y.val⟩ : Man) ∈ D := by
    rcases brd_some h gy with ⟨⟨a,e,s⟩,hm,p,q⟩|⟨_,q⟩|⟨_,q⟩
    · cases q; simp only at p; subst p; exact hm
    · exact (nk (congrArg Piece.kind q)).elim
    · exact (nk (congrArg Piece.kind q)).elim
  obtain ⟨R,hR⟩ := mem_picks hm
  have pm := picks_perm hR
  have h1 := h.perm pm
  have wy : w ≠ y := by rintro rfl; rw [ft.white] at gy; exact nk (congrArg Piece.kind (Option.some.inj gy)).symm
  have by' : b ≠ y := by rintro rfl; rw [ft.black] at gy; exact nk (congrArg Piece.kind (Option.some.inj gy)).symm
  have wx : w ≠ x := by rintro rfl; rw [ft.white] at gx; cases gx
  have bx : b ≠ x := by rintro rfl; rw [ft.black] at gx; cases gx
  have hw : f w = some ⟨.white,.king⟩ := (old wx wy).trans ft.white
  have hb : f b = some ⟨.black,.king⟩ := (old bx by').trans ft.black
  have xR : x.val ∉ sqs R := by
    intro q
    exact ((brd_none h).mp gx).1 ((pm.map Man.s).mem_iff.mpr (List.mem_cons_of_mem _ q))
  have yR : y.val ∉ sqs R := (List.nodup_cons.mp h1.nd).1
  have nd : (sqs (⟨t.opp,kk,x.val⟩ :: R)).Nodup := List.nodup_cons.mpr ⟨xR,(List.nodup_cons.mp h1.nd).2⟩
  have inR {n : Man} (hn : n ∈ R) : ∃ s : Sq, s.val = n.s ∧ f s = some n.p := by
    have nD := pm.mem_iff.mpr (List.mem_cons_of_mem _ hn)
    refine ⟨⟨n.s,h.lt n nD⟩,rfl,?_⟩
    rw [old,brd_man h nD rfl]
    · rintro rfl; exact xR (List.mem_map.mpr ⟨n,hn,rfl⟩)
    · rintro rfl; exact yR (List.mem_map.mpr ⟨n,hn,rfl⟩)
  have rest (i : Sq) (ix : i ≠ x) (iy : i ≠ y) (n : f i ≠ none) : i.val ∈ sqs R ∨ i = w ∨ i = b := by
    rw [old ix iy] at n
    by_cases a : i = w
    · exact .inr (.inl a)
    by_cases e : i = b
    · exact .inr (.inr e)
    have q : i.val ∈ sqs D := Classical.byContradiction fun q => n ((brd_none h).mpr ⟨q,a,e⟩)
    rcases List.mem_cons.mp ((pm.map Man.s).mem_iff.mp q) with q|q
    · exact (iy (Fin.ext q)).elim
    · exact .inl q
  refine ⟨R,hR,recognise ?_ ?_ ?_ hw hb ?_ ft.sep⟩
  · cases V with
    | none => exact nd
    | some v =>
      refine List.nodup_cons.mpr ⟨?_,nd⟩
      intro q
      rcases List.mem_cons.mp q with q|q
      · exact xy (Fin.ext q.symm)
      · exact yR q
  · have a : ∀ n ∈ (⟨t.opp,kk,x.val⟩ :: R : List Man), n.k ≠ .king := by
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact nkk
      · exact h1.nk n (List.mem_cons_of_mem _ hn)
    cases V with
    | none => exact a
    | some v =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact fun e => nV (congrArg some e)
      · exact a n hn
  · have a : ∀ n ∈ (⟨t.opp,kk,x.val⟩ :: R : List Man), ∃ s : Sq, s.val = n.s ∧ f s = some n.p := by
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact ⟨x,rfl,hx⟩
      · exact inR hn
    cases V with
    | none => exact a
    | some v =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact ⟨y,rfl,hy⟩
      · exact a n hn
  · intro i n
    by_cases ix : i = x
    · subst ix
      left
      cases V <;> simp [withCap,sqs]
    by_cases iy : i = y
    · subst iy
      cases V with
      | none => exact (n hy).elim
      | some v => left; simp [withCap,sqs]
    rcases rest i ix iy n with q|q
    · left
      cases V with
      | none => exact List.mem_cons_of_mem _ q
      | some v => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)
    · exact .inr q

/-- Put the king of one colour elsewhere. -/
def putK (t : Bool) (z w b : Sq) : Sq × Sq := if t then (z,b) else (w,z)

theorem king_at (t : Bool) (z w b : Sq) : at' t (putK t z w b).1 (putK t z w b).2 = z ∧
    at' (!t) (putK t z w b).1 (putK t z w b).2 = at' (!t) w b := by cases t <;> exact ⟨rfl,rfl⟩

theorem same_kings {t : Bool} {z : Sq} {i : Sq} (h1 : i ≠ at' t w b) (h2 : i ≠ z) :
    brd D (putK t z w b).1 (putK t z w b).2 i = brd D w b i := by
  cases t
  · exact brd_kings (.inr rfl) (.inl ⟨h2,h1⟩)
  · exact brd_kings (.inl ⟨h2,h1⟩) (.inr rfl)

/-- Undo a king step. -/
theorem unking {z : Sq} {V : Option Kind} (h : WF D) (ft : Fit D w b)
    (eq : brd D w b = mv f z (at' (isW c) w b) ⟨c,.king⟩) (zy : z ≠ at' (isW c) w b)
    (nV : V ≠ some .king) (hz : f z = some ⟨c,.king⟩)
    (hy : f (at' (isW c) w b) = V.map fun k => ⟨c.opp,k⟩) (safe : kingSafe f c.opp = true) :
    WF (withCap c.opp V (at' (isW c) w b).val D) ∧
      Fit (withCap c.opp V (at' (isW c) w b).val D) (putK (isW c) z w b).1 (putK (isW c) z w b).2 ∧
      f = brd (withCap c.opp V (at' (isW c) w b).val D) (putK (isW c) z w b).1 (putK (isW c) z w b).2 := by
  generalize ey : at' (isW c) w b = y at *
  have gz : brd D w b z = none := by rw [eq,mv_src _ _ zy]
  have old {i : Sq} (a : i ≠ z) (e : i ≠ y) : f i = brd D w b i := by rw [eq,mv_ne _ _ a e]
  have oth := ft.king c.opp
  have eo : at' (isW c.opp) w b = at' (!isW c) w b := by cases c <;> rfl
  rw [eo] at oth
  have oy : at' (!isW c) w b ≠ y := by
    rw [← ey]; cases c
    · exact ft.wb.symm
    · exact ft.wb
  have oz : at' (!isW c) w b ≠ z := by intro e; rw [e,gz] at oth; cases oth
  have ho := (old oz oy).trans oth
  have hw : f (putK (isW c) z w b).1 = some ⟨.white,.king⟩ := by cases c; exact hz; exact ho
  have hb : f (putK (isW c) z w b).2 = some ⟨.black,.king⟩ := by cases c; exact ho; exact hz
  have yD : y.val ∉ sqs D := by
    intro q
    obtain ⟨n,hn,e⟩ := List.mem_map.mp q
    rw [← ey] at e
    cases c
    · exact ft.fw n hn e
    · exact ft.fb n hn e
  have h' := h.cap (t := c.opp) (V := V) y.isLt yD nV
  refine ⟨h',(recognise h'.nd h'.nk ?_ hw hb ?_ (sep_of safe hw hb)).2⟩
  · have a : ∀ n ∈ D, ∃ s : Sq, s.val = n.s ∧ f s = some n.p := by
      intro n hn
      refine ⟨⟨n.s,h.lt n hn⟩,rfl,?_⟩
      rw [old,brd_man h hn rfl]
      · intro e
        exact ((brd_none h).mp gz).1 (List.mem_map.mpr ⟨n,hn,congrArg Fin.val e⟩)
      · intro e
        exact yD (List.mem_map.mpr ⟨n,hn,congrArg Fin.val e⟩)
    cases V with
    | none => exact a
    | some v =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact ⟨y,rfl,hy⟩
      · exact a n hn
  · intro i n
    by_cases iz : i = z
    · right; rw [iz]; cases c
      · exact .inl rfl
      · exact .inr rfl
    by_cases iy : i = y
    · subst iy
      cases V with
      | none => exact (n hy).elim
      | some v => left; simp [withCap,sqs]
    have n' := n
    rw [old iz iy] at n
    by_cases q : i.val ∈ sqs D
    · left
      cases V with
      | none => exact q
      | some v => exact List.mem_cons_of_mem _ q
    · right
      have k : i = w ∨ i = b := by
        by_cases a : i = w
        · exact .inl a
        by_cases e : i = b
        · exact .inr e
        exact (n ((brd_none h).mpr ⟨q,a,e⟩)).elim
      cases c <;> simp only [at',isW,ite_true,Bool.false_eq_true,ite_false] at ey
      · rcases k with k|k
        · exact (iy (k.trans ey)).elim
        · exact .inr k
      · rcases k with k|k
        · exact .inl k
        · exact (iy (k.trans ey)).elim

/-! ## Possible sources -/

def inside (x : Nat) : Bool := Nat.ble 8 x && Nat.ble (Nat.add x 1) 56

def pushes (c : Color) (y : Nat) : List Nat :=
  match c with
  | .white => cond (inside (Nat.sub y 8)) [Nat.sub y 8] []
  | .black => cond (inside (Nat.add y 8)) [Nat.add y 8] []

def doubles (c : Color) (y : Nat) : List Nat :=
  match c with
  | .white => cond (Nat.beq (Nat.div y 8) 3) [Nat.sub y 16] []
  | .black => cond (Nat.beq (Nat.div y 8) 4) [Nat.add y 16] []

noncomputable def diags (c : Color) (y : Nat) : List Nat := (hits c.opp .pawn y).filter inside

/-- Square of the pawn taken en passant on y, and the home square it came from. -/
def passed (c : Color) (y : Nat) : Nat × Nat :=
  match c with
  | .white => (Nat.sub y 8,Nat.add y 8)
  | .black => (Nat.add y 8,Nat.sub y 8)

def isP : Kind → Bool
  | .pawn => true
  | _ => false

theorem isP_iff {k : Kind} : isP k = true ↔ k = .pawn := by cases k <;> decide

/-- Source square, earlier kind and a code: 0 any move of a piece, 1 a push, 2 a double
step, 3 a capture by a pawn. -/
noncomputable def origins (c : Color) (k : Kind) (y : Nat) : List (Nat × Kind × Nat) :=
  cond (isP k) [] ((hits c k y).map fun x => (x,k,0)) ++
  (cond (isP k) ((doubles c y).map fun x => (x,.pawn,2)) [] ++
    cond (isP k || Nat.beq (Nat.div y 8) (lastRank c))
      ((pushes c y).map (fun x => (x,.pawn,1)) ++ (diags c y).map fun x => (x,.pawn,3)) [])

theorem pushes_ok : ∀ c ∈ [Color.white,.black], ∀ x y : Sq, shift x (0,fwd c) = some y →
    1 ≤ rank x ∧ rank x ≤ 6 → x.val ∈ pushes c y.val ∧ btw x.val y.val = [] := by decide +kernel

theorem doubles_ok' : ∀ c ∈ [Color.white,.black], ∀ x y : Sq,
    shift x (0,2*fwd c) = some y → rank x = pawnRank c → x.val ∈ doubles c y.val ∧
    (shift x (0,fwd c)).all (fun mid => btw x.val y.val == [mid.val]) = true := by decide +kernel

theorem doubles_ok {x y mid : Sq} (h2 : shift x (0,2*fwd c) = some y) (hr : rank x = pawnRank c)
    (h1 : shift x (0,fwd c) = some mid) : x.val ∈ doubles c y.val ∧ btw x.val y.val = [mid.val] := by
  have h := doubles_ok' c (by cases c <;> decide) x y h2 hr
  rw [h1] at h
  exact ⟨h.1,by simpa using h.2⟩

theorem diags_ok : ∀ c ∈ [Color.white,.black], ∀ x y : Sq,
    (shift x (1,fwd c) = some y ∨ shift x (-1,fwd c) = some y) →
    1 ≤ rank x ∧ rank x ≤ 6 → x.val ∈ diags c y.val ∧ btw x.val y.val = [] := by decide +kernel

theorem passed_ok : ∀ c ∈ [Color.white,.black], ∀ y home : Sq,
    shift home (0,fwd c.opp) = some y → rank home = pawnRank c.opp →
    home.val = (passed c y.val).2 ∧ (shift home (0,2*fwd c.opp)).all (fun cap => cap.val == (passed c y.val).1) = true ∧
      Nat.beq (Nat.div y.val 8) (cond (isW c) 5 2) = true := by decide +kernel

theorem beside_ok : ∀ y s : Sq, ((s.val = y.val+1 ∨ y.val = s.val+1) ∧ s.val/8 = y.val/8) →
    shift y (1,0) = some s ∨ shift y (-1,0) = some s := by decide +kernel

theorem castle_ok : ∀ c ∈ [Color.white,.black], ∀ q ∈ castles c,
    homeK c ≠ q.1 ∧ q.2.2 ≠ homeK c ∧ q.2.2 ≠ q.1 ∧ q.2.1 ≠ homeK c ∧ q.2.1 ≠ q.1 ∧ q.2.1 ≠ q.2.2 := by decide

end Chess.Few.Four.Grid
