import ChessBound.Few.Four.Grid.Place

/-! Single legal moves between decoded boards, with no en passant target. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {D R : List Man} {w b i x y z v : Sq} {c t : Color} {m : Man} {r : Castling}

theorem brd_cons : brd (m :: D) w b i = if m.s = i.val then some m.p else brd D w b i := by
  unfold brd
  rw [List.find?_cons]
  by_cases h : m.s = i.val
  · simp [h]
  · rw [beq_eq_false_iff_ne.mpr h,ite_eq_right h]

/-- Moving a king changes the decoded board only on the two squares concerned. -/
theorem brd_kings {w' b' : Sq} (hw : i ≠ w ∧ i ≠ w' ∨ w = w') (hb : i ≠ b ∧ i ≠ b' ∨ b = b') :
    brd D w b i = brd D w' b' i := by
  unfold brd
  split
  · rfl
  rcases hw with ⟨h1,h2⟩|rfl <;> rcases hb with ⟨h3,h4⟩|rfl <;> simp [*]

/-- The home squares on which a move would change the castling rights. -/
def touch (r : Castling) : List Nat :=
  cond r.wk [4,7] [] ++ (cond r.wq [4,0] [] ++ (cond r.bk [60,63] [] ++ cond r.bq [60,56] []))

theorem keep_rights {m : Move} (h : m.src.val ∉ touch r ∧ m.dst.val ∉ touch r) :
    newCastling r m = r := by
  obtain ⟨a,b,c,d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [touch,newCastling] at h ⊢ <;> omega

theorem touch_lt (r : Castling) : ∀ n ∈ touch r, n < 64 := by
  obtain ⟨a,b,c,d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Surviving rights were there before, and the move did not touch their squares. -/
theorem touch_new {r : Castling} {m : Move} {n : Nat} (h : n ∈ touch (newCastling r m)) :
    n ∈ touch r ∧ m.src.val ≠ n ∧ m.dst.val ≠ n := by
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨s,t,p⟩ := m
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [touch,newCastling,Bool.true_and,Bool.false_and,Bool.cond_false,List.nil_append,
      List.append_nil,List.mem_append,List.not_mem_nil,false_implies] <;> intro h
  all_goals
    have g : ∀ (b : Bool) (l : List Nat), n ∈ cond b l [] → b = true ∧ n ∈ l := by
      intro b l h; cases b
      · cases h
      · exact ⟨rfl,h⟩
    simp only [Bool.cond_true]
    (repeat' rcases h with h|h) <;> have h' := g _ _ h <;>
      simp at h' ⊢ <;> omega

/-- Keep the king of colour c off the listed squares. -/
noncomputable def offT (T : List Nat) (c : Color) (m : Nat) : Nat :=
  match T with
  | [] => m
  | T => force m fun m => force (cup (line (isW c)) T) fun x => less m x

noncomputable def off (r : Castling) (c : Color) (m : Nat) : Nat := offT (touch r) c m

theorem has_offT {T : List Nat} (h : ∀ n ∈ T, n < 64) {m : Nat} :
    Has (offT T c m) w b ↔ Has m w b ∧ (at' (isW c) w b).val ∉ T := by
  unfold offT
  split
  · simp
  · rw [force_eq,force_eq,has_less,has_lines h]

theorem has_off {m : Nat} : Has (off r c m) w b ↔ Has m w b ∧ (at' (isW c) w b).val ∉ touch r :=
  has_offT (touch_lt r)

theorem reach_step {B B' : Board} {m : Move} (hr : Reachable ⟨B,c,r,none⟩)
    (pl : pseudoLegal ⟨B,c,r,none⟩ m = true) (eq : moveBoard ⟨B,c,r,none⟩ m = B')
    (safe : kingSafe B' c = true) (hc : newCastling r m = r)
    (he : newEp ⟨B,c,r,none⟩ m = none) : Reachable ⟨B',c.opp,r,none⟩ := by
  have hl : legal ⟨B,c,r,none⟩ m = true := by rw [legal,pl,eq,safe]; rfl
  have h := Reachable.step hr hl
  have e : apply ⟨B,c,r,none⟩ m = ⟨B',c.opp,r,none⟩ := by rw [apply,eq,hc,he]
  rwa [e] at h

/-- A king step, possibly taking a man. -/
theorem king_step {B B' : Board} (hr : Reachable ⟨B,c,r,none⟩) (hs : B z = some ⟨c,.king⟩)
    (hd : ∀ p, B v = some p → p.color = c.opp) (st : step z v = true)
    (eq : mv B z v ⟨c,.king⟩ = B') (safe : kingSafe B' c = true)
    (ht : z.val ∉ touch r ∧ v.val ∉ touch r) : Reachable ⟨B',c.opp,r,none⟩ := by
  refine reach_step (m := ⟨z,v,none⟩) hr ?_ ?_ safe (keep_rights ht) ?_
  · have own : ((B v).any fun q => q.color == c) = false := by
      cases e : B v with
      | none => rfl
      | some p => simp [hd p e,opp_ne]
    simp only [pseudoLegal,hs,own,(step_iff _ _).mp st]
    simp
  · rw [← eq]
    exact moveBoard_plain hs rfl (by decide) (by intro _; simp [step,far] at st; simp only; omega)
  · simp [newEp,hs]

/-- The preceding board of a king move: possibly one more man, on the destination. -/
def withCap (c : Color) (V : Option Kind) (y : Nat) (D : List Man) : List Man :=
  match V with
  | none => D
  | some k => ⟨c,k,y⟩ :: D

theorem WF.cap (h : WF D) {V : Option Kind} {y : Nat} (hy : y < 64) (ny : y ∉ sqs D)
    (nk : V ≠ some .king) : WF (withCap t V y D) := by
  cases V with
  | none => exact h
  | some k =>
    refine ⟨?_,?_,?_⟩
    · intro m hm; rcases List.mem_cons.mp hm with rfl|hm
      · exact hy
      · exact h.lt m hm
    · exact List.nodup_cons.mpr ⟨ny,h.nd⟩
    · intro m hm; rcases List.mem_cons.mp hm with rfl|hm
      · exact fun e => nk (congrArg some e)
      · exact h.nk m hm

theorem cap_brd {V : Option Kind} {y : Sq} (ne : i ≠ y) :
    brd (withCap t V y.val D) w b i = brd D w b i := by
  cases V with
  | none => rfl
  | some k => rw [withCap,brd_cons,ite_eq_right (fun e => ne (Fin.ext e.symm))]

theorem Fit.uncap {V : Option Kind} {y : Nat} (f : Fit (withCap t V y D) w b) : Fit D w b := by
  cases V with
  | none => exact f
  | some k => exact ⟨f.sep,fun m hm => f.fw m (List.mem_cons_of_mem _ hm),
      fun m hm => f.fb m (List.mem_cons_of_mem _ hm)⟩

theorem white_move {V : Option Kind} (f : Fit D w b) (g : Fit (withCap .black V w.val D) z b)
    (hr : Reachable ⟨brd (withCap .black V w.val D) z b,.white,r,none⟩) (st : step z w = true)
    (safe : kingSafe (brd D w b) .white = true) (ht : z.val ∉ touch r ∧ w.val ∉ touch r) :
    Reachable ⟨brd D w b,.black,r,none⟩ := by
  have zw : z ≠ w := by simp [step] at st; exact st.1
  refine king_step hr g.white ?_ st ?_ safe ht
  · intro p e
    cases V with
    | none => rw [withCap,brd_off f.fw,ite_eq_right zw.symm,ite_eq_right f.wb] at e; cases e
    | some k => rw [withCap,brd_cons,ite_eq_left rfl] at e; cases e; rfl
  · funext i
    by_cases a : i = w
    · subst a; rw [mv_dst,f.white]
    by_cases e : i = z
    · subst e
      rw [mv_src _ _ zw,brd_off g.uncap.fw,ite_eq_right zw,ite_eq_right g.wb]
    rw [mv_ne _ _ e a,cap_brd a]
    exact brd_kings (.inl ⟨e,a⟩) (.inr rfl)

theorem black_move {V : Option Kind} (f : Fit D w b) (g : Fit (withCap .white V b.val D) w z)
    (hr : Reachable ⟨brd (withCap .white V b.val D) w z,.black,r,none⟩) (st : step z b = true)
    (safe : kingSafe (brd D w b) .black = true) (ht : z.val ∉ touch r ∧ b.val ∉ touch r) :
    Reachable ⟨brd D w b,.white,r,none⟩ := by
  have zb : z ≠ b := by simp [step] at st; exact st.1
  refine king_step hr g.black ?_ st ?_ safe ht
  · intro p e
    cases V with
    | none => rw [withCap,brd_off f.fb,ite_eq_right f.wb.symm,ite_eq_right zb.symm] at e; cases e
    | some k => rw [withCap,brd_cons,ite_eq_left rfl] at e; cases e; rfl
  · funext i
    by_cases a : i = b
    · subst a; rw [mv_dst,f.black]
    by_cases e : i = z
    · subst e
      rw [mv_src _ _ zb,brd_off g.uncap.fb,ite_eq_right g.wb.symm,ite_eq_right zb]
    rw [mv_ne _ _ e a,cap_brd a]
    exact brd_kings (.inr rfl) (.inl ⟨e,a⟩)

/-! ## The other men -/

def pushN (c : Color) (x y : Nat) : Bool :=
  match c with
  | .white => Nat.beq y (Nat.add x 8)
  | .black => Nat.beq x (Nat.add y 8)

def doubleN (c : Color) (x y : Nat) : Bool :=
  match c with
  | .white => Nat.beq y (Nat.add x 16) && Nat.beq (Nat.div x 8) 1
  | .black => Nat.beq x (Nat.add y 16) && Nat.beq (Nat.div x 8) 6

/-- An enemy pawn beside y, so that a double step would leave a target. -/
def beside (c : Color) (y : Nat) (R : List Man) : Bool :=
  R.any fun n => same n.c c.opp && n.k == .pawn && ((Nat.beq n.s (Nat.add y 1) || Nat.beq y (Nat.add n.s 1)) &&
    Nat.beq (Nat.div n.s 8) (Nat.div y 8))

/-- The geometry of an arrival from x on y, with kind kk before and k after the move. -/
noncomputable def arrive (c : Color) (kk k : Kind) (x y : Nat) (V : Option Kind) (R : List Man) : Bool :=
  match kk with
  | .pawn => cond (Nat.beq (Nat.div y 8) (lastRank c)) (isPromo (some k)) (k == .pawn) &&
      match V with
      | none => pushN c x y || (doubleN c x y && !beside c y R)
      | some _ => (hits c .pawn x).contains y
  | .king => false
  | _ => kk == k && (hits c k y).contains x

theorem push_ok : ∀ c ∈ [Color.white,.black], ∀ x y : Sq, pushN c x.val y.val = true →
    shift x (0,fwd c) = some y ∧ file x = file y ∧ shift x (0,2*fwd c) ≠ some y := by decide +kernel

theorem double_ok : ∀ c ∈ [Color.white,.black], ∀ x y : Sq, doubleN c x.val y.val = true →
    rank x = pawnRank c ∧ shift x (0,2*fwd c) = some y ∧ file x = file y ∧
    ((shift x (0,fwd c)).any fun s => (btw x.val y.val).contains s.val) = true ∧
    ∀ d ∈ [((1:Int),(0:Int)),(-1,0)], (shift y d).all (fun s => (s.val == y.val+1 || y.val == s.val+1) && s.val/8 == y.val/8) = true := by
  decide +kernel

theorem capture_ok : ∀ c ∈ [Color.white,.black], ∀ x y : Sq,
    check (fun _ => none) c .pawn y x = true →
    (shift x (1,fwd c) = some y ∨ shift x (-1,fwd c) = some y) ∧
      shift x (0,2*fwd c) ≠ some y := by decide +kernel

theorem man_step {V : Option Kind} {kk k : Kind} (hxy : x ≠ y) (h : WF (⟨c,k,y.val⟩ :: R))
    (h' : WF (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)))
    (f : Fit (⟨c,k,y.val⟩ :: R) w b) (g : Fit (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b)
    (hr : Reachable ⟨brd (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b,c,r,none⟩)
    (geo : arrive c kk k x.val y.val V R = true)
    (clear : ∀ i : Sq, i.val ∈ btw x.val y.val → i.val ∉ sqs R ∧ i ≠ w ∧ i ≠ b)
    (safe : kingSafe (brd (⟨c,k,y.val⟩ :: R) w b) c = true)
    (ht : x.val ∉ touch r ∧ y.val ∉ touch r) :
    Reachable ⟨brd (⟨c,k,y.val⟩ :: R) w b,c.opp,r,none⟩ := by
  have mc : c ∈ [Color.white,.black] := by cases c <;> decide
  have hs : brd (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b x = some ⟨c,kk⟩ := by
    rw [cap_brd hxy,brd_cons,ite_eq_left rfl]; rfl
  have hy : brd (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b y = V.map fun k => ⟨c.opp,k⟩ := by
    cases V with
    | none =>
      apply (brd_none h').mpr
      refine ⟨?_,fun e => f.fw _ List.mem_cons_self (congrArg Fin.val e),fun e => f.fb _ List.mem_cons_self (congrArg Fin.val e)⟩
      intro q
      rcases List.mem_cons.mp q with e|e
      · exact hxy (Fin.ext e.symm)
      · exact (List.nodup_cons.mp h.nd).1 e
    | some q => rw [withCap,brd_cons,ite_eq_left rfl]; rfl
  have empty : ∀ i : Sq, i.val ∈ btw x.val y.val →
      brd (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b i = none := by
    intro i hi
    have e := off_ends hi
    obtain ⟨a,d,z⟩ := clear i hi
    rw [cap_brd e.2,brd_cons,ite_eq_right (fun q => e.1 (Fin.ext q.symm)),
      brd_off (fun m hm q => a (List.mem_map.mpr ⟨m,hm,q⟩)),ite_eq_right d,ite_eq_right z]
  have eq : mv (brd (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b) x y ⟨c,k⟩ =
      brd (⟨c,k,y.val⟩ :: R) w b := by
    funext i
    rw [brd_cons]
    by_cases a : i = y
    · subst a; rw [mv_dst,ite_eq_left rfl]; rfl
    rw [ite_eq_right (fun q => a (Fin.ext q.symm))]
    by_cases e : i = x
    · subst e
      rw [mv_src _ _ hxy]
      refine ((brd_none ⟨fun m hm => h.lt m (by simp [hm]),(List.nodup_cons.mp h.nd).2,
        fun m hm => h.nk m (by simp [hm])⟩).mpr ?_).symm
      have u := g.uncap
      have nd : (sqs (⟨c,kk,i.val⟩ :: R)).Nodup := by
        cases V with
        | none => exact h'.nd
        | some _ => exact (List.nodup_cons.mp h'.nd).2
      exact ⟨(List.nodup_cons.mp nd).1,fun q => u.fw _ List.mem_cons_self (congrArg Fin.val q),
        fun q => u.fb _ List.mem_cons_self (congrArg Fin.val q)⟩
    · rw [mv_ne _ _ e a,cap_brd a,brd_cons,ite_eq_right (fun q => e (Fin.ext q.symm))]
  have own : ((brd (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b y).any fun q => q.color == c) = false := by
    rw [hy]; cases V <;> simp [opp_ne]
  have nk : k ≠ .king := h.nk _ List.mem_cons_self
  by_cases pk : kk = .pawn
  · subst pk
    simp only [arrive,Bool.and_eq_true] at geo
    obtain ⟨kind,geo⟩ := geo
    let pr : Option Kind := if rank y = lastRank c then some k else none
    have promo : (if rank y == lastRank c then isPromo pr else pr == none) = true ∧
        ((pr = none ∧ k = .pawn) ∨ pr = some k) := by
      by_cases l : rank y = lastRank c
      · have l' : Nat.beq (y.val/8) (lastRank c) = true := Nat.beq_eq.mpr l
        change cond (Nat.beq (y.val/8) (lastRank c)) _ _ = true at kind
        rw [l'] at kind
        simp only [pr,ite_eq_left l,beq_iff_eq]
        exact ⟨kind,.inr trivial⟩
      · have l' : Nat.beq (y.val/8) (lastRank c) = false := by
          rw [Bool.eq_false_iff]; exact fun e => l (Nat.beq_eq.mp e)
        change cond (Nat.beq (y.val/8) (lastRank c)) _ _ = true at kind
        rw [l'] at kind
        simp only [pr,ite_eq_right l,beq_iff_eq]
        exact ⟨trivial,.inl ⟨trivial,by simpa using kind⟩⟩
    have go (mv' : ((shift x (0, fwd c) == some y && brd (withCap c.opp V y.val (⟨c,.pawn,x.val⟩ :: R)) w b y == none) ||
        (rank x == pawnRank c && shift x (0, 2 * fwd c) == some y &&
          brd (withCap c.opp V y.val (⟨c,.pawn,x.val⟩ :: R)) w b y == none &&
          (shift x (0, fwd c)).any fun s => brd (withCap c.opp V y.val (⟨c,.pawn,x.val⟩ :: R)) w b s == none) ||
        ((shift x (1, fwd c) == some y || shift x (-1, fwd c) == some y) &&
          ((brd (withCap c.opp V y.val (⟨c,.pawn,x.val⟩ :: R)) w b y).any (fun q => q.color == c.opp) ||
            (none : Option Sq) == some y))) = true)
        (line : file x = file y ∨ brd (withCap c.opp V y.val (⟨c,.pawn,x.val⟩ :: R)) w b y ≠ none)
        (ep : newEp ⟨brd (withCap c.opp V y.val (⟨c,.pawn,x.val⟩ :: R)) w b,c,r,none⟩ ⟨x,y,pr⟩ = none) :
        Reachable ⟨brd (⟨c,k,y.val⟩ :: R) w b,c.opp,r,none⟩ := by
      refine reach_step (m := ⟨x,y,pr⟩) hr ?_ ?_ safe (keep_rights ht) ep
      · simp only [pseudoLegal,hs,own,pawnOk,promo.1]
        simpa using mv'
      · rw [← eq]
        exact moveBoard_pawn hs promo.2 line
    have ep0 (q : shift x (0,2*fwd c) ≠ some y) :
        newEp ⟨brd (withCap c.opp V y.val (⟨c,.pawn,x.val⟩ :: R)) w b,c,r,none⟩ ⟨x,y,pr⟩ = none := by
      simp [newEp,q]
    cases V with
    | some q =>
      have a := capture_ok c mc x y ((hits_ok c .pawn (by decide) x y).mp (List.contains_iff_mem.mp geo))
      refine go ?_ (.inr (by rw [hy]; simp)) (ep0 a.2)
      rw [hy]
      rcases a.1 with a|a <;> simp [a]
    | none =>
      rcases (Bool.or_eq_true _ _).mp geo with p|p
      · obtain ⟨p1,p2,p3⟩ := push_ok c mc x y p
        refine go ?_ (.inl p2) (ep0 p3)
        rw [hy]; simp [p1]
      · rw [Bool.and_eq_true] at p
        obtain ⟨p1,p2,p3,p4,p5⟩ := double_ok c mc x y p.1
        obtain ⟨mid,hm,hi⟩ := (Option.any_eq_true _ _).mp p4
        refine go ?_ (.inl p3) ?_
        · rw [hy]
          simp [p1,p2,hm,empty mid (List.contains_iff_mem.mp hi)]
        · have no : [((1 : Int), (0 : Int)), (-1, 0)].any (fun d => (shift y d).any fun s =>
              brd (withCap c.opp none y.val (⟨c,.pawn,x.val⟩ :: R)) w b s == some ⟨c.opp, .pawn⟩) = false := by
            rw [Bool.eq_false_iff]
            intro q
            obtain ⟨d,hd,q⟩ := List.any_eq_true.mp q
            obtain ⟨s,hs',q⟩ := (Option.any_eq_true _ _).mp q
            have near := p5 d hd
            rw [hs'] at near
            have near : ((s.val == y.val+1 || y.val == s.val+1) && s.val/8 == y.val/8) = true := near
            have bad : beside c y.val R = true := by
              rcases brd_some h' (by simpa using q) with ⟨n,hn,e,pe⟩|⟨_,pe⟩|⟨_,pe⟩
              · rcases List.mem_cons.mp hn with rfl|hn
                · exact (opp_ne c (congrArg Piece.color pe).symm).elim
                · refine List.any_eq_true.mpr ⟨n,hn,?_⟩
                  have e1 : n.c = c.opp := congrArg Piece.color pe
                  have e2 : n.k = .pawn := congrArg Piece.kind pe
                  rw [e1,e2,same_iff.mpr rfl,e]
                  exact near
              · cases congrArg Piece.kind pe
              · cases congrArg Piece.kind pe
            have p2' := p.2
            rw [bad] at p2'
            cases p2'
          simp only [newEp]
          rw [no]
          simp
  · have geo : kk = k ∧ x.val ∈ hits c k y.val := by
      cases kk <;> simp [arrive] at geo pk ⊢ <;> exact geo
    obtain ⟨rfl,geo⟩ := geo
    have atk := (check_iff nk).mpr ⟨(hits_ok c kk nk y x).mp geo,empty⟩
    refine reach_step (m := ⟨x,y,none⟩) hr ?_ ?_ safe (keep_rights ht) ?_
    · simp only [pseudoLegal,hs,own]
      cases kk <;> first | contradiction | (simpa [check] using atk)
    · rw [← eq]
      exact moveBoard_plain hs rfl pk (fun e => (nk e).elim)
    · simp [newEp,hs,pk]

end Chess.Few.Four.Grid
