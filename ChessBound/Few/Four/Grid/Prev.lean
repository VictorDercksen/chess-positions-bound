import ChessBound.Few.Four.Grid.Back
import ChessBound.Few.Placement

/-! The move before a given board, as data on which a program can work. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three

variable {T : List Nat} {D E R : List Man} {w b w' b' : Sq} {c t : Color} {m : Man} {f g : Board}

theorem Final.dst {q : Position} {s d : Sq} (h : Final q g c s d) : ∃ k, g d = some ⟨c,k⟩ := by
  cases h with
  | walk _ _ e | piece _ _ _ _ _ _ e | push _ _ _ _ _ e | double _ _ _ _ _ _ _ e | capture _ _ _ _ _ _ e
  | passant _ _ _ _ _ _ _ _ _ _ e => rw [e]; exact ⟨_,mv_dst ..⟩
  | castle t h mem _ _ _ _ _ _ e =>
    have n := (castle_ok c (by cases c <;> decide) _ mem)
    rw [e,mv_ne _ _ (Ne.symm n.2.2.1) (Ne.symm n.2.2.2.2.1),mv_dst]; exact ⟨_,rfl⟩

/-- Men of the other side have not moved. -/
theorem Final.keep {q : Position} {s d : Sq} (h : Final q g c s d) {i : Sq} {k : Kind}
    (hi : g i = some ⟨c.opp,k⟩) : q.board i = some ⟨c.opp,k⟩ := by
  have one {f : Board} {s d : Sq} {k' : Kind} (e : mv f s d ⟨c,k'⟩ i = some ⟨c.opp,k⟩) :
      f i = some ⟨c.opp,k⟩ := by
    have n : i ≠ d := by
      rintro rfl
      rw [mv_dst] at e
      exact opp_ne c (congrArg Piece.color (Option.some.inj e)).symm
    exact (mv_old (by rw [e]; simp) n).2.symm.trans e
  cases h with
  | walk _ _ e | piece _ _ _ _ _ _ e | push _ _ _ _ _ e | double _ _ _ _ _ _ _ e | capture _ _ _ _ _ _ e =>
    rw [e] at hi; exact one hi
  | passant cap _ _ _ _ _ _ _ _ _ e =>
    rw [e] at hi
    have a := one hi
    have n : i ≠ cap := by rintro rfl; rw [setSq_same] at a; cases a
    rwa [setSq_ne _ _ n] at a
  | castle t h mem _ _ _ _ _ _ e => rw [e] at hi; exact one (one hi)

theorem shift_inj {x y z : Sq} {d : Int × Int} (h : shift x d = some z) (h' : shift y d = some z) :
    x = y := by
  rw [shift_eq] at h h'
  apply sq_ext <;> omega

/-- A target was set by a double step, whose home square is determined. -/
theorem before_target {q : Position} {d home cap : Sq} (rq : Reachable q) (ep : q.ep = some d)
    (h1 : shift home (0,fwd q.turn.opp) = some d) (h2 : shift home (0,2*fwd q.turn.opp) = some cap) :
    ∃ u, Reachable u ∧ u.turn = q.turn.opp ∧ u.board home = some ⟨q.turn.opp,.pawn⟩ ∧
      u.board cap = none ∧ q.board = mv u.board home cap ⟨q.turn.opp,.pawn⟩ ∧
      ∀ n ∈ touch q.castling, n ∈ touch u.castling := by
  cases rq with
  | start => cases ep
  | @step u m ru leg =>
    obtain ⟨fin,_⟩ := final (reachable_inv ru) leg
    change newEp u m = some d at ep
    have tt : (apply u m).turn.opp = u.turn := opp_opp _
    rw [tt] at h1 h2 ⊢
    unfold newEp at ep
    split at ep
    · rename_i g
      simp only [Bool.and_eq_true,beq_iff_eq] at g
      have es := shift_inj ep h1
      have ed : m.dst = cap := by
        have := g.1.2
        rw [es,h2] at this
        exact (Option.some.inj this).symm
      have hs := g.1.1
      rw [es] at hs fin
      rw [ed] at fin
      have keep : ∀ n ∈ touch (apply u m).castling, n ∈ touch u.castling :=
        fun n hn => (touch_new hn).1
      refine ⟨u,ru,rfl,hs,?_⟩
      change _ ∧ moveBoard u m = _ ∧ _
      have fw : fwd u.turn = 1 ∨ fwd u.turn = -1 := by cases u.turn <;> simp [fwd]
      cases fin with
      | walk g _ _ | castle _ _ _ _ g _ _ _ _ _ => rw [hs] at g; cases g
      | piece k _ _ np g _ _ => rw [hs] at g; cases g; exact (np rfl).elim
      | push _ _ _ a _ _ => rw [shift_eq] at a h2; simp only at a h2; omega
      | double _ _ hd _ _ _ _ e => exact ⟨hd,e,keep⟩
      | capture _ _ _ _ a _ _ | passant _ _ _ _ _ _ _ a _ _ _ =>
        rcases a with a|a <;> rw [shift_eq] at a h2 <;> simp only at a h2 <;> omega
    · cases ep

/-! ## The predecessor -/

/-- A board from a game, with c to move and the rights on the squares T still intact. -/
def Pre (T : List Nat) (c : Color) (E : List Man) (w b : Sq) : Prop :=
  WF E ∧ Fit E w b ∧ ∃ r e, (∀ n ∈ T, n ∈ touch r) ∧ Reachable ⟨brd E w b,c,r,e⟩

/-- Everything that the last move, made by c, can have been. -/
inductive Back (T : List Nat) (D : List Man) (w b : Sq) (c : Color) (e : Option Sq) : Prop
  | king (z : Sq) (V : Option Kind) (st : step z (at' (isW c) w b) = true)
      (kept : z.val ∉ T ∧ (at' (isW c) w b).val ∉ T)
      (pre : Pre T c (withCap c.opp V (at' (isW c) w b).val D) (putK (isW c) z w b).1 (putK (isW c) z w b).2)
  | man (k kk : Kind) (y x : Sq) (R : List Man) (code : Nat) (V : Option Kind)
      (pick : ((⟨c,k,y.val⟩ : Man),R) ∈ picks D) (org : (x.val,kk,code) ∈ origins c k y.val)
      (keep : code = 0 ∨ ((code = 1 ∨ code = 2) ∧ V = none) ∨ (code = 3 ∧ V ≠ none))
      (clear : ∀ i : Sq, i.val ∈ btw x.val y.val → i.val ∉ sqs R ∧ i ≠ w ∧ i ≠ b)
      (nb : code = 2 → e = none → beside c y.val R = false)
      (kept : x.val ∉ T ∧ y.val ∉ T)
      (pre : Pre T c (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b)
  | passant (y x : Sq) (R : List Man) (pick : ((⟨c,.pawn,y.val⟩ : Man),R) ∈ picks D)
      (org : x.val ∈ diags c y.val) (hr : Nat.beq (Nat.div y.val 8) (cond (isW c) 5 2) = true)
      (pre : Pre T c (⟨c.opp,.pawn,(passed c y.val).1⟩ :: ⟨c,.pawn,x.val⟩ :: R) w b)
      (pre2 : Pre T c.opp (⟨c.opp,.pawn,(passed c y.val).2⟩ :: ⟨c,.pawn,x.val⟩ :: R) w b)
  | castle (y h kg : Sq) (R : List Man) (pick : ((⟨c,.rook,y.val⟩ : Man),R) ∈ picks D)
      (mem : (kg,y,h) ∈ castles c) (at_ : at' (isW c) w b = kg)
      (kept : (homeK c).val ∉ T)
      (pre : Pre T c (⟨c,.rook,h.val⟩ :: R) (putK (isW c) (homeK c) w b).1 (putK (isW c) (homeK c) w b).2)
      (safe : attacked (brd (⟨c,.rook,h.val⟩ :: R) (putK (isW c) (homeK c) w b).1
        (putK (isW c) (homeK c) w b).2) c.opp y = false)

theorem not_initial (h : WF D) (len : D.length ≤ 3) : brd D w b ≠ initial.board := by
  intro e
  have has (i : Sq) (hi : initial.board i = some ⟨.white,.pawn⟩) : i.val ∈ sqs D := by
    rw [← e] at hi
    rcases brd_some h hi with ⟨m,hm,a,_⟩|⟨_,a⟩|⟨_,a⟩
    · exact List.mem_map.mpr ⟨m,hm,a⟩
    · cases a
    · cases a
  have h1 := has 8 rfl
  have h2 := has 9 rfl
  have h3 := has 10 rfl
  have h4 := has 11 rfl
  have l : (sqs D).length ≤ 3 := by simpa [sqs] using len
  generalize sqs D = L at *
  rcases L with _|⟨x,_|⟨y,_|⟨z,_|⟨u,L⟩⟩⟩⟩ <;> simp at h1 h2 h3 h4 l <;> omega

theorem back {r : Castling} {e : Option Sq} (hr : Reachable ⟨brd D w b,c.opp,r,e⟩) (h : WF D)
    (ft : Fit D w b) (len : D.length ≤ 3)
    (hT : ∀ n ∈ T, n ∈ touch r) : Back T D w b c e := by
  generalize hu : (⟨brd D w b,c.opp,r,e⟩ : Position) = u at hr
  cases hr with
  | start => exact (not_initial h len (congrArg Position.board hu)).elim
  | @step q m rq leg =>
    have inv := reachable_inv rq
    obtain ⟨fin,own⟩ := final inv leg
    have hb : brd D w b = moveBoard q m := congrArg Position.board hu
    have ht : c = q.turn := by
      have := congrArg Position.turn hu
      change c.opp = q.turn.opp at this
      rw [← opp_opp c,this,opp_opp]
    have he : e = newEp q m := congrArg Position.ep hu
    have hT' : ∀ n ∈ T, n ∈ touch q.castling ∧ m.src.val ≠ n ∧ m.dst.val ≠ n := by
      intro n hn
      have hr : r = newCastling q.castling m := congrArg Position.castling hu
      exact touch_new (hr ▸ hT n hn)
    have keptS : m.src.val ∉ T := fun h => (hT' _ h).2.1 rfl
    have keptD : m.dst.val ∉ T := fun h => (hT' _ h).2.2 rfl
    rw [← hb,← ht] at fin
    rw [← ht] at own
    have sf : kingSafe q.board c.opp = true := ht ▸ inv.safe
    have pos : (⟨q.board,c,q.castling,q.ep⟩ : Position) = q := by rw [ht]
    have reach {E : List Man} {w' b' : Sq} (x : WF E ∧ Fit E w' b' ∧ q.board = brd E w' b') :
        Pre T c E w' b' := ⟨x.1,x.2.1,q.castling,q.ep,fun n hn => (hT' n hn).1,by rw [← x.2.2,pos]; exact rq⟩
    have kat {i : Sq} (hi : brd D w b i = some ⟨c,.king⟩) : i = at' (isW c) w b := ft.kings h hi
    have cap : ∃ V : Option Kind, q.board m.dst = V.map fun k => ⟨c.opp,k⟩ := by
      cases hd : q.board m.dst with
      | none => exact ⟨none,rfl⟩
      | some p =>
        obtain ⟨pc,pk⟩ := p
        refine ⟨some pk,?_⟩
        rcases other pc c with rfl|rfl
        · exact (own _ hd).elim
        · rfl
    have mc : c ∈ [Color.white,.black] := by cases c <;> decide
    have ncap {V : Option Kind} (hV : q.board m.dst = V.map fun k => ⟨c.opp,k⟩) :
        V ≠ some .king := by
      intro hv
      rw [hv] at hV
      have o := ft.king c.opp
      have eq := onlyKing inv.board (fin.keep o) hV
      obtain ⟨k,hk⟩ := fin.dst
      rw [eq,o] at hk
      exact opp_ne c (congrArg Piece.color (Option.some.inj hk))
    have go {k kk : Kind} {V : Option Kind} {code : Nat} (ne : m.src ≠ m.dst) (nk : k ≠ .king)
        (nkk : kk ≠ .king) (hV : q.board m.dst = V.map fun k => ⟨c.opp,k⟩)
        (hs : q.board m.src = some ⟨c,kk⟩) (eq : brd D w b = mv q.board m.src m.dst ⟨c,k⟩)
        (org : (m.src.val,kk,code) ∈ origins c k m.dst.val)
        (keep : code = 0 ∨ ((code = 1 ∨ code = 2) ∧ V = none) ∨ (code = 3 ∧ V ≠ none))
        (emp : ∀ i : Sq, i.val ∈ btw m.src.val m.dst.val → q.board i = none)
        (nb : code = 2 → e = none → ∀ i : Sq, q.board i = some ⟨c.opp,.pawn⟩ →
          ((i.val = m.dst.val+1 ∨ m.dst.val = i.val+1) ∧ i.val/8 = m.dst.val/8) → False) :
        Back T D w b c e := by
      obtain ⟨R,pick,wf,fit,bd⟩ := unman (t := c.opp) h ft (by rwa [opp_opp]) ne nk nkk (ncap hV)
        (by rwa [opp_opp]) hV
      rw [opp_opp] at pick wf fit bd
      have sub : ∀ n ∈ R, n ∈ withCap c.opp V m.dst.val (⟨c,kk,m.src.val⟩ :: R) := by
        intro n hn; cases V <;> simp [withCap,hn]
      refine .man k kk m.dst m.src R code V pick org keep ?_ ?_ ⟨keptS,keptD⟩ (reach ⟨wf,fit,bd⟩)
      · intro i hi
        have n := emp i hi
        rw [bd] at n
        obtain ⟨a,d,z⟩ := (brd_none wf).mp n
        refine ⟨?_,d,z⟩
        intro hh
        obtain ⟨n,hn,en⟩ := List.mem_map.mp hh
        exact a (List.mem_map.mpr ⟨n,sub n hn,en⟩)
      · intro e1 e2
        rw [Bool.eq_false_iff]
        intro bs
        obtain ⟨n,hn,g⟩ := List.any_eq_true.mp bs
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Nat.beq_eq,same_iff] at g
        obtain ⟨⟨g1,g2⟩,g3⟩ := g
        refine nb e1 e2 ⟨n.s,wf.lt n (sub n hn)⟩ ?_ g3
        rw [bd,brd_man wf (sub n hn) rfl]
        rw [Man.p,g1,g2]
    have pawnR (k : Kind) (arr : Arrives c m.dst k) :
        (isP k || Nat.beq (Nat.div m.dst.val 8) (lastRank c)) = true ∧ k ≠ .king := by
      rcases arr with ⟨rfl,_⟩|⟨a,l⟩
      · exact ⟨rfl,by decide⟩
      · exact ⟨(Bool.or_eq_true _ _).mpr (.inr (Nat.beq_eq.mpr l)),by rintro rfl; cases a⟩
    cases fin with
    | walk hs st eq =>
      obtain ⟨V,hV⟩ := cap
      have dy : m.dst = at' (isW c) w b := kat (by rw [eq,mv_dst])
      rw [dy] at hV eq st
      refine .king m.src V st ⟨keptS,dy ▸ keptD⟩ (reach (unking h ft eq ?_ (ncap (dy ▸ hV)) hs hV sf))
      simp [step] at st; exact st.1
    | piece k ne nk np hs geo eq =>
      obtain ⟨V,hV⟩ := cap
      have g := (check_iff nk).mp geo
      refine go (code := 0) ne nk nk hV hs eq ?_ (.inl rfl) g.2 (by intro e; cases e)
      have hit := (hits_ok c k nk m.dst m.src).mpr g.1
      refine List.mem_append_left _ ?_
      rw [show isP k = false from Bool.eq_false_iff.mpr (fun e => np (isP_iff.mp e))]
      exact List.mem_map.mpr ⟨_,hit,rfl⟩
    | push k hs hd hh arr eq =>
      have a := pushes_ok c mc _ _ hh (inv.board.pawnRanks _ _ hs)
      refine go (V := none) (code := 1) (shift_ne hh (.inr (by cases c <;> decide))) (pawnR k arr).2
        (by decide) hd hs eq ?_ (.inr (.inl ⟨.inl rfl,rfl⟩)) ?_ (by intro e; cases e)
      · refine List.mem_append_right _ (List.mem_append_right _ ?_)
        rw [(pawnR k arr).1]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_,a.1,rfl⟩)
      · intro i hi; rw [a.2] at hi; cases hi
    | double mid hs hd hm hr h1 h2 eq =>
      have a := doubles_ok h2 hr h1
      refine go (V := none) (code := 2) (shift_ne h2 (.inr (by cases c <;> decide))) (by decide)
        (by decide) hd hs eq ?_ (.inr (.inl ⟨.inr rfl,rfl⟩)) ?_ ?_
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,a.1,rfl⟩))
      · intro i hi
        rw [a.2] at hi
        rw [show i = mid from Fin.ext (by simpa using hi)]
        exact hm
      · intro _ en i hi near
        rw [he,newEp,← ht,hs,h2,h1] at en
        have adj : ([((1 : Int), (0 : Int)), (-1, 0)].any fun d => (shift m.dst d).any fun s =>
            q.board s == some ⟨c.opp,.pawn⟩) = true := by
          rcases beside_ok _ _ near with g|g <;> simp [g,hi]
        rw [adj] at en
        simp at en
    | capture k k' hs hd hh arr eq =>
      have a := diags_ok c mc _ _ hh (inv.board.pawnRanks _ _ hs)
      refine go (V := some k') (code := 3) ?_ (pawnR k arr).2 (by decide) hd hs eq ?_
        (.inr (.inr ⟨rfl,by simp⟩)) ?_ (by intro e; cases e)
      · rcases hh with hh|hh <;> exact shift_ne hh (.inl (by simp))
      · refine List.mem_append_right _ (List.mem_append_right _ ?_)
        rw [(pawnR k arr).1]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,a.1,rfl⟩)
      · intro i hi; rw [a.2] at hi; cases hi
    | passant cp home h1 h2 hs hd hc hh ep nl eq =>
      have n1 : m.src ≠ cp := by
        intro a; rw [a,hc] at hs; exact opp_ne c (congrArg Piece.color (Option.some.inj hs))
      have n2 : m.dst ≠ cp := by intro a; rw [a,hc] at hd; cases hd
      have ne : m.src ≠ m.dst := by rcases hh with hh|hh <;> exact shift_ne hh (.inl (by simp))
      obtain ⟨R,pick,wf,fit,bd⟩ := unman (t := c.opp) (V := none) (k := .pawn) (kk := .pawn) h ft (by rwa [opp_opp]) ne
        (by decide) (by decide) (by decide) (by rw [opp_opp,setSq_ne _ _ n1]; exact hs)
        (by rw [setSq_ne _ _ n2]; exact hd)
      rw [opp_opp] at pick wf fit bd
      change WF (⟨c,.pawn,m.src.val⟩ :: R) at wf
      change Fit (⟨c,.pawn,m.src.val⟩ :: R) w b at fit
      change _ = brd (⟨c,.pawn,m.src.val⟩ :: R) w b at bd
      have add {i : Sq} (hi : brd (⟨c,.pawn,m.src.val⟩ :: R) w b i = none) :
          WF (⟨c.opp,.pawn,i.val⟩ :: ⟨c,.pawn,m.src.val⟩ :: R) ∧
          Fit (⟨c.opp,.pawn,i.val⟩ :: ⟨c,.pawn,m.src.val⟩ :: R) w b := by
        obtain ⟨a,d,z⟩ := (brd_none wf).mp hi
        refine ⟨wf.cap (t := c.opp) (V := some .pawn) i.isLt a (by decide),fit.sep,?_,?_⟩ <;>
          intro n hn <;> rcases List.mem_cons.mp hn with rfl|hn
        · exact fun e => d (Fin.ext e)
        · exact fit.fw n hn
        · exact fun e => z (Fin.ext e)
        · exact fit.fb n hn
      have cn : brd (⟨c,.pawn,m.src.val⟩ :: R) w b cp = none := by rw [← bd,setSq_same]
      obtain ⟨u,ru,ut,uh,uc,ue,ur⟩ := before_target rq ep (ht ▸ h1) (ht ▸ h2)
      rw [← ht] at ut uh ue
      have hc' : home ≠ cp := by intro a; rw [a,uc] at uh; cases uh
      have fh : q.board home = none := by rw [ue,mv_src _ _ hc']
      have hn : brd (⟨c,.pawn,m.src.val⟩ :: R) w b home = none := by
        rw [← bd,setSq_ne _ _ hc']; exact fh
      have p2 := add hn
      have hrk : rank home = pawnRank c.opp := by
        obtain ⟨-,h0,_,_,a,a2,-⟩ := inv.ep _ ep
        rw [← ht] at a a2
        rw [← shift_inj a2 h1]; exact a
      have po := passed_ok c mc _ _ h1 hrk
      rw [h2] at po
      have pc : cp.val = (passed c m.dst.val).1 := by simpa using po.2.1
      refine .passant m.dst m.src R pick (diags_ok c mc _ _ hh (inv.board.pawnRanks _ _ hs)).1 po.2.2 ?_ ?_
      · rw [← pc]
        refine reach ⟨(add cn).1,(add cn).2,?_⟩
        funext i
        rw [brd_cons]
        by_cases a : i = cp
        · rw [a,ite_eq_left rfl]; exact hc
        · rw [ite_eq_right (fun x => a (Fin.ext x.symm)),← bd,setSq_ne _ _ a]
      · rw [← po.1]
        refine ⟨p2.1,p2.2,u.castling,u.ep,fun n hn => ur n (hT' n hn).1,?_⟩
        have ub : u.board = brd (⟨c.opp,.pawn,home.val⟩ :: ⟨c,.pawn,m.src.val⟩ :: R) w b := by
          funext i
          rw [brd_cons]
          by_cases a : i = home
          · rw [a,ite_eq_left rfl]; exact uh
          rw [ite_eq_right (fun x => a (Fin.ext x.symm)),← bd]
          by_cases z : i = cp
          · rw [z,setSq_same]; exact uc
          · rw [setSq_ne _ _ z,ue,mv_ne _ _ a z]
        rw [← ub,← ut]
        exact ru
    | castle t h' mem src hs hd ht hh safe eq =>
      obtain ⟨n1,n2,n3,n4,n5,n6⟩ := castle_ok c mc _ mem
      simp only at n1 n2 n3 n4 n5 n6
      rw [src] at hs eq
      obtain ⟨R,pick,wf,fit,bd⟩ := unman (t := c.opp) (V := none) (k := .rook) (kk := .rook) h ft
        (by rwa [opp_opp]) n6.symm (by decide) (by decide) (by decide)
        (by rw [opp_opp,mv_ne _ _ n2 n3]; exact hh) (by rw [mv_ne _ _ n4 n5]; exact ht)
      rw [opp_opp] at pick wf fit bd
      change WF (⟨c,.rook,h'.val⟩ :: R) at wf
      change Fit (⟨c,.rook,h'.val⟩ :: R) w b at fit
      change _ = brd (⟨c,.rook,h'.val⟩ :: R) w b at bd
      have dy : m.dst = at' (isW c) w b := kat (by
        rw [eq,mv_ne _ _ n3.symm n5.symm,mv_dst])
      rw [dy] at bd hd
      have k := unking (V := none) wf fit bd.symm (dy ▸ n1) (by decide) hs hd sf
      refine .castle t h' m.dst R pick mem dy.symm (src ▸ keptS) (reach k) ?_
      rw [← show q.board = brd (⟨c,.rook,h'.val⟩ :: R) _ _ from k.2.2]
      exact safe

end Chess.Few.Four.Grid
