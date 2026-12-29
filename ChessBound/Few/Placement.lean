import ChessBound.Few.Retro

/-! Extract the layer and the three squares from a reachable position. -/
namespace Chess.Few.Three

variable {l : Layer} {w b s : Sq} {c : Color} {k : Kind} {q : Position}

/-- The same singleton argument as ChessBound.CheckRule.king_unique. -/
theorem onlyKing (h : BoardInv q.board) (hw : q.board w = some ⟨c,.king⟩)
    (hs : q.board s = some ⟨c,.king⟩) : s = w := by
  have n : num q.board c .king = 1 := by
    cases c
    · exact h.whiteKing
    · exact h.blackKing
  unfold num cnt at n
  rw [List.countP_eq_length_filter,List.length_eq_one_iff] at n
  obtain ⟨a,e⟩ := n
  have sw : s ∈ [a] := by rw [← e]; exact List.mem_filter.mpr ⟨mem_allSq _,by simp [hs]⟩
  have ww : w ∈ [a] := by rw [← e]; exact List.mem_filter.mpr ⟨mem_allSq _,by simp [hw]⟩
  simp only [List.mem_singleton] at sw ww
  exact sw.trans ww.symm

theorem other (a b : Color) : a = b ∨ a = b.opp := by cases a <;> cases b <;> decide

theorem Fits.man (h : Fits l w b) (hs : board l w b s = some ⟨c,k⟩)
    (nk : k ≠ .king) : s = l.p ∧ c = l.c ∧ k = l.k := by
  rcases other c l.c with e|e
  · subst c
    obtain ⟨a,b⟩ := (h.own hs).resolve_left fun g => nk g.2
    exact ⟨a,rfl,b⟩
  rw [e] at hs
  exact (nk (h.enemy hs).2).elim

theorem rights (h : Fits l w b) (inv : CastlingInv q) (e : board l w b = q.board)
    (nz : q.castling ≠ Low.noC) :
    l.k = .rook ∧ w = home l.c ∧ q.castling = flags l.c l.p := by
  have force {a r : Sq} {d : Color}
      (pair : q.board a = some ⟨d,.king⟩ ∧ q.board r = some ⟨d,.rook⟩) :
      l.k = .rook ∧ w = a ∧ l.c = d ∧ l.p = r := by
    rw [← e] at pair
    obtain ⟨p,c,k⟩ := h.man pair.2 (by decide)
    subst d
    exact ⟨k.symm,((h.own pair.1).resolve_right fun g => h.nk g.2.symm).1.symm,rfl,p.symm⟩
  have wk := fun a => force (inv.wk a)
  have wq := fun a => force (inv.wq a)
  have bk := fun a => force (inv.bk a)
  have bq := fun a => force (inv.bq a)
  generalize q.castling = cr at wk wq bk bq nz ⊢
  obtain ⟨i,j,x,y⟩ := cr
  simp only at wk wq bk bq
  cases i <;> cases j <;> cases x <;> cases y <;> simp_all [Low.noC,flags,home] <;> grind

theorem assemble (hr : Reachable q) (hw : q.board w = some ⟨c,.king⟩)
    (hb : q.board b = some ⟨c.opp,.king⟩) (hs : q.board s = some ⟨c,k⟩)
    (sw : s ≠ w) (sb : s ≠ b)
    (rest : ∀ i, i ≠ w → i ≠ b → i ≠ s → q.board i = none) :
    ∃ l w b t, ok l = true ∧ Real l w b t ∧ pos l w b t = q := by
  have inv := reachable_inv hr
  have nk : k ≠ .king := by
    rintro rfl
    exact sw (onlyKing inv.board hw hs)
  have sep : far w b = true := by
    have safe := inv.safe
    rcases other q.turn c with h|h <;> rw [h] at safe
    · exact separate safe hb hw
    have a := separate safe (b:=w) (by rw [opp_opp]; exact hw) hb
    simp [far] at a ⊢
    omega
  let layer (r : Bool) : Layer := ⟨c,k,s,r⟩
  have fit (r : Bool) : Fits (layer r) w b := ⟨sep,sw.symm,sb.symm,nk⟩
  have eq (r : Bool) : board (layer r) w b = q.board := by
    funext i
    by_cases a : i = w
    · rw [a,(fit r).owner,hw]
    by_cases d : i = b
    · rw [d,(fit r).defender,hb]
    by_cases g : i = s
    · subst i; rw [hs]; exact extra (layer r) w b
    simp [board,layer,bare,setSq,a,d,g,rest i a d g]
  have ep : q.ep = none := by
    cases he : q.ep with
    | none => rfl
    | some t =>
      obtain ⟨_,_,_,_,_,_,_,_,land,_,side⟩ := inv.ep t he
      rw [← eq false] at land side
      have a := ((fit false).man land (by decide)).2.1
      have d := ((fit false).man side (by decide)).2.1
      exact (opp_ne _ (a.trans d.symm)).elim
  let r := decide (q.castling ≠ Low.noC)
  have rule : r = true → k = .rook ∧ w = home c ∧ q.castling = flags c s :=
    fun h => rights (fit r) inv.castling (eq r) (of_decide_eq_true h)
  have cr : (if r then flags c s else Low.noC) = q.castling := by
    split
    · exact (rule ‹_›).2.2.symm
    · rename_i h; simp [r] at h; exact h.symm
  have good : ok (layer r) = true := by
    simp only [ok,layer,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true',
      decide_eq_true_eq]
    refine ⟨⟨nk,?_⟩,?_⟩
    · by_cases hp : k = .pawn
      · subst k; exact .inr (inv.board.pawnRanks _ _ hs)
      exact .inl hp
    cases er : r
    · exact .inl rfl
    · exact .inr ⟨(rule er).1,by rw [← (rule er).2.2]; exact of_decide_eq_true er⟩
  obtain ⟨t,ht⟩ : ∃ t : Bool, (if t then c.opp else c) = q.turn := by
    rcases other q.turn c with h|h
    · exact ⟨false,h.symm⟩
    exact ⟨true,h.symm⟩
  have e : pos (layer r) w b t = q := by
    change Position.mk (board (layer r) w b) (if t then c.opp else c)
      (if r then flags c s else Low.noC) none = _
    rw [eq,ht,cr,← ep]
  exact ⟨_,_,_,_,good,⟨fit r,fun h => (rule h).2.1,e.symm ▸ hr⟩,e⟩

theorem place (hr : Reachable q) (n : men q.board = 3) :
    ∃ l w b t, ok l = true ∧ Real l w b t ∧ pos l w b t = q := by
  have inv := reachable_inv hr
  obtain ⟨x,hx⟩ := locate inv.board q.turn
  obtain ⟨y,hy⟩ := locate inv.board q.turn.opp
  have ne : x ≠ y := by
    rintro rfl
    exact opp_ne q.turn (congrArg Piece.color (Option.some.inj (hy.symm.trans hx)))
  let f := setSq (setSq q.board x none) y none
  have one : men f = 1 := by
    have a : men f + 2 = men q.board := eraseKings ne hx hy
    omega
  unfold men cnt at one
  rw [List.countP_eq_length_filter,List.length_eq_one_iff] at one
  obtain ⟨s,one⟩ := one
  have hs : (f s).isSome = true := by
    have mem : s ∈ allSq.filter (fun i => (f i).isSome) := by simp [one]
    exact (List.mem_filter.mp mem).2
  have sx : s ≠ x := by intro h; simp [f,setSq,h] at hs
  have sy : s ≠ y := by intro h; simp [f,setSq,h] at hs
  simp only [f,setSq_ne _ _ sy,setSq_ne _ _ sx] at hs
  obtain ⟨⟨c,k⟩,hc⟩ := Option.isSome_iff_exists.mp hs
  have rest (i : Sq) (a : i ≠ x) (d : i ≠ y) (g : i ≠ s) : q.board i = none := by
    have h : i ∉ allSq.filter (fun i => (f i).isSome) := by simp [one,g]
    simp [mem_allSq,f,setSq,a,d] at h
    exact h
  rcases other c q.turn with e|e <;> subst c
  · exact assemble hr hx hy hc sx sy rest
  · exact assemble hr hy (by rw [opp_opp]; exact hx) hc sy sx fun i a d => rest i d a

theorem readBack {a : Layer} {x y : Sq} {t u : Bool}
    (hl : ok l = true) (ha : ok a = true)
    (h : Fits l w b) (g : Fits a x y) (e : pos l w b t = pos a x y u) :
    (l,w,b,t) = (a,x,y,u) := by
  have eq : board l w b = board a x y := congrArg Position.board e
  have hp := extra l w b
  have hw := h.owner
  have hb := h.defender
  rw [eq] at hp hw hb
  obtain ⟨ep,ec,ek⟩ := g.man hp h.nk
  rw [ec] at hw hb
  have wx := ((g.own hw).resolve_right fun v => g.nk v.2.symm).1
  have by' := (g.enemy hb).1
  have turn : (if t then l.c.opp else l.c) = (if u then a.c.opp else a.c) :=
    congrArg Position.turn e
  have tu : t = u := by
    rw [ec] at turn
    cases t <;> cases u <;> try rfl
    · exact (opp_ne _ turn.symm).elim
    · exact (opp_ne _ turn).elim
  have cr : (if l.right then flags l.c l.p else Low.noC) =
      (if a.right then flags a.c a.p else Low.noC) := congrArg Position.castling e
  have er : l.right = a.right := by
    cases lr : l.right <;> cases ar : a.right <;> try rfl
    · simp [lr,ar] at cr
      simp [ok,ar,← cr] at ha
    · simp [lr,ar] at cr
      simp [ok,lr,cr] at hl
  have la : l = a := by cases l; cases a; simp_all only
  rw [la,wx,by',tu]

end Chess.Few.Three
