import ChessBound.Few.Population

namespace Chess.Few.Three

variable {l j : Layer} {u v x y a d : Nat} {w b z : Sq} {t : Bool}

/-- A king step with empty destination and safe result realises the new board. -/
theorem walk {B B' : Board} {c : Color} {s r : Sq}
    (hr : Reachable ⟨B,c,Low.noC,none⟩) (hs : B s = some ⟨c,.king⟩)
    (he : B r = none) (ht : step s r = true) (eq : mv B s r ⟨c,.king⟩ = B')
    (safe : kingSafe B' c = true) : Reachable ⟨B',c.opp,Low.noC,none⟩ := by
  let P : Position := ⟨B,c,Low.noC,none⟩
  let m : Move := ⟨s,r,none⟩
  have hp : pseudoLegal P m = true := by
    simp [pseudoLegal,P,m,hs,he,(step_iff _ _).mp ht]
  have hb : moveBoard P m = B' := by
    apply Eq.trans _ eq
    exact moveBoard_plain hs rfl (by decide) (by intro _; simp [step,far] at ht; simp only [m]; omega)
  have hl : legal P m = true := by simp [legal,hp,hb,P,safe]
  have ha : apply P m = ⟨B',c.opp,Low.noC,none⟩ := by
    rw [apply,hb]
    simp [P,newCastling,Low.noC,newEp,m,hs]
  rw [← ha]
  exact .step hr hl

theorem moveW (r : l.right = false) (h : Fits l z b) (g : Fits l w b)
    (s : step z w = true) (hr : Reachable (pos l z b false)) :
    Reachable (pos l w b true) := by
  have zw : z ≠ w := by simp [step] at s; exact s.1
  simp only [pos,r,Bool.false_eq_true,ite_false,ite_true] at hr ⊢
  apply walk hr h.owner _ s _ g.safeOwner
  · simp [board,setSq,bare,g.wp,g.wb,zw.symm]
  · funext i
    by_cases a : i = w
    · simp [mv,setSq,a,g.owner]
    by_cases e : i = z
    · simp [mv,setSq,board,bare,e,h.wp,h.wb,zw]
    simp [mv,setSq,board,bare,a,e]

theorem moveB (r : l.right = false) (h : Fits l w z) (g : Fits l w b)
    (hc : check (board l w b) l.c l.k b l.p = false)
    (s : step z b = true) (hr : Reachable (pos l w z true)) :
    Reachable (pos l w b false) := by
  have zb : z ≠ b := by simp [step] at s; exact s.1
  simp only [pos,r,Bool.false_eq_true,ite_false,ite_true] at hr ⊢
  have a := walk (r := b) hr h.defender (by simp [board,setSq,bare,g.bp,g.wb.symm,zb.symm])
    s (B' := board l w b) (by
      funext i
      by_cases a : i = b
      · simp [mv,setSq,a,g.defender]
      by_cases e : i = z
      · simp [mv,setSq,board,bare,e,h.bp,h.wb.symm,zb]
      simp [mv,setSq,board,bare,a,e]) (g.safeDefender hc)
  rwa [opp_opp] at a

/-- All the indicated bits have actual games. -/
def Side (l : Layer) (t : Bool) (m : Nat) : Prop :=
  ∀ w b, Has m w b → Fits l w b ∧ Reachable (pos l w b t)

theorem nilSide (l : Layer) (t : Bool) : Side l t 0 := by
  intro w b h
  simp [Has] at h

theorem join (h : Side l t u) (g : Side l t v) : Side l t (u ||| v) :=
  fun w b e => (hit_or.mp e).elim (h w b) (g w b)

theorem rootSide {n : Nat} (l : Layer) (t : Bool) (w b : Sq) (hr : Reachable (Low.dec n))
    (h : far w b && w != l.p && b != l.p && l.k != .king &&
      Low.same (Low.dec n) (pos l w b t) = true) :
    Side l t (2 ^ ix w b) := by
  intro a d he
  obtain ⟨rfl,rfl⟩ := single.mp he
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2⟩, Low.eq_of_same h.2 ▸ hr⟩

def corridor (path : List Sq) : Board :=
  fun s => if s ∈ path then none else some ⟨.white,.pawn⟩

def link (j l : Layer) (path : List Sq) (pr : Option Kind) : Bool :=
  !j.right && !l.right && j.c == l.c && j.p != l.p && pr.getD j.k == l.k &&
  !path.contains j.p && Low.geo (corridor path) j.c j.k j.p l.p pr

/-- Move the extra man, simultaneously for all placements clear of the path. -/
theorem transfer (st : Static l u v) (h : Side j false x) (path : List Sq)
    (pr : Option Kind) (e : link j l path pr = true) :
    Side l true (diff (x &&& v) (union path excluded)) := by
  intro w b he
  obtain ⟨hx,hn⟩ := hit_diff.mp he
  obtain ⟨hx,hv⟩ := hit_and.mp hx
  obtain ⟨g,hr⟩ := h w b hx
  rw [← st.down] at hv
  have f := ((allowed_iff st.good).mp hv).1
  refine ⟨f,?_⟩
  simp only [link,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at e
  obtain ⟨⟨⟨⟨⟨⟨rj,rl⟩,c⟩,ne⟩,k⟩,src⟩,geo⟩ := e
  rw [Bool.eq_false_iff,ne_eq,List.contains_iff_mem] at src
  have empty : ∀ s, corridor path s = none → board j w b s = none := by
    intro s hs
    simp [corridor] at hs
    have ha : ¬Has (excluded s) w b := fun q => hn (in_union.mpr ⟨s,hs,q⟩)
    rw [excl,not_or] at ha
    have hj : s ≠ j.p := by rintro rfl; contradiction
    simp [board,setSq,bare,hj,Ne.symm ha.1,Ne.symm ha.2]
  have dst : board j w b l.p = none := by simp [board,setSq,bare,ne.symm,f.wp.symm,f.bp.symm]
  have eq : setSq (setSq (board j w b) j.p none) l.p (some ⟨j.c,pr.getD j.k⟩) =
      board l w b := by
    funext s
    by_cases a : s = j.p
    · simp [board,setSq,bare,a,ne,g.wp.symm,g.bp.symm]
    simp [board,setSq,bare,a,k,c]
  simp only [pos,rl,rj,ite_true,ite_false,Bool.false_eq_true] at hr ⊢
  have hq := Low.quiet1 hr (extra j w b) dst empty geo (by rw [eq,c]; exact f.safeOwner)
  rwa [eq,c] at hq

/-- Alternate both kings, keeping previously reached positions. -/
noncomputable def sweep (u v : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0,x,y => (x,y)
  | n+1,x,y => Low.force (x ||| (spread true y &&& u)) fun a =>
      Low.force (y ||| (spread false a &&& v)) fun d => sweep u v n a d

theorem sweep_sound (st : Static l u v) (r : l.right = false) (n : Nat)
    (h : Side l false x) (g : Side l true y) :
    Side l false (sweep u v n x y).1 ∧ Side l true (sweep u v n x y).2 := by
  induction n generalizing x y with
  | zero => exact ⟨h,g⟩
  | succ n ih =>
    rw [sweep,Low.force_eq,Low.force_eq]
    have hu : Side l false (x ||| (spread true y &&& u)) := by
      apply join h
      intro w b e
      obtain ⟨e,a⟩ := hit_and.mp e
      rw [← st.up] at a
      obtain ⟨⟨f,_⟩,hc⟩ := (on_iff st.good).mp a
      obtain ⟨z,s,hz⟩ := spread_hit e
      obtain ⟨j,hr⟩ := g w z hz
      exact ⟨f,moveB r j f hc s hr⟩
    apply ih hu
    apply join g
    intro w b e
    obtain ⟨e,a⟩ := hit_and.mp e
    rw [← st.down] at a
    have f := ((allowed_iff st.good).mp a).1
    obtain ⟨z,s,hz⟩ := spread_hit e
    obtain ⟨j,hr⟩ := hu z b hz
    exact ⟨f,moveW r j f s hr⟩

theorem grow (st : Static l u v) (r : l.right = false) (n : Nat)
    (h : Side l false x) (g : Side l true y)
    (e : sweep u v n x y = (a,d)) : Side l false a ∧ Side l true d := by
  have q := sweep_sound st r n h g
  rwa [e] at q

end Chess.Few.Three
