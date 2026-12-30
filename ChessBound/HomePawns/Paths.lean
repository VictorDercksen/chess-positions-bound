import ChessBound.HomePawns.Shifts

/-! Soundness of the forward search. Membership always carries a finite
path. No inference from a predecessor cycle or a fixed point is used. -/
namespace Chess.HomePawns.Bits

def Sound (r : RookId) (x : Nat) : Prop :=
  ∀ t, has x t → Fits r t ∧ Visit (pos r t (moving r t))

theorem Sound.src {r x t c} (s : Sound r x) (h : has (source r c x) t) :
    Fits r t ∧ Visit (pos r t c) ∧ danger (board r t) c = false := by
  simp only [source,band,Bool.and_eq_true,bneg,Bool.not_eq_true'] at h
  obtain ⟨a,b⟩ := s _ h.1.1
  rw [(a.turn c).mp h.1.2] at b
  exact ⟨a,b,(a.danger c).trans h.2⟩

theorem dst {r x t c} (h : has (dest r c x) t) :
    has x t ∧ Fits r t ∧ moving r t = c.opp := by
  simp only [dest,band,Bool.and_eq_true,valid_bit] at h
  exact ⟨h.1.1,h.1.2,(h.1.2.turn _).mp h.2⟩

theorem Sound.advance_ok {r x} (s : Sound r x) (c) : Sound r (advance r c x) := by
  intro u e
  rw [advance.eq_def,bor,Bool.or_eq_true] at e
  rcases e with seen|new
  · exact s u seen
  obtain ⟨next,fit,turn⟩ := dst new
  refine ⟨fit,?_⟩
  rw [turn]
  have step (i) (hc : owner i = c) (a : has (jumps i (source r c x)) u) :
      Visit (pos r u c.opp) := by
    obtain ⟨t,v,fixed,diff,jump⟩ := jumps_sound a
    obtain ⟨k,old,safe⟩ := s.src v
    subst c
    exact knight k fit old safe fixed diff jump
  cases c <;> simp only [bor,Bool.or_eq_true] at next
  · exact next.elim (step 0 rfl) (step 1 rfl)
  · exact next.elim (step 2 rfl) (step 3 rfl)

theorem opening : Sound 0 (variants (quad 1 2 37 38)) := by
  intro t e
  have init : board 0 t = initial.board := by
    funext s
    revert s
    simp only [variants,bor,Bool.or_eq_true,bone] at e
    rcases e with ((rfl|rfl)|rfl)|rfl <;> decide +kernel
  have turn : moving 0 t = .white := by
    rw [moving,init]; rfl
  rw [turn]
  constructor
  · constructor
    · intro a b
      revert a b
      simp only [variants,bor,Bool.or_eq_true,bone] at e
      rcases e with ((rfl|rfl)|rfl)|rfl <;> decide +kernel
    · simp only [variants,bor,Bool.or_eq_true,bone] at e
      rcases e with ((rfl|rfl)|rfl)|rfl <;> decide +kernel
  · rw [pos,init]
    exact Visit.start

theorem seed_sound (r) (ih : ∀ q, level q < level r → Sound q (target q)) :
    Sound r (seeds r) := by
  unfold seeds
  split
  · subst r; exact opening
  intro t e
  obtain ⟨i,_,a⟩ := (join_bit _ _ _).mp e
  change has (entry r i) t = true at a
  unfold entry at a
  split at a
  · simp [has] at a
  rename_i active
  obtain ⟨p,k,h⟩ := dst a
  obtain ⟨f,v,safe⟩ := (ih _ (transition r i active).1).src p
  rw [h]
  exact ⟨k,transfer active f k v safe⟩

theorem propagate {r} (start : Sound r (seeds r)) (n) : Sound r (flood r n) := by
  induction n with
  | zero => exact start
  | succ n ih => exact ih.advance_ok _

theorem all_paths (covered : ∀ r, ∃ n, verify r n = true) (r) : Sound r (target r) := by
  induction r using (measure level).wf.induction with
  | h r ih =>
    obtain ⟨n,e⟩ := covered r
    rw [verify,beq_iff_eq] at e
    intro t b
    have a := congrArg (fun x => has x t) e
    simp only [band,b,Bool.true_and] at a
    exact propagate (seed_sound r ih) n t a

end Chess.HomePawns.Bits
