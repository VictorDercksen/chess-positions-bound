import ChessBound.Few.Combine

/-! King-pair masks for two fixed opposing pawns. Coordinates follow the
colour of the first pawn, which may be either White or Black. -/
namespace Chess.Few.Four
open Three

structure Pair where
  c : Color
  p : Sq
  q : Sq
  deriving DecidableEq

def board (l : Pair) (w b : Sq) : Board :=
  setSq (setSq (bare l.c w b).board l.p (some ⟨l.c,.pawn⟩)) l.q (some ⟨l.c.opp,.pawn⟩)

def pos (l : Pair) (w b : Sq) (t : Bool) : Position :=
  ⟨board l w b, if t then l.c.opp else l.c, Low.noC, none⟩

structure Fit (l : Pair) (w b : Sq) : Prop where
  sep : far w b = true
  pq : l.p ≠ l.q
  wp : w ≠ l.p
  bp : b ≠ l.p
  wq : w ≠ l.q
  bq : b ≠ l.q

variable {l : Pair} {w b z : Sq} {t : Bool} {x y a d : Nat}

theorem Fit.wb (h : Fit l w b) : w ≠ b := apart h.sep

theorem Fit.first (h : Fit l w b) : board l w b w = some ⟨l.c,.king⟩ := by
  simp [board,setSq,bare,h.wp,h.wq]

theorem Fit.second (h : Fit l w b) : board l w b b = some ⟨l.c.opp,.king⟩ := by
  simp [board,setSq,bare,h.bp,h.bq,h.wb.symm]

theorem Fit.pawn (h : Fit l w b) : board l w b l.p = some ⟨l.c,.pawn⟩ := by
  simp [board,setSq,h.pq]

theorem otherPawn : board l w b l.q = some ⟨l.c.opp,.pawn⟩ := setSq_same ..

/-- Identify every occupant by its square and piece. -/
theorem occupants {s : Sq} {u : Piece} (e : board l w b s = some u) :
    (s = w ∧ u = ⟨l.c,.king⟩) ∨ (s = b ∧ u = ⟨l.c.opp,.king⟩) ∨
    (s = l.p ∧ u = ⟨l.c,.pawn⟩) ∨ (s = l.q ∧ u = ⟨l.c.opp,.pawn⟩) := by
  simp only [board,setSq,bare] at e
  split at e
  · exact .inr (.inr (.inr ⟨‹_›,(Option.some.inj e).symm⟩))
  split at e
  · exact .inr (.inr (.inl ⟨‹_›,(Option.some.inj e).symm⟩))
  split at e
  · exact .inl ⟨‹_›,(Option.some.inj e).symm⟩
  split at e
  · exact .inr (.inl ⟨‹_›,(Option.some.inj e).symm⟩)
  cases e

/-- Each distinct placement has four men. -/
theorem Fit.count (h : Fit l w b) : men (board l w b) = 4 := by
  let j : Three.Layer := ⟨l.c,.pawn,l.p,false⟩
  have g : Three.Fits j w b := ⟨h.sep,h.wp,h.bp,by intro e; cases e⟩
  have e : Three.board j w b l.q = none := by
    simp [Three.board,j,setSq,bare,h.pq.symm,h.wq.symm,h.bq.symm]
  have a := cntP_setSq isM (Three.board j w b) l.q (some ⟨l.c.opp,.pawn⟩)
  rw [e,← men_eq,← men_eq,g.count] at a
  exact a

def pawnCheck (c : Color) (p s : Sq) := check (fun _ => none) c .pawn s p

def Clear (l : Pair) (w b : Sq) : Prop :=
  pawnCheck l.c l.p b = false ∧ pawnCheck l.c.opp l.q w = false

/-- In the absence of pawn checks, both kings are safe. -/
theorem safeKings (h : Fit l w b) (g : Clear l w b) :
    kingSafe (board l w b) l.c = true ∧ kingSafe (board l w b) l.c.opp = true := by
  have ne := opp_ne l.c
  constructor
  · apply Low.kingSafe_of _ _ w
    · intro i hi
      simpa [Ne.symm ne] using occupants hi
    rw [Bool.eq_false_iff]
    intro ha
    obtain ⟨s,hs⟩ := attacked_iff.mp ha
    obtain ⟨k,hk,_⟩ := atkFrom_spec hs
    rw [from_eq _ hk] at hs
    have u := occupants hk
    simp [ne] at u
    rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Bool.noConfusion (hs.symm.trans (far_safe h.sep _ _).1)
    · exact Bool.noConfusion (hs.symm.trans g.2)
  · apply Low.kingSafe_of _ _ b
    · intro i hi
      simpa [ne] using occupants hi
    rw [opp_opp,Bool.eq_false_iff]
    intro ha
    obtain ⟨s,hs⟩ := attacked_iff.mp ha
    obtain ⟨k,hk,_⟩ := atkFrom_spec hs
    rw [from_eq _ hk] at hs
    have u := occupants hk
    simp [Ne.symm ne] at u
    rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Bool.noConfusion (hs.symm.trans (far_safe h.sep _ _).2)
    · exact Bool.noConfusion (hs.symm.trans g.1)

def danger (c : Color) (p : Sq) := Low.rem (allSq.filter (pawnCheck c p))
def quiet (l : Pair) :=
  diff (diff (base l.p) (excluded l.q))
    (liftBits true (danger l.c l.p) ||| liftBits false (danger l.c.opp l.q))

/-- The quiet mask excludes overlap, touching kings and both pawn attacks. -/
theorem quiet_iff (pq : l.p ≠ l.q) : Has (quiet l) w b ↔ Fit l w b ∧ Clear l w b := by
  have sep : Has separated w b ↔ far w b = true := by rw [Has,sep_bits]
  simp only [quiet,base,hit_diff,excl,sep,hit_or,hit_lift,danger,Low.rem_mem,
    List.mem_filter,mem_allSq,true_and,ite_true,Bool.false_eq_true,ite_false,not_or,
    ← Bool.eq_false_iff]
  exact ⟨fun ⟨⟨⟨f,hp⟩,hq⟩,g⟩ => ⟨⟨f,pq,hp.1,hp.2,hq.1,hq.2⟩,g⟩,
    fun ⟨h,g⟩ => ⟨⟨⟨h.sep,h.wp,h.bp⟩,h.wq,h.bq⟩,g⟩⟩

def Side (l : Pair) (t : Bool) (x : Nat) : Prop :=
  ∀ w b, Has x w b → Fit l w b ∧ Reachable (pos l w b t)

/-- One round of each king moving preserves the path witnesses. -/
theorem grow (pq : l.p ≠ l.q) (n : Nat) (h : Side l false x) (g : Side l true y) :
    Side l false (sweep (quiet l) (quiet l) n x y).1 ∧
    Side l true (sweep (quiet l) (quiet l) n x y).2 := by
  induction n generalizing x y with
  | zero => exact ⟨h,g⟩
  | succ n ih =>
    rw [sweep,Low.force_eq,Low.force_eq]
    have hu : Side l false (x ||| (spread true y &&& quiet l)) := by
      intro w b he
      rcases hit_or.mp he with e | e
      · exact h w b e
      obtain ⟨e,u⟩ := hit_and.mp e
      obtain ⟨f,c⟩ := (quiet_iff pq).mp u
      obtain ⟨z,s,hz⟩ := spread_hit e
      obtain ⟨j,hr⟩ := g w z hz
      have zb : z ≠ b := by simp [step] at s; exact s.1
      simp only [pos,ite_true,Bool.false_eq_true,ite_false] at hr ⊢
      have r := walk (r:=b) hr j.second
        (by simp [board,bare,setSq,f.bp,f.bq,f.wb.symm,zb.symm]) s
        (B':=board l w b) (by
          funext i
          by_cases a : i = b
          · simp [a,mv,setSq,f.second]
          by_cases e : i = z
          · simp [mv,setSq,board,bare,e,j.bp,j.bq,j.wb.symm,zb]
          simp [mv,setSq,board,bare,a,e]) (safeKings f c).2
      exact ⟨f,by rwa [opp_opp] at r⟩
    apply ih hu
    intro w b he
    rcases hit_or.mp he with e | e
    · exact g w b e
    obtain ⟨e,u⟩ := hit_and.mp e
    obtain ⟨f,c⟩ := (quiet_iff pq).mp u
    obtain ⟨z,s,hz⟩ := spread_hit e
    obtain ⟨j,hr⟩ := hu z b hz
    have zw : z ≠ w := by simp [step] at s; exact s.1
    simp only [pos,ite_true,Bool.false_eq_true,ite_false] at hr ⊢
    refine ⟨f, walk hr j.first ?_ s ?_ (safeKings f c).1⟩
    · simp [board,bare,setSq,f.wp,f.wq,f.wb,zw.symm]
    · funext i
      by_cases a : i = w
      · simp [a,mv,setSq,f.first]
      by_cases e : i = z
      · simp [mv,setSq,board,bare,e,j.wp,j.wq,j.wb,zw]
      simp [mv,setSq,board,bare,a,e]

end Chess.Few.Four
