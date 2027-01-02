import ChessBound.Few.Four.Seeds

/-! The en passant row. The first pawn is on its home square before the move. -/
namespace Chess.Few.Four
open Three

def mid (l : Pair) : Sq := Fin.ofNat 64 (file l.p + if l.c == .white then 16 else 40)
def land (l : Pair) : Sq := Fin.ofNat 64 (file l.p + if l.c == .white then 24 else 32)
def after (l : Pair) : Pair := ⟨l.c,land l,l.q⟩

def valid (l : Pair) : Bool :=
  rank l.p == pawnRank l.c && shift l.p (0,fwd l.c) == some (mid l) &&
  shift l.p (0,2*fwd l.c) == some (land l) &&
  (shift (land l) (1,0) == some l.q || shift (land l) (-1,0) == some l.q)

def target (l : Pair) (w b : Sq) : Position :=
  ⟨board (after l) w b,l.c.opp,Low.noC,some (mid l)⟩

def mask (l : Pair) := diff (quiet l) (excluded (mid l) ||| excluded (land l))

variable {l : Pair} {w b : Sq}

/-- The two squares of a double step are fixed by the file and colour. -/
theorem squares {s t d : Sq} {c : Color} (r : rank s = pawnRank c)
    (a : shift s (0,fwd c) = some t) (g : shift s (0,2*fwd c) = some d) (q : Sq) :
    mid ⟨c,s,q⟩ = t ∧ land ⟨c,s,q⟩ = d := by
  rw [shift_eq] at a g
  cases c <;> simp [mid,land,file,rank,pawnRank,fwd,Fin.ofNat,Fin.ext_iff] at * <;> omega

/-- The four squares in the pawn trajectory and its neighbouring file differ. -/
theorem paths (v : valid l = true) :
    l.p ≠ l.q ∧ mid l ≠ l.p ∧ mid l ≠ l.q ∧ land l ≠ l.p ∧ land l ≠ l.q ∧
    file l.p = file (land l) ∧ rank (land l) ≠ lastRank l.c := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,shift_eq] at v
  rcases v with ⟨⟨⟨h,a⟩,d⟩,g⟩
  rcases fwd_cases l.c with e|e <;> simp only [e.2] at * <;>
    simp only [file,rank,Fin.ext_iff,ne_eq] at * <;> omega

/-- Exclude kings on the traversed squares as well as attacks in the predecessor. -/
theorem mask_iff (v : valid l = true) : Has (mask l) w b ↔
    (Fit l w b ∧ Clear l w b) ∧ (w ≠ mid l ∧ b ≠ mid l) ∧
      (w ≠ land l ∧ b ≠ land l) := by
  simp only [mask,hit_diff,quiet_iff (paths v).1,hit_or,excl,not_or]

/-- Realise the double step, including setting the target, for every surviving bit. -/
theorem advance (v : valid l = true) (bit : Has (mask l) w b)
    (hr : Reachable (pos l w b false)) : Reachable (target l w b) := by
  obtain ⟨⟨f,c⟩,⟨wm,bm⟩,wl,bl⟩ := (mask_iff v).mp bit
  obtain ⟨_,mp,mq,dp,dq,ff,lr⟩ := paths v
  have g : Fit (after l) w b := ⟨f.sep,dq,wl,bl,f.wq,f.bq⟩
  have safe : kingSafe (board (after l) w b) l.c = true := by
    apply Low.kingSafe_of _ _ w
    · intro i hi
      have a := occupants hi
      simpa [after,(opp_ne l.c).symm] using a
    rw [Bool.eq_false_iff]
    intro ha
    obtain ⟨s,hs⟩ := attacked_iff.mp ha
    obtain ⟨k,hk,_⟩ := atkFrom_spec hs
    rw [from_eq _ hk] at hs
    have a := occupants hk
    simp [after,opp_ne] at a
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Bool.noConfusion (hs.symm.trans (far_safe f.sep _ _).1)
    · exact Bool.noConfusion (hs.symm.trans c.2)
  have free : board l w b (mid l) = none := by
    simp [board,setSq,bare,mp,mq,wm.symm,bm.symm]
  have dst : board l w b (land l) = none := by
    simp [board,setSq,bare,dp,dq,wl.symm,bl.symm]
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at v
  obtain ⟨⟨⟨r,a⟩,d⟩,side⟩ := v
  let m : Move := ⟨l.p,land l,none⟩
  let u := pos l w b false
  have ps : pseudoLegal u m = true := by
    simp [pseudoLegal,u,pos,m,f.pawn,pawnOk,lr,r,d,dst,a,free]
  have eq : moveBoard u m = board (after l) w b := by
    simp only [moveBoard,u,pos,m,f.pawn,ff,bne_self_eq_false,Bool.and_false,
      Bool.false_and,Bool.false_eq_true,↓reduceIte]
    funext i
    by_cases hp : i = l.p
    · simp [hp,board,setSq,bare,after,f.pq,f.wp.symm,f.bp.symm,dp.symm]
    by_cases hd : i = land l
    · simp [hd,board,setSq,after,dq]
    simp [board,setSq,after,hp,hd]
  have adj : ([(1,0),(-1,0)] : List (Int × Int)).any (fun z =>
      (shift (land l) z).any fun i => board l w b i == some ⟨l.c.opp,.pawn⟩) = true := by
    rcases side with h|h <;> simp [h,otherPawn]
  have e : apply u m = target l w b := by
    rw [apply,eq]
    simp [target,newEp,u,pos,m,f.pawn,d,adj,a,newCastling,Low.noC]
  rw [← e]
  exact .step hr (by rw [legal,ps,eq]; exact safe)

end Chess.Few.Four
