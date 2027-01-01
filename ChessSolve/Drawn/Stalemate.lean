import ChessSolve.Drawn.Region
import ChessSolve.Game

namespace Chess.Drawn
open Chess.Reg Chess.Low

/-- The upper ranks may contain any number of white non-pawn pieces. -/
def upper (b : Board) : Prop := ∀ s, s ∈ top → cod (b s) ∈ [0,2,3,4,5]

def lower (k : Bool) (b : Board) : Prop := ∀ s, s ∉ top → b s = floorBoard k s

def finish (b : Board) : Position :=
  ⟨setSq b 18 (some ⟨.white, .bishop⟩), .black, noC, none⟩

def finalMask (k : Bool) : Abs := fun s =>
  if 24 ≤ s.val then 61 else 2 ^ cod ((finish (floorBoard k)).board s)

/-- The c3 bishop and the material above the third rank cannot give check. -/
theorem bothSafe {k b} (lo : lower k b) (up : upper b) (c : Color) :
    kingSafe (finish b).board c = true := by
  apply safeA_sound (A := finalMask k) _ (by cases k <;> decide +kernel)
  intro s
  unfold finalMask
  split
  · rename_i h
    have ne : s ≠ 18 := by intro e; subst e; contradiction
    simp only [finish, setSq, ne, ite_false]
    exact (show ∀ i ∈ [0,2,3,4,5], Nat.testBit 61 i = true by decide) _ (up s ((top_iff s).mpr h))
  · rename_i h
    simp only [finish, setSq, lo s (mt (top_iff s).mp h), Nat.testBit_two_pow_self]

/-- The knight can be taken on c3 after the rearrangement. -/
theorem Target.capture {i b} (h : Target i b) (seed : Seed i) (size : Fits i) : Reachable (finish b) := by
  let p := Position.mk (Reg.put tempo b false false) .white noC none
  let m : Move := ⟨11,18,none⟩
  have x : p.board 11 = some ⟨.white,.bishop⟩ := by simp [p,Reg.put,tempo,Tm.w,Tm.b,setSq]
  have y : p.board 18 = some ⟨.black,.knight⟩ := by simp [p,Reg.put,tempo,Tm.b,setSq]
  have ps : pseudoLegal p m = true := by
    have g : slideOk p.board bishopDirs 11 18 = true :=
      slide_mono (f := Reg.full) (by simp [Reg.full]) (by decide +kernel)
    simp only [m,pseudoLegal,x,y,g]
    rfl
  have mb : moveBoard p m = (finish b).board := by
    simp only [moveBoard,m,x]
    funext s
    by_cases a : s = 18
    · simp [a,finish,setSq]
    by_cases d : s = 11
    · subst s
      have z : b 11 = none := by rw [h.off 11 (by decide +kernel)]; cases i.knight <;> rfl
      simp [finish,setSq,z]
    simp [finish,setSq,p,Reg.put,tempo,Tm.b,Tm.w,a,d]
  have hl : legal p m = true := by
    rw [legal,ps,mb]
    exact bothSafe h.off (fun _ => h.upper) .white
  have e : apply p m = finish b := by
    have ep : newEp p m = none := by simp [newEp,m,x]
    rw [apply,mb,ep]
    rfl
  rw [← e]
  exact Reachable.step (h.reach seed size false false .white) hl

/-- Only a1, a2 and c2 can supply Black's move. -/
theorem sources {k b} (lo : lower k b) (up : upper b) {s j}
    (e : (finish b).board s = some ⟨.black,j⟩) :
    (s = 0 ∧ j = .king) ∨ ((s = 8 ∨ s = 10) ∧ j = .pawn) := by
  by_cases hs : s ∈ top
  · have ne : s ≠ 18 := by rintro rfl; revert hs; decide +kernel
    simp only [finish,setSq,ne,ite_false] at e
    have a := up s hs
    rw [e] at a
    exfalso; cases j <;> revert a <;> decide
  · have a : ∀ t : Sq, ∀ j : Kind, (finish (floorBoard k)).board t = some ⟨.black,j⟩ →
        (t = 0 ∧ j = .king) ∨ ((t = 8 ∨ t = 10) ∧ j = .pawn) := by
      intro t j
      cases k <;> cases j <;> revert t <;> decide +kernel
    apply a
    simpa only [finish,setSq,lo s hs] using e

/-- Both pawns are blocked by kings. The white king covers b1 and b2. -/
theorem stuck {k b} (lo : lower k b) (up : upper b) (m : Move) : legal (finish b) m = false := by
  have atSq (s : Sq) (hs : s ∉ top) : (finish b).board s = (finish (floorBoard k)).board s := by
    simp only [finish,setSq,lo s hs]
  have a : (finish b).board 0 = some ⟨.black,.king⟩ := by
    rw [atSq 0 (by decide +kernel)]; cases k <;> rfl
  have w : (finish b).board 2 = some ⟨.white,.king⟩ := by
    rw [atSq 2 (by decide +kernel)]; cases k <;> rfl
  have u : (finish b).board 1 = none := by
    rw [atSq 1 (by decide +kernel)]; cases k <;> rfl
  have v : (finish b).board 3 = none := by
    rw [atSq 3 (by decide +kernel)]; cases k <;> rfl
  have z : (finish b).board 8 = some ⟨.black,.pawn⟩ := by
    rw [atSq 8 (by decide +kernel)]; cases k <;> rfl
  obtain ⟨s,d,r⟩ := m
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [legal,Bool.and_eq_true] at h
  obtain ⟨ps,ks⟩ := h
  simp only [pseudoLegal] at ps
  cases e : (finish b).board s with
  | none => simp [e] at ps
  | some q =>
    obtain ⟨c,k⟩ := q
    cases c with
    | white => simp only [e,Bool.and_eq_true] at ps; exact Bool.false_ne_true ps.1.1
    | black =>
      simp only [e,Bool.and_eq_true] at ps
      rcases sources lo up e with ⟨rfl,rfl⟩ | ⟨rfl | rfl,rfl⟩
      · simp only [Bool.and_eq_true] at ps
        have g : (kingDirs.any fun t => shift 0 t == some d) = true := by
          have t := ps.2.2
          rw [Bool.or_eq_true] at t
          exact t.resolve_right (by simp [isCastle,file])
        have pr := beq_iff_eq.mp ps.2.1
        subst r
        have opts : ∀ t : Sq, (kingDirs.any fun j => shift 0 j == some t) = true →
            t = 1 ∨ t = 8 ∨ t = 9 := by decide +kernel
        have lose (t : Sq) (h1 : t ≠ 2) (h2 : (kingDirs.any fun j => shift t j == some 2) = true)
            (safe : kingSafe (moveBoard (finish b) ⟨0,t,none⟩) .black = true) : False := by
          let f := moveBoard (finish b) ⟨0,t,none⟩
          have ft : f t = some ⟨.black,.king⟩ := by
            simp [f,moveBoard,a,show file 0 ≠ 4 by decide,setSq]
          have fw : f 2 = some ⟨.white,.king⟩ := by
            simp [f,moveBoard,a,show file 0 ≠ 4 by decide,setSq,Ne.symm h1,w]
          obtain ⟨j,hj,he⟩ := List.any_eq_true.mp h2
          have att : attacked f .white t = true := by
            simp only [attacked,Bool.or_eq_true,List.any_eq_true]
            exact .inl (.inl (.inl (.inr ⟨j,hj,by simp [beq_iff_eq.mp he,fw]⟩)))
          have bad := List.all_eq_true.mp safe t (List.mem_finRange _)
          change (f t != some ⟨.black,.king⟩ || !attacked f .white t) = true at bad
          simp [ft,att] at bad
        rcases opts d g with rfl | rfl | rfl
        · exact lose 1 (by decide) (by decide +kernel) ks
        · simp [z] at ps
        · exact lose 9 (by decide) (by decide +kernel) ks
      all_goals
        have pawn := ps.2
        simp only [pawnOk,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at pawn
        rcases pawn.2 with ((⟨h1,h2⟩ | h1) | ⟨h1 | h1,h2⟩)
        · first | change some (0 : Sq) = some d at h1 | change some (2 : Sq) = some d at h1
          cases h1
          first | exact (by rw [a] at h2; cases h2) | exact (by rw [w] at h2; cases h2)
        · exact (show rank _ ≠ pawnRank .black from by decide) h1.1.1.1
        · first | change some (1 : Sq) = some d at h1 | change some (3 : Sq) = some d at h1
          cases h1
          rcases h2 with h2 | h2
          · first | rw [u] at h2 | rw [v] at h2
            cases h2
          · cases h2
        · first | change none = some d at h1; cases h1
                | change some (1 : Sq) = some d at h1
                  cases h1
                  rw [u] at h2
                  rcases h2 with h2 | h2 <;> cases h2

/-- Stalemate refutes every possible last rule of a winning derivation. -/
theorem drawn {k b} (lo : lower k b) (up : upper b) (c : Color) : ¬ Wins c (finish b) := by
  intro win
  cases win with
  | mate _ hm => exact Bool.false_ne_true (hm.2.symm.trans (bothSafe lo up _))
  | move _ hl _ => rw [stuck lo up] at hl; cases hl
  | reply _ he _ => obtain ⟨m,hl⟩ := he; rw [stuck lo up] at hl; cases hl

end Chess.Drawn
