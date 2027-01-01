import ChessBound.LowGame
import ChessBound.RegMain
import ChessBound.RegC6

/-! A region of forty squares. The two black pawns, the guard on b2 and
the shuttling bishop shield the kings from every slider in the region. -/
namespace Chess.Drawn
open Chess.Reg Chess.Low

def windows : List Node :=
  [(36, 28, sd 36 28), (32, 24, sd 32 24), (28, 27, sd 28 27),
   (27, 26, sd 27 26), (26, 25, sd 26 25), (25, 24, sd 25 24), (24, 24, cells 24)]

def top := reg windows
def tempo : Tm := ⟨11, 20, .bishop, 18, 1, .knight⟩
/-- The guard on b2 and the counts of queens, knights and rooks above rank three. -/
structure Key where
  knight : Bool
  q : Nat
  n : Nat
  r : Nat
  deriving DecidableEq, BEq, Repr

def material (i : Key) (m : Nat) :=
  List.replicate 1 3 ++ (List.replicate 1 19 ++ (List.replicate i.q 5 ++
    (List.replicate i.n 2 ++ (List.replicate i.r 4 ++ List.replicate m 0))))

def floorBoard (k : Bool) : Board := (dec (if k then 0x7270000060c else 0x7470000060c)).board
def mask (k : Bool) : Abs := fun s => if 24 ≤ s.val then FULL else 2 ^ cod (floorBoard k s)
def inventory (b : Board) (l : List Sq) := l.map fun s => ccod (b s) s

/-- The sliding windows form a connected region. -/
theorem connected : okN windows = true := by decide +kernel

/-- Membership is just the rank cutoff. -/
theorem top_iff : ∀ s : Sq, s ∈ top ↔ 24 ≤ s.val := by decide +kernel

/-- The original region theorem permits arbitrary sliders and knights here. -/
theorem env (k : Bool) : Env Reachable tempo (mask k) 6 3 :=
  ⟨QC.reachable, by decide +kernel, by cases k <;> decide +kernel, hw63, rfl, by decide⟩

structure Target (i : Key) (b : Board) : Prop where
  off : ∀ s, s ∉ top → b s = floorBoard i.knight s
  perm : (inventory b top).Perm (material i 27)

def Seed (i : Key) := ∃ b, Target i b ∧ R Reachable tempo b

variable {i : Key}

/-- No black piece, king or pawn can be introduced by the permutation. -/
theorem Target.upper {b} (h : Target i b) {s} (hs : s ∈ top) :
    cod (b s) ∈ [0,2,3,4,5] := by
  have a := h.perm.subset (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have ok : ∀ p : Option Piece, ∀ e : Bool,
      cod p + (if isB p && !e then 16 else 0) ∈ [3,19,5,2,4,0] → cod p ∈ [0,2,3,4,5] := by
    rintro (_ | ⟨c,k⟩) e
    · simp [cod]
    cases c <;> cases k <;> cases e <;> decide
  apply ok (b s) (dk s)
  change ccod (b s) s ∈ _
  simp [material] at a
  simp
  grind

/-- Every counted board satisfies the mask used in the transport proof. -/
theorem Target.mem {b} (h : Target i b) : Mem (mask i.knight) b := by
  intro s
  unfold mask
  split
  · rename_i he
    exact (show ∀ i ∈ [0,2,3,4,5], FULL.testBit i = true by decide) _ (h.upper ((top_iff s).mpr he))
  · rename_i he
    rw [h.off s (mt (top_iff s).mp he)]
    simp [Nat.testBit_two_pow_self]

/-- Rearrangements preserve every count used by the region theorem. -/
theorem Target.same {b} (h : Target i b) (g : Nat → Bool) : cg b g top = (material i 27).countP g := by
  have a := h.perm.countP_eq g
  simp only [inventory, List.countP_map] at a
  exact a

/-- Among two disjoint windows at least one has at most six of the thirteen men. -/
theorem Target.room {b} (h : Target i b) (small : (material i 27).countP gMan = 13) : ∃ o, o ∈ wins windows ∧ men b (cells o) ≤ 6 := by
  have total : men b top = 13 := by rw [men_cg,h.same,small]
  have le : men b (cells 24 ++ cells 28) ≤ men b top :=
    countP_sub _ (by decide +kernel) (by decide +kernel)
  unfold Reg.men at le
  rw [List.countP_append] at le
  by_cases a : men b (cells 24) ≤ 6
  · exact ⟨24, by decide, a⟩
  · refine ⟨28, by decide, ?_⟩
    unfold Reg.men at *
    omega

/-- The material bounds needed for the two window hypotheses. -/
def Fits (i : Key) := (material i 27).countP gMan = 13 ∧
  ∀ e : Bool, (material i 27).countP (gBis e) ≤ 3

instance (i : Key) : Decidable (Fits i) := by unfold Fits; infer_instance

/-- Transport both phases of both tempo pieces to any target. -/
theorem Target.reach {b} (h : Target i b) (seed : Seed i) (size : Fits i) :
    R Reachable tempo b := by
  obtain ⟨x,a,rx⟩ := seed
  have ctx : ∀ f, Target i f → Ctx (mask i.knight) 3 top [] f := by
    intro f t
    refine ⟨t.mem, fun e => ?_, by simp⟩
    rw [bis_cg,t.same]
    exact size.2 e
  have t : Two (mask i.knight) 6 3 top [] (wins windows) x b :=
    ⟨ctx x a, ctx b h, a.room size.1, h.room size.1, by simp, fun s hs =>
      (a.off s hs).trans (h.off s hs).symm, fun g => (a.same g).trans (h.same g).symm⟩
  exact (region (env i.knight) connected (fun s hs => ite_eq_left ((top_iff s).mp hs)) t).mp rx

def stripTempo (n : Nat) : Board := setSq (setSq (dec n).board 11 none) 18 none

/-- Two explicit games supply the phases needed by the tempo lemma. -/
theorem seedOf {n m : Nat} (h : Reachable (dec n)) (h' : Reachable (dec m))
    (off : ∀ s : Sq, s ∉ top → stripTempo n s = floorBoard i.knight s)
    (perm : (inventory (stripTempo n) top).Perm (material i 27))
    (a : same ⟨put tempo (stripTempo n) false false, .white, noC, none⟩ (dec n) = true)
    (b : same ⟨put tempo (stripTempo n) true false, .white, noC, none⟩ (dec m) = true) :
    Seed i := by
  have t : Target i (stripTempo n) := ⟨off,perm⟩
  have e := env i.knight
  refine ⟨_,t,R.of_two QC.reachable e.hT (safeT_ks e.hA t.mem) (safeT_free e.hA t.mem) ?_ ?_⟩
  · rwa [eq_of_same a]
  · rwa [eq_of_same b]

end Chess.Drawn
