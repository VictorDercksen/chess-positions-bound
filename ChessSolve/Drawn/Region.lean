import ChessSolve.Drawn.Opening
import ChessBound.RegMain
import ChessBound.RegC6

/-! A region of forty squares. The two black pawns, the rook on b2 and
the shuttling bishop shield the kings from every slider in the region. -/
namespace Chess.Drawn
open Chess.Reg Chess.Low

def windows : List Node :=
  [(36, 28, sd 36 28), (32, 24, sd 32 24), (28, 27, sd 28 27),
   (27, 26, sd 27 26), (26, 25, sd 26 25), (25, 24, sd 25 24), (24, 24, cells 24)]

def top := reg windows
def tempo : Tm := ⟨11, 20, .bishop, 18, 1, .knight⟩
def floorBoard : Board := (dec 0x7470000060c).board
def mask : Abs := fun s => if 24 ≤ s.val then FULL else 2 ^ cod (floorBoard s)
def start : Board := setSq (setSq (dec pos144).board 11 none) 18 none
def inventory (b : Board) (l : List Sq) := l.map fun s => ccod (b s) s

/-- The sliding windows form a connected region. -/
theorem connected : okN windows = true := by decide +kernel

/-- Membership is just the rank cutoff. -/
theorem top_iff : ∀ s : Sq, s ∈ top ↔ 24 ≤ s.val := by decide +kernel

/-- The original region theorem permits arbitrary sliders and knights here. -/
theorem env : Env Reachable tempo mask 6 3 :=
  ⟨QC.reachable, by decide +kernel, by decide +kernel, hw63, rfl, by decide⟩

/-- Both phases of the bishop are reached with the knight on c3. -/
theorem beginPlay : R Reachable tempo start := by
  have hm : Mem mask start := by unfold Mem; decide +kernel
  refine R.of_two QC.reachable env.hT (safeT_ks env.hA hm) (safeT_free env.hA hm) ?_ ?_
  · rw [show Position.mk (put tempo start false false) .white noC none = dec pos144
      from eq_of_same (by decide +kernel)]
    exact play144
  · rw [show Position.mk (put tempo start true false) .white noC none = dec pos148
      from eq_of_same (by decide +kernel)]
    exact play148

/-- A target has the fixed lower three ranks and the same material by bishop colour. -/
structure Target (b : Board) : Prop where
  off : ∀ s, s ∉ top → b s = floorBoard s
  perm : (inventory b top).Perm (inventory start top)

/-- The seeded inventory consists of white pieces and spaces. -/
theorem contents : inventory start top |>.Perm
    ([3,19,5,5,5,5,2,2,2,2,4,4,4] ++ List.replicate 27 0) := by decide +kernel

/-- No black piece, king or pawn can be introduced by the permutation. -/
theorem Target.upper {b} (h : Target b) {s} (hs : s ∈ top) :
    cod (b s) ∈ [0,2,3,4,5] := by
  have a := (h.perm.trans contents).subset (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have ok : ∀ p : Option Piece, ∀ e : Bool,
      cod p + (if isB p && !e then 16 else 0) ∈
      ([3,19,5,5,5,5,2,2,2,2,4,4,4] ++ List.replicate 27 0) → cod p ∈ [0,2,3,4,5] := by
    rintro (_ | ⟨c,k⟩) e
    · simp [cod]
    cases c <;> cases k <;> cases e <;> decide
  exact ok _ _ a

/-- Every counted board satisfies the mask used in the transport proof. -/
theorem Target.mem {b} (h : Target b) : Mem mask b := by
  intro s
  unfold mask
  split
  · rename_i he
    exact (show ∀ i ∈ [0,2,3,4,5], FULL.testBit i = true by decide) _ (h.upper ((top_iff s).mpr he))
  · rename_i he
    rw [h.off s (mt (top_iff s).mp he)]
    simp [Nat.testBit_two_pow_self]

/-- Rearrangements preserve every count used by the region theorem. -/
theorem Target.same {b} (h : Target b) (g : Nat → Bool) : cg b g top = cg start g top := by
  have a := h.perm.countP_eq g
  simp only [inventory, List.countP_map] at a
  exact a

/-- Among two disjoint windows at least one has at most six of the thirteen men. -/
theorem Target.room {b} (h : Target b) : ∃ o, o ∈ wins windows ∧ men b (cells o) ≤ 6 := by
  have total : men b top = 13 := by rw [men_cg,h.same]; decide +kernel
  have le : men b (cells 24 ++ cells 28) ≤ men b top :=
    countP_sub _ (by decide +kernel) (by decide +kernel)
  unfold Reg.men at le
  rw [List.countP_append] at le
  by_cases a : men b (cells 24) ≤ 6
  · exact ⟨24, by decide, a⟩
  · refine ⟨28, by decide, ?_⟩
    unfold Reg.men at *
    omega

/-- Both the source and the target have room for the region moves. -/
theorem Target.context {b} (h : Target b) : Ctx mask 3 top [] b := by
  refine ⟨h.mem, fun e => ?_, by simp⟩
  rw [bis_cg, h.same]
  cases e <;> decide +kernel

/-- Transport either phase of both tempo pieces to any target. -/
theorem Target.reach {b} (h : Target b) : R Reachable tempo b := by
  have a : Target start := ⟨by decide +kernel, List.Perm.refl _⟩
  have t : Two mask 6 3 top [] (wins windows) start b :=
    ⟨a.context, h.context, a.room, h.room, by simp, fun s hs =>
      (a.off s hs).trans (h.off s hs).symm, fun g => (h.same g).symm⟩
  exact (region env connected (fun s hs => ite_eq_left ((top_iff s).mp hs)) t).mp beginPlay

end Chess.Drawn
