import ChessBound.HomePawns.Flood

/-! The all-rights component needs 21 half-steps. After seeding from
earlier components, six suffice everywhere else. Check small groups
serially to bound the memory used by kernel reduction. -/
set_option Elab.async false
namespace Chess.HomePawns.Bits
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

def groupId (k : Fin 20) (i : Fin 4) : RookId := ⟨4*k.val+i.val+1, by omega⟩
def passes (k : Fin 20) := (List.finRange 4).all fun i => verify (groupId k i) 6

theorem first : verify 0 21 = true := by decide +kernel

theorem groups (k : Fin 20) : passes k = true := by
  have cases' : ∀ j : Fin 20, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
      j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨
      j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by decide
  rcases cases' k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

theorem coverage (r : RookId) : ∃ n, verify r n = true := by
  by_cases h : r = 0
  · exact ⟨21,h.symm ▸ first⟩
  let k : Fin 20 := ⟨(r.val-1)/4,by omega⟩
  let i : Fin 4 := ⟨(r.val-1)%4,by omega⟩
  have e : groupId k i = r := by
    apply Fin.ext
    change 4*((r.val-1)/4)+(r.val-1)%4+1 = r.val
    rw [Nat.div_add_mod,Nat.sub_add_cancel (Nat.pos_of_ne_zero (fun eq => h (Fin.ext eq)))]
  rw [← e]
  exact ⟨6,List.all_eq_true.mp (groups k) i (List.mem_finRange i)⟩

end Chess.HomePawns.Bits
