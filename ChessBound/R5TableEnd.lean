import ChessBound.R5Table
import ChessBound.R5TableBadK
import ChessBound.R5SymK
/-!
# The two results on the table of constants, and how to use them

* `table_ok : TableOK2 hh Sc` and `pair_card_hh` (in `R5Table`);
* `bad_card`: the boards with a bad shape;
* `pair_cards`, `bad_cardB`: the same two results in the form of the hypotheses of `R5Total` (`PairCard`, `BadB`).
-/

namespace Chess.R5
open Count T

theorem plain_ok : PlainOK := by
  intro l a b f hn ha hb hfa hfb
  have hlen : (noCls l).length = l.length := by unfold noCls; rw [List.length_map]
  have hm : ∀ x ∈ noCls l, x.m = .n ∧ x.d = .n := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, rfl⟩
  have c0 : ∀ q : Of → Bool, (∀ x, x.m = .n → x.d = .n → q x = false) → (noCls l).countP q = 0 := by
    intro q hq; rw [List.countP_eq_zero]; intro x hx; rw [hq x (hm x hx).1 (hm x hx).2]; decide
  have hF : Few (noCls l) :=
    ⟨by rw [c0 _ fun x h _ => by simp [h]]; omega, by rw [c0 _ fun x h _ => by simp [h]]; omega, by rw [c0 _ fun x h _ => by simp [h]]; omega,
      by rw [c0 _ fun x _ h => by simp [h]]; omega, by rw [c0 _ fun x _ h => by simp [h]]; omega, by rw [c0 _ fun x _ h => by simp [h]]; omega⟩
  have hC : Col (noCls l) := by
    refine ⟨⟨true, fun x hx h => ?_⟩, ⟨true, fun x hx => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩⟩
    · rw [(hm x hx).1] at h; cases h
    · rw [(hm x hx).2] at h; cases h
    · rw [(hm x hx).2] at h; cases h
    · rw [(hm x hx).2] at h; cases h
  have hg : good (noCls l) = true := by
    unfold good
    rw [c0 _ fun x h _ => by simp [h]]; exact Nat.ble_eq_true_of_le (Nat.zero_le _)
  have h := NN_le_cT (noCls l) a b f hF hC hg (by rw [hlen]; exact hn) ha hb hfa hfb
  have hp : ((noCls l).map fun x => W512 x.m x.d).prod = 512 ^ l.length := by
    unfold noCls
    rw [List.map_map]
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm]; exact congrArg (· * 512) (prod512 l)
  rw [hp, hlen] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))
where
  prod512 (l : List Of) : (l.map ((fun x : Of => W512 x.m x.d) ∘ fun x : Of => (⟨.n, .n, x.dark⟩ : Of))).prod = 512 ^ l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.prod_cons, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]; rfl

/-- Boards in normal form, `D`'s king on files a to d, with a bad shape: fewer than `3.72e41`. All boards: 4 times this number. -/
theorem bad_card : CardLE BadHalf 371153683502273185451198050343055734512358 := bad_card' plain_ok

theorem bad_total : 4 * 371153683502273185451198050343055734512358 < 5 * 10 ^ 42 := by decide

/-- The same, in the form that the final theorem uses (`BadB` of `R5Total`). -/
theorem bad_cardB : CardLE (fun b => Half b ∧ ∃ F R df dr, df < 4 ∧ Kg b F R df dr ∧ good (ofl (ub b) F R df dr) = false)
    371153683502273185451198050343055734512358 :=
  bad_card.mono (fun _ h => ⟨h.1.1, h.2⟩) (Nat.le_refl _)

/-- The step from the value function to the number of boards, for all pairs of kings (`PairCard` of `R5Total`). -/
theorem pair_cards : ∀ F R df dr c,
    S (List.range 8) (fun s => VF (Hv hh) (fileAt F R df dr) 8 ⟨0, 0, 0, 0⟩ s) ≤ c * Ew F R df dr → CardLE (Pos F R df dr) (c / Sc) :=
  fun _ _ _ _ _ h => pair_card_hh h

end Chess.R5
