import ChessBound.Few.Four.Grid.MaskSpec

namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def hidden (s : Nat) : Nat :=
  cup (fun z : Nat => force z fun z => cup (fun q => Nat.pow 2 (Nat.add (Nat.mul 64 z) q)) (btw z s)) (List.range 64)
noncomputable def hidden' (s : Nat) : Nat :=
  cup (fun q : Nat => force q fun q => cup (fun z => Nat.pow 2 (Nat.add (Nat.mul 64 z) q)) (beyond s q)) (List.range 64)

theorem hidden_eq : ∀ s : Sq, hidden s.val = hidden' s.val := by decide +kernel

theorem beyond_lt : ∀ s q : Sq, (beyond s.val q.val).all (fun z => Nat.ble (z+1) 64) = true := by
  decide +kernel

theorem btw_lt : ∀ s q : Sq, (btw s.val q.val).all (fun z => Nat.ble (z+1) 64) = true := by
  decide +kernel

theorem btw_ends : ∀ z s : Sq, (btw z.val s.val).contains z.val = false ∧
    (btw z.val s.val).contains s.val = false ∧
    (btw z.val s.val).all (fun i => (btw s.val z.val).contains i) = true := by decide +kernel

end Chess.Few.Four.Grid
