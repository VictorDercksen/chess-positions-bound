import ChessBound.Few.Four.Grid.MaskSpec

/-! The squares between two others, checked against the rays in the rules. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem btw_ok : ∀ z : Sq, ∀ d ∈ kingDirs, ∀ s ∈ ray z d,
    ((ray z d).takeWhile (· != s)).map Fin.val = btw z.val s.val := by decide +kernel

theorem btw_leap : ∀ c ∈ [Color.white,.black], ∀ z s : Sq,
    (check (fun _ => none) c .knight z s || check (fun _ => none) c .pawn z s) = true →
    btw z.val s.val = [] := by decide +kernel

end Chess.Few.Four.Grid
