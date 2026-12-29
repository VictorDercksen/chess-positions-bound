import ChessBound.R6TabTy
/-! # Kernel checks for the letters of `M`: two marked men, all types of patterns but `bO` (generated list) -/

namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem p0A : chkP0 cmA = true := by decide +kernel
theorem monoA : chkMonoP cmA = true := by decide +kernel
theorem fA0 : chkF (cfP cmA) 0 = true := by decide +kernel
theorem fA1 : chkF (cfP cmA) 1 = true := by decide +kernel
theorem fA2 : chkF (cfP cmA) 2 = true := by decide +kernel
theorem fA3 : chkF (cfP cmA) 3 = true := by decide +kernel
theorem fA4 : chkF (cfP cmA) 4 = true := by decide +kernel
theorem fA5 : chkF (cfP cmA) 5 = true := by decide +kernel
theorem fA6 : chkF (cfP cmA) 6 = true := by decide +kernel
theorem fA7 : chkF (cfP cmA) 7 = true := by decide +kernel
theorem fA8 : chkF (cfP cmA) 8 = true := by decide +kernel
theorem fA9 : chkF (cfP cmA) 9 = true := by decide +kernel
theorem fA10 : chkF (cfP cmA) 10 = true := by decide +kernel
theorem fA11 : chkF (cfP cmA) 11 = true := by decide +kernel
theorem fA12 : chkF (cfP cmA) 12 = true := by decide +kernel
theorem fA13 : chkF (cfP cmA) 13 = true := by decide +kernel
theorem fA14 : chkF (cfP cmA) 14 = true := by decide +kernel
theorem fA15 : chkF (cfP cmA) 15 = true := by decide +kernel
theorem fAA : ∀ F < 16, chkF (cfP cmA) F = true := by
  intro F hF
  match F, hF with
  | 0, _ => exact fA0
  | 1, _ => exact fA1
  | 2, _ => exact fA2
  | 3, _ => exact fA3
  | 4, _ => exact fA4
  | 5, _ => exact fA5
  | 6, _ => exact fA6
  | 7, _ => exact fA7
  | 8, _ => exact fA8
  | 9, _ => exact fA9
  | 10, _ => exact fA10
  | 11, _ => exact fA11
  | 12, _ => exact fA12
  | 13, _ => exact fA13
  | 14, _ => exact fA14
  | 15, _ => exact fA15
  | n + 16, h => exact absurd h (by omega)
theorem sA0 : chkU2 cmA 4000 14 tyA 0 = true := by decide +kernel
theorem sA1 : chkU2 cmA 4000 14 tyA 1 = true := by decide +kernel
theorem sA2 : chkU2 cmA 4000 14 tyA 2 = true := by decide +kernel
theorem sA3 : chkU2 cmA 4000 14 tyA 3 = true := by decide +kernel
theorem sA4 : chkU2 cmA 4000 14 tyA 4 = true := by decide +kernel
theorem sA5 : chkU2 cmA 4000 14 tyA 5 = true := by decide +kernel
theorem sA6 : chkU2 cmA 4000 14 tyA 6 = true := by decide +kernel
theorem sA7 : chkU2 cmA 4000 14 tyA 7 = true := by decide +kernel
theorem sA8 : chkU2 cmA 4000 14 tyA 8 = true := by decide +kernel
theorem sA9 : chkU2 cmA 4000 14 tyA 9 = true := by decide +kernel
theorem sA10 : chkU2 cmA 4000 14 tyA 10 = true := by decide +kernel
theorem sA11 : chkU2 cmA 4000 14 tyA 11 = true := by decide +kernel
theorem sA12 : chkU2 cmA 4000 14 tyA 12 = true := by decide +kernel
theorem sA13 : chkU2 cmA 4000 14 tyA 13 = true := by decide +kernel
theorem sA14 : chkU2 cmA 4000 14 tyA 14 = true := by decide +kernel
theorem sA15 : chkU2 cmA 4000 14 tyA 15 = true := by decide +kernel
theorem sA16 : chkU2 cmA 4000 14 tyA 16 = true := by decide +kernel
theorem sAA : ∀ u < 17, chkU2 cmA 4000 14 tyA u = true := by
  intro u hu
  match u, hu with
  | 0, _ => exact sA0
  | 1, _ => exact sA1
  | 2, _ => exact sA2
  | 3, _ => exact sA3
  | 4, _ => exact sA4
  | 5, _ => exact sA5
  | 6, _ => exact sA6
  | 7, _ => exact sA7
  | 8, _ => exact sA8
  | 9, _ => exact sA9
  | 10, _ => exact sA10
  | 11, _ => exact sA11
  | 12, _ => exact sA12
  | 13, _ => exact sA13
  | 14, _ => exact sA14
  | 15, _ => exact sA15
  | 16, _ => exact sA16
  | n + 17, h => exact absurd h (by omega)

end Chess.R5.T.Typ
