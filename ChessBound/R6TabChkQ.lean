import ChessBound.R6TabTy
/-! # Kernel checks for the letters of `M`: one marked man (generated list) -/

namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem p0Q : chkP0 cmQ = true := by decide +kernel
theorem monoQ : chkMonoP cmQ = true := by decide +kernel
theorem fQ0 : chkF (cfP cmQ) 0 = true := by decide +kernel
theorem fQ1 : chkF (cfP cmQ) 1 = true := by decide +kernel
theorem fQ2 : chkF (cfP cmQ) 2 = true := by decide +kernel
theorem fQ3 : chkF (cfP cmQ) 3 = true := by decide +kernel
theorem fQ4 : chkF (cfP cmQ) 4 = true := by decide +kernel
theorem fQ5 : chkF (cfP cmQ) 5 = true := by decide +kernel
theorem fQ6 : chkF (cfP cmQ) 6 = true := by decide +kernel
theorem fQ7 : chkF (cfP cmQ) 7 = true := by decide +kernel
theorem fQ8 : chkF (cfP cmQ) 8 = true := by decide +kernel
theorem fQ9 : chkF (cfP cmQ) 9 = true := by decide +kernel
theorem fQ10 : chkF (cfP cmQ) 10 = true := by decide +kernel
theorem fQ11 : chkF (cfP cmQ) 11 = true := by decide +kernel
theorem fQ12 : chkF (cfP cmQ) 12 = true := by decide +kernel
theorem fQ13 : chkF (cfP cmQ) 13 = true := by decide +kernel
theorem fQ14 : chkF (cfP cmQ) 14 = true := by decide +kernel
theorem fQ15 : chkF (cfP cmQ) 15 = true := by decide +kernel
theorem fAQ : ∀ F < 16, chkF (cfP cmQ) F = true := by
  intro F hF
  match F, hF with
  | 0, _ => exact fQ0
  | 1, _ => exact fQ1
  | 2, _ => exact fQ2
  | 3, _ => exact fQ3
  | 4, _ => exact fQ4
  | 5, _ => exact fQ5
  | 6, _ => exact fQ6
  | 7, _ => exact fQ7
  | 8, _ => exact fQ8
  | 9, _ => exact fQ9
  | 10, _ => exact fQ10
  | 11, _ => exact fQ11
  | 12, _ => exact fQ12
  | 13, _ => exact fQ13
  | 14, _ => exact fQ14
  | 15, _ => exact fQ15
  | n + 16, h => exact absurd h (by omega)
theorem sQ0 : chkU2 cmQ 1 15 tyQ 0 = true := by decide +kernel
theorem sQ1 : chkU2 cmQ 1 15 tyQ 1 = true := by decide +kernel
theorem sQ2 : chkU2 cmQ 1 15 tyQ 2 = true := by decide +kernel
theorem sQ3 : chkU2 cmQ 1 15 tyQ 3 = true := by decide +kernel
theorem sQ4 : chkU2 cmQ 1 15 tyQ 4 = true := by decide +kernel
theorem sQ5 : chkU2 cmQ 1 15 tyQ 5 = true := by decide +kernel
theorem sQ6 : chkU2 cmQ 1 15 tyQ 6 = true := by decide +kernel
theorem sQ7 : chkU2 cmQ 1 15 tyQ 7 = true := by decide +kernel
theorem sQ8 : chkU2 cmQ 1 15 tyQ 8 = true := by decide +kernel
theorem sQ9 : chkU2 cmQ 1 15 tyQ 9 = true := by decide +kernel
theorem sQ10 : chkU2 cmQ 1 15 tyQ 10 = true := by decide +kernel
theorem sQ11 : chkU2 cmQ 1 15 tyQ 11 = true := by decide +kernel
theorem sQ12 : chkU2 cmQ 1 15 tyQ 12 = true := by decide +kernel
theorem sQ13 : chkU2 cmQ 1 15 tyQ 13 = true := by decide +kernel
theorem sQ14 : chkU2 cmQ 1 15 tyQ 14 = true := by decide +kernel
theorem sQ15 : chkU2 cmQ 1 15 tyQ 15 = true := by decide +kernel
theorem sQ16 : chkU2 cmQ 1 15 tyQ 16 = true := by decide +kernel
theorem sAQ : ∀ u < 17, chkU2 cmQ 1 15 tyQ u = true := by
  intro u hu
  match u, hu with
  | 0, _ => exact sQ0
  | 1, _ => exact sQ1
  | 2, _ => exact sQ2
  | 3, _ => exact sQ3
  | 4, _ => exact sQ4
  | 5, _ => exact sQ5
  | 6, _ => exact sQ6
  | 7, _ => exact sQ7
  | 8, _ => exact sQ8
  | 9, _ => exact sQ9
  | 10, _ => exact sQ10
  | 11, _ => exact sQ11
  | 12, _ => exact sQ12
  | 13, _ => exact sQ13
  | 14, _ => exact sQ14
  | 15, _ => exact sQ15
  | 16, _ => exact sQ16
  | n + 17, h => exact absurd h (by omega)

end Chess.R5.T.Typ
