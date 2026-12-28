import ChessBound.R6TabTy
/-! # Kernel checks for the letters of `M`: two marked men, pattern `bO` (generated list) -/

namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem p0B : chkP0 cmB = true := by decide +kernel
theorem monoB : chkMonoP cmB = true := by decide +kernel
theorem fB0 : chkF (cfP cmB) 0 = true := by decide +kernel
theorem fB1 : chkF (cfP cmB) 1 = true := by decide +kernel
theorem fB2 : chkF (cfP cmB) 2 = true := by decide +kernel
theorem fB3 : chkF (cfP cmB) 3 = true := by decide +kernel
theorem fB4 : chkF (cfP cmB) 4 = true := by decide +kernel
theorem fB5 : chkF (cfP cmB) 5 = true := by decide +kernel
theorem fB6 : chkF (cfP cmB) 6 = true := by decide +kernel
theorem fB7 : chkF (cfP cmB) 7 = true := by decide +kernel
theorem fB8 : chkF (cfP cmB) 8 = true := by decide +kernel
theorem fB9 : chkF (cfP cmB) 9 = true := by decide +kernel
theorem fB10 : chkF (cfP cmB) 10 = true := by decide +kernel
theorem fB11 : chkF (cfP cmB) 11 = true := by decide +kernel
theorem fB12 : chkF (cfP cmB) 12 = true := by decide +kernel
theorem fB13 : chkF (cfP cmB) 13 = true := by decide +kernel
theorem fB14 : chkF (cfP cmB) 14 = true := by decide +kernel
theorem fB15 : chkF (cfP cmB) 15 = true := by decide +kernel
theorem fAB : ∀ F < 16, chkF (cfP cmB) F = true := by
  intro F hF
  match F, hF with
  | 0, _ => exact fB0
  | 1, _ => exact fB1
  | 2, _ => exact fB2
  | 3, _ => exact fB3
  | 4, _ => exact fB4
  | 5, _ => exact fB5
  | 6, _ => exact fB6
  | 7, _ => exact fB7
  | 8, _ => exact fB8
  | 9, _ => exact fB9
  | 10, _ => exact fB10
  | 11, _ => exact fB11
  | 12, _ => exact fB12
  | 13, _ => exact fB13
  | 14, _ => exact fB14
  | 15, _ => exact fB15
  | n + 16, h => exact absurd h (by omega)
theorem sB0 : chkU2 cmB 1 14 tyB 0 = true := by decide +kernel
theorem sB1 : chkU2 cmB 1 14 tyB 1 = true := by decide +kernel
theorem sB2 : chkU2 cmB 1 14 tyB 2 = true := by decide +kernel
theorem sB3 : chkU2 cmB 1 14 tyB 3 = true := by decide +kernel
theorem sB4 : chkU2 cmB 1 14 tyB 4 = true := by decide +kernel
theorem sB5 : chkU2 cmB 1 14 tyB 5 = true := by decide +kernel
theorem sB6 : chkU2 cmB 1 14 tyB 6 = true := by decide +kernel
theorem sB7 : chkU2 cmB 1 14 tyB 7 = true := by decide +kernel
theorem sB8 : chkU2 cmB 1 14 tyB 8 = true := by decide +kernel
theorem sB9 : chkU2 cmB 1 14 tyB 9 = true := by decide +kernel
theorem sB10 : chkU2 cmB 1 14 tyB 10 = true := by decide +kernel
theorem sB11 : chkU2 cmB 1 14 tyB 11 = true := by decide +kernel
theorem sB12 : chkU2 cmB 1 14 tyB 12 = true := by decide +kernel
theorem sB13 : chkU2 cmB 1 14 tyB 13 = true := by decide +kernel
theorem sB14 : chkU2 cmB 1 14 tyB 14 = true := by decide +kernel
theorem sB15 : chkU2 cmB 1 14 tyB 15 = true := by decide +kernel
theorem sB16 : chkU2 cmB 1 14 tyB 16 = true := by decide +kernel
theorem sAB : ∀ u < 17, chkU2 cmB 1 14 tyB u = true := by
  intro u hu
  match u, hu with
  | 0, _ => exact sB0
  | 1, _ => exact sB1
  | 2, _ => exact sB2
  | 3, _ => exact sB3
  | 4, _ => exact sB4
  | 5, _ => exact sB5
  | 6, _ => exact sB6
  | 7, _ => exact sB7
  | 8, _ => exact sB8
  | 9, _ => exact sB9
  | 10, _ => exact sB10
  | 11, _ => exact sB11
  | 12, _ => exact sB12
  | 13, _ => exact sB13
  | 14, _ => exact sB14
  | 15, _ => exact sB15
  | 16, _ => exact sB16
  | n + 17, h => exact absurd h (by omega)

end Chess.R5.T.Typ
