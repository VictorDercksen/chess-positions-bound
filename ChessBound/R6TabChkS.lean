import ChessBound.R6TabTy
/-! # Kernel checks for the letters of `M`: at most one attacker (generated list) -/

namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem p0S : chkP0 cmS = true := by decide +kernel
theorem monoS : chkMonoP cmS = true := by decide +kernel
theorem fS0 : chkF (cfP cmS) 0 = true := by decide +kernel
theorem fS1 : chkF (cfP cmS) 1 = true := by decide +kernel
theorem fS2 : chkF (cfP cmS) 2 = true := by decide +kernel
theorem fS3 : chkF (cfP cmS) 3 = true := by decide +kernel
theorem fS4 : chkF (cfP cmS) 4 = true := by decide +kernel
theorem fS5 : chkF (cfP cmS) 5 = true := by decide +kernel
theorem fS6 : chkF (cfP cmS) 6 = true := by decide +kernel
theorem fS7 : chkF (cfP cmS) 7 = true := by decide +kernel
theorem fS8 : chkF (cfP cmS) 8 = true := by decide +kernel
theorem fS9 : chkF (cfP cmS) 9 = true := by decide +kernel
theorem fS10 : chkF (cfP cmS) 10 = true := by decide +kernel
theorem fS11 : chkF (cfP cmS) 11 = true := by decide +kernel
theorem fS12 : chkF (cfP cmS) 12 = true := by decide +kernel
theorem fS13 : chkF (cfP cmS) 13 = true := by decide +kernel
theorem fS14 : chkF (cfP cmS) 14 = true := by decide +kernel
theorem fS15 : chkF (cfP cmS) 15 = true := by decide +kernel
theorem fAS : ∀ F < 16, chkF (cfP cmS) F = true := by
  intro F hF
  match F, hF with
  | 0, _ => exact fS0
  | 1, _ => exact fS1
  | 2, _ => exact fS2
  | 3, _ => exact fS3
  | 4, _ => exact fS4
  | 5, _ => exact fS5
  | 6, _ => exact fS6
  | 7, _ => exact fS7
  | 8, _ => exact fS8
  | 9, _ => exact fS9
  | 10, _ => exact fS10
  | 11, _ => exact fS11
  | 12, _ => exact fS12
  | 13, _ => exact fS13
  | 14, _ => exact fS14
  | 15, _ => exact fS15
  | n + 16, h => exact absurd h (by omega)
theorem sS0 : chkU true 1 5 (limS cmS) 0 = true := by decide +kernel
theorem sS1 : chkU true 1 5 (limS cmS) 1 = true := by decide +kernel
theorem sS2 : chkU true 1 5 (limS cmS) 2 = true := by decide +kernel
theorem sS3 : chkU true 1 5 (limS cmS) 3 = true := by decide +kernel
theorem sS4 : chkU true 1 5 (limS cmS) 4 = true := by decide +kernel
theorem sS5 : chkU true 1 5 (limS cmS) 5 = true := by decide +kernel
theorem sS6 : chkU true 1 5 (limS cmS) 6 = true := by decide +kernel
theorem sS7 : chkU true 1 5 (limS cmS) 7 = true := by decide +kernel
theorem sS8 : chkU true 1 5 (limS cmS) 8 = true := by decide +kernel
theorem sS9 : chkU true 1 5 (limS cmS) 9 = true := by decide +kernel
theorem sS10 : chkU true 1 5 (limS cmS) 10 = true := by decide +kernel
theorem sS11 : chkU true 1 5 (limS cmS) 11 = true := by decide +kernel
theorem sS12 : chkU true 1 5 (limS cmS) 12 = true := by decide +kernel
theorem sS13 : chkU true 1 5 (limS cmS) 13 = true := by decide +kernel
theorem sS14 : chkU true 1 5 (limS cmS) 14 = true := by decide +kernel
theorem sS15 : chkU true 1 5 (limS cmS) 15 = true := by decide +kernel
theorem sS16 : chkU true 1 5 (limS cmS) 16 = true := by decide +kernel
theorem sAS : ∀ u < 17, chkU true 1 5 (limS cmS) u = true := by
  intro u hu
  match u, hu with
  | 0, _ => exact sS0
  | 1, _ => exact sS1
  | 2, _ => exact sS2
  | 3, _ => exact sS3
  | 4, _ => exact sS4
  | 5, _ => exact sS5
  | 6, _ => exact sS6
  | 7, _ => exact sS7
  | 8, _ => exact sS8
  | 9, _ => exact sS9
  | 10, _ => exact sS10
  | 11, _ => exact sS11
  | 12, _ => exact sS12
  | 13, _ => exact sS13
  | 14, _ => exact sS14
  | 15, _ => exact sS15
  | 16, _ => exact sS16
  | n + 17, h => exact absurd h (by omega)

end Chess.R5.T.Typ
