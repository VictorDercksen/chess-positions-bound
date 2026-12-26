import ChessBound.R5TableSideK
/-! # Kernel checks for the letters of one side (generated list) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem wdP_len : wdP.length = 16 := by decide +kernel
theorem cmP_small : chkCm = true := by decide +kernel
theorem mono_ok : chkMono = true := by decide +kernel
theorem sM0 : chkU true 1 1 limM 0 = true := by decide +kernel
theorem sM1 : chkU true 1 1 limM 1 = true := by decide +kernel
theorem sM2 : chkU true 1 1 limM 2 = true := by decide +kernel
theorem sM3 : chkU true 1 1 limM 3 = true := by decide +kernel
theorem sM4 : chkU true 1 1 limM 4 = true := by decide +kernel
theorem sM5 : chkU true 1 1 limM 5 = true := by decide +kernel
theorem sM6 : chkU true 1 1 limM 6 = true := by decide +kernel
theorem sM7 : chkU true 1 1 limM 7 = true := by decide +kernel
theorem sM8 : chkU true 1 1 limM 8 = true := by decide +kernel
theorem sM9 : chkU true 1 1 limM 9 = true := by decide +kernel
theorem sM10 : chkU true 1 1 limM 10 = true := by decide +kernel
theorem sM11 : chkU true 1 1 limM 11 = true := by decide +kernel
theorem sM12 : chkU true 1 1 limM 12 = true := by decide +kernel
theorem sM13 : chkU true 1 1 limM 13 = true := by decide +kernel
theorem sM14 : chkU true 1 1 limM 14 = true := by decide +kernel
theorem sM15 : chkU true 1 1 limM 15 = true := by decide +kernel
theorem sM16 : chkU true 1 1 limM 16 = true := by decide +kernel
theorem sD0 : chkU false 0 5 limD 0 = true := by decide +kernel
theorem sD1 : chkU false 0 5 limD 1 = true := by decide +kernel
theorem sD2 : chkU false 0 5 limD 2 = true := by decide +kernel
theorem sD3 : chkU false 0 5 limD 3 = true := by decide +kernel
theorem sD4 : chkU false 0 5 limD 4 = true := by decide +kernel
theorem sD5 : chkU false 0 5 limD 5 = true := by decide +kernel
theorem sD6 : chkU false 0 5 limD 6 = true := by decide +kernel
theorem sD7 : chkU false 0 5 limD 7 = true := by decide +kernel
theorem sD8 : chkU false 0 5 limD 8 = true := by decide +kernel
theorem sD9 : chkU false 0 5 limD 9 = true := by decide +kernel
theorem sD10 : chkU false 0 5 limD 10 = true := by decide +kernel
theorem sD11 : chkU false 0 5 limD 11 = true := by decide +kernel
theorem sD12 : chkU false 0 5 limD 12 = true := by decide +kernel
theorem sD13 : chkU false 0 5 limD 13 = true := by decide +kernel
theorem sD14 : chkU false 0 5 limD 14 = true := by decide +kernel
theorem sD15 : chkU false 0 5 limD 15 = true := by decide +kernel
theorem sD16 : chkU false 0 5 limD 16 = true := by decide +kernel
theorem fM0 : chkF cf 0 = true := by decide +kernel
theorem fM1 : chkF cf 1 = true := by decide +kernel
theorem fM2 : chkF cf 2 = true := by decide +kernel
theorem fM3 : chkF cf 3 = true := by decide +kernel
theorem fM4 : chkF cf 4 = true := by decide +kernel
theorem fM5 : chkF cf 5 = true := by decide +kernel
theorem fM6 : chkF cf 6 = true := by decide +kernel
theorem fM7 : chkF cf 7 = true := by decide +kernel
theorem fM8 : chkF cf 8 = true := by decide +kernel
theorem fM9 : chkF cf 9 = true := by decide +kernel
theorem fM10 : chkF cf 10 = true := by decide +kernel
theorem fM11 : chkF cf 11 = true := by decide +kernel
theorem fM12 : chkF cf 12 = true := by decide +kernel
theorem fM13 : chkF cf 13 = true := by decide +kernel
theorem fM14 : chkF cf 14 = true := by decide +kernel
theorem fM15 : chkF cf 15 = true := by decide +kernel
theorem fD0 : chkF wf 0 = true := by decide +kernel
theorem fD1 : chkF wf 1 = true := by decide +kernel
theorem fD2 : chkF wf 2 = true := by decide +kernel
theorem fD3 : chkF wf 3 = true := by decide +kernel
theorem fD4 : chkF wf 4 = true := by decide +kernel
theorem fD5 : chkF wf 5 = true := by decide +kernel
theorem fD6 : chkF wf 6 = true := by decide +kernel
theorem fD7 : chkF wf 7 = true := by decide +kernel
theorem fD8 : chkF wf 8 = true := by decide +kernel
theorem fD9 : chkF wf 9 = true := by decide +kernel
theorem fD10 : chkF wf 10 = true := by decide +kernel
theorem fD11 : chkF wf 11 = true := by decide +kernel
theorem fD12 : chkF wf 12 = true := by decide +kernel
theorem fD13 : chkF wf 13 = true := by decide +kernel
theorem fD14 : chkF wf 14 = true := by decide +kernel
theorem fD15 : chkF wf 15 = true := by decide +kernel

theorem tb : Tb (liftK cf) (liftK wf) := by
  refine tb_ok wdP_len ?_ ?_ mono_ok ?_ ?_
  · intro u hu
    match u, hu with
    | 0, _ => exact sM0
    | 1, _ => exact sM1
    | 2, _ => exact sM2
    | 3, _ => exact sM3
    | 4, _ => exact sM4
    | 5, _ => exact sM5
    | 6, _ => exact sM6
    | 7, _ => exact sM7
    | 8, _ => exact sM8
    | 9, _ => exact sM9
    | 10, _ => exact sM10
    | 11, _ => exact sM11
    | 12, _ => exact sM12
    | 13, _ => exact sM13
    | 14, _ => exact sM14
    | 15, _ => exact sM15
    | 16, _ => exact sM16
    | n + 17, h => exact absurd h (by omega)
  · intro u hu
    match u, hu with
    | 0, _ => exact sD0
    | 1, _ => exact sD1
    | 2, _ => exact sD2
    | 3, _ => exact sD3
    | 4, _ => exact sD4
    | 5, _ => exact sD5
    | 6, _ => exact sD6
    | 7, _ => exact sD7
    | 8, _ => exact sD8
    | 9, _ => exact sD9
    | 10, _ => exact sD10
    | 11, _ => exact sD11
    | 12, _ => exact sD12
    | 13, _ => exact sD13
    | 14, _ => exact sD14
    | 15, _ => exact sD15
    | 16, _ => exact sD16
    | n + 17, h => exact absurd h (by omega)
  · intro u hu
    match u, hu with
    | 0, _ => exact fM0
    | 1, _ => exact fM1
    | 2, _ => exact fM2
    | 3, _ => exact fM3
    | 4, _ => exact fM4
    | 5, _ => exact fM5
    | 6, _ => exact fM6
    | 7, _ => exact fM7
    | 8, _ => exact fM8
    | 9, _ => exact fM9
    | 10, _ => exact fM10
    | 11, _ => exact fM11
    | 12, _ => exact fM12
    | 13, _ => exact fM13
    | 14, _ => exact fM14
    | 15, _ => exact fM15
    | n + 16, h => exact absurd h (by omega)
  · intro u hu
    match u, hu with
    | 0, _ => exact fD0
    | 1, _ => exact fD1
    | 2, _ => exact fD2
    | 3, _ => exact fD3
    | 4, _ => exact fD4
    | 5, _ => exact fD5
    | 6, _ => exact fD6
    | 7, _ => exact fD7
    | 8, _ => exact fD8
    | 9, _ => exact fD9
    | 10, _ => exact fD10
    | 11, _ => exact fD11
    | 12, _ => exact fD12
    | 13, _ => exact fD13
    | 14, _ => exact fD14
    | 15, _ => exact fD15
    | n + 16, h => exact absurd h (by omega)

end Chess.R5.T
