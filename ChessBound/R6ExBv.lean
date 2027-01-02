import ChessBound.R6ExDat
/-!
# Exact constants: the generating functions of the free men of `D`, with their check
-/

namespace Chess.R5.T.Ex
open Lean Elab Command Count
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option Elab.async false

/-- Free men of `D`: only the states without attacker. -/
elab "mkBVc" : command => do
  let B := mkBV
  let e := lE (lT (mkConst ``Vt)) ((List.range 16).map fun d0 => lE (mkConst ``Vt) ((List.range (16 - d0)).map fun d1 =>
    lE (lT (lT (lT (lT (lT natE))))) [lE (lT (lT (lT (lT natE)))) ((List.range 2).map fun q => lE (lT (lT (lT natE))) ((List.range 3).map fun r =>
      lE (lT (lT natE)) ((List.range 3).map fun n => lE (lT natE) ((List.range 2).map fun d => lE natE ((List.range 2).map fun l =>
        mkRawNatLit B[d0]![d1]![sti 0 q r n d l]!)))))]))
  constN `Chess.R5.T.Ex.BV e (lT (lT (mkConst ``Vt)))
mkBVc

theorem BV_ok0 : chkB1 BV 0 = true := by decide +kernel
theorem BV_ok1 : chkB1 BV 1 = true := by decide +kernel
theorem BV_ok2 : chkB1 BV 2 = true := by decide +kernel
theorem BV_ok3 : chkB1 BV 3 = true := by decide +kernel
theorem BV_ok4 : chkB1 BV 4 = true := by decide +kernel
theorem BV_ok5 : chkB1 BV 5 = true := by decide +kernel
theorem BV_ok6 : chkB1 BV 6 = true := by decide +kernel
theorem BV_ok7 : chkB1 BV 7 = true := by decide +kernel
theorem BV_ok8 : chkB1 BV 8 = true := by decide +kernel
theorem BV_ok9 : chkB1 BV 9 = true := by decide +kernel
theorem BV_ok10 : chkB1 BV 10 = true := by decide +kernel
theorem BV_ok11 : chkB1 BV 11 = true := by decide +kernel
theorem BV_ok12 : chkB1 BV 12 = true := by decide +kernel
theorem BV_ok13 : chkB1 BV 13 = true := by decide +kernel
theorem BV_ok14 : chkB1 BV 14 = true := by decide +kernel
theorem BV_ok15 : chkB1 BV 15 = true := by decide +kernel
theorem BV_ok : ∀ d0 < 16, chkB1 BV d0 = true := by
  intro u hu
  match u, hu with
  | 0, _ => exact BV_ok0
  | 1, _ => exact BV_ok1
  | 2, _ => exact BV_ok2
  | 3, _ => exact BV_ok3
  | 4, _ => exact BV_ok4
  | 5, _ => exact BV_ok5
  | 6, _ => exact BV_ok6
  | 7, _ => exact BV_ok7
  | 8, _ => exact BV_ok8
  | 9, _ => exact BV_ok9
  | 10, _ => exact BV_ok10
  | 11, _ => exact BV_ok11
  | 12, _ => exact BV_ok12
  | 13, _ => exact BV_ok13
  | 14, _ => exact BV_ok14
  | 15, _ => exact BV_ok15
  | n + 16, h => omega

end Chess.R5.T.Ex
