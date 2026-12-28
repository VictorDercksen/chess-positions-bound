import ChessBound.R6ExMono
import ChessBound.R6ExGen
/-! # Exact constants: the two numbers used by the check of `R6ExMono` -/

namespace Chess.R5.T.Ex
open Count Lean Elab Command
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

elab "mkSB" : command => do
  constN `Chess.R5.T.Ex.SBm (mkRawNatLit (joinB (Array.replicate 2304 (2 ^ 39 - 1)) 40)) natE
  constN `Chess.R5.T.Ex.TPm (mkRawNatLit (joinB (Array.replicate 2304 (2 ^ 39)) 40)) natE
mkSB

theorem dgN_eq (N c : Nat) : dgN N c = Sr (List.range N) fun j => Nat.shiftLeft c (Nat.mul 40 j) := by
  rw [Sr_eq]
  unfold dgN
  apply S_congr; intro j _
  show _ = c <<< (40 * j)
  rw [Nat.shiftLeft_eq, ← Nat.pow_mul]

theorem SBm_ok : SBm = dgN 2304 (2 ^ 39 - 1) := by
  have h : Nat.beq (Sr (List.range 2304) fun j => Nat.shiftLeft 549755813887 (Nat.mul 40 j)) SBm = true := by decide +kernel
  rw [dgN_eq]; exact ((beq_iff _ _).1 h).symm
theorem TPm_ok : TPm = dgN 2304 (2 ^ 39) := by
  have h : Nat.beq (Sr (List.range 2304) fun j => Nat.shiftLeft 549755813888 (Nat.mul 40 j)) TPm = true := by decide +kernel
  rw [dgN_eq]; exact ((beq_iff _ _).1 h).symm

end Chess.R5.T.Ex
