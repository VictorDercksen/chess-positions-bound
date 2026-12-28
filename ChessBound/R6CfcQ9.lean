import ChessBound.R6CfEnd
/-! # Colour-free rows, `cQ`: one marked man and a pawn, 20 to 25 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cQ20_0 : chkL tlX cQ XL20 20 [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] = true := by decide +kernel
theorem cQ20_1 : chkL tlX cQ XL20 20 [27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] = true := by decide +kernel
theorem cQ20_2 : chkL tlX cQ XL20 20 [64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] = true := by decide +kernel
theorem cQ20_3 : chkL tlX cQ XL20 20 [135,136,137,144,145,153,180,181,189] = true := by decide +kernel
theorem rcQ20 : ∀ v < 225, 20 + sz v + (cQ).μ ≤ 26 → chkR cQ XL20 (sz v) v (20 + sz v + (cQ).μ) (nth tlX [] (20 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] ++ ([27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] ++ ([64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] ++ ([135,136,137,144,145,153,180,181,189])))) (chkL_app cQ20_0 (chkL_app cQ20_1 (chkL_app cQ20_2 (cQ20_3)))) (by decide +kernel)

theorem cQ21_0 : chkL tlX cQ XL21 21 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] = true := by decide +kernel
theorem cQ21_1 : chkL tlX cQ XL21 21 [45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] = true := by decide +kernel
theorem cQ21_2 : chkL tlX cQ XL21 21 [108,135,136,144,180] = true := by decide +kernel
theorem rcQ21 : ∀ v < 225, 21 + sz v + (cQ).μ ≤ 26 → chkR cQ XL21 (sz v) v (21 + sz v + (cQ).μ) (nth tlX [] (21 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] ++ ([45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] ++ ([108,135,136,144,180]))) (chkL_app cQ21_0 (chkL_app cQ21_1 (cQ21_2))) (by decide +kernel)

theorem cQ22_0 : chkL tlX cQ XL22 22 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] = true := by decide +kernel
theorem cQ22_1 : chkL tlX cQ XL22 22 [63,90,91,99,135] = true := by decide +kernel
theorem rcQ22 : ∀ v < 225, 22 + sz v + (cQ).μ ≤ 26 → chkR cQ XL22 (sz v) v (22 + sz v + (cQ).μ) (nth tlX [] (22 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] ++ ([63,90,91,99,135])) (chkL_app cQ22_0 (cQ22_1)) (by decide +kernel)

theorem cQ23_0 : chkL tlX cQ XL23 23 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rcQ23 : ∀ v < 225, 23 + sz v + (cQ).μ ≤ 26 → chkR cQ XL23 (sz v) v (23 + sz v + (cQ).μ) (nth tlX [] (23 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,9,10,18,45,46,54,90]) (cQ23_0) (by decide +kernel)

theorem cQ24_0 : chkL tlX cQ XL24 24 [0,1,9,45] = true := by decide +kernel
theorem rcQ24 : ∀ v < 225, 24 + sz v + (cQ).μ ≤ 26 → chkR cQ XL24 (sz v) v (24 + sz v + (cQ).μ) (nth tlX [] (24 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,9,45]) (cQ24_0) (by decide +kernel)

theorem cQ25_0 : chkL tlX cQ XL25 25 [0] = true := by decide +kernel
theorem rcQ25 : ∀ v < 225, 25 + sz v + (cQ).μ ≤ 26 → chkR cQ XL25 (sz v) v (25 + sz v + (cQ).μ) (nth tlX [] (25 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0]) (cQ25_0) (by decide +kernel)

end Chess.R5.T.Typ.Cf
