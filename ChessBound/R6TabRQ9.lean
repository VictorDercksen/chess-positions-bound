import ChessBound.R6TabCt
/-! # Rows of the certificate for one marked man and a pawn, 20 to 25 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem rQ20_0 : chkL cQ XL20 20 [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] = true := by decide +kernel
theorem rQ20_1 : chkL cQ XL20 20 [27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] = true := by decide +kernel
theorem rQ20_2 : chkL cQ XL20 20 [64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] = true := by decide +kernel
theorem rQ20_3 : chkL cQ XL20 20 [135,136,137,144,145,153,180,181,189] = true := by decide +kernel
theorem rQ20 : ∀ v < 225, 20 + sz v + (cQ).μ ≤ 26 → chkR cQ XL20 (sz v) v (20 + sz v + (cQ).μ) (nth tl [] (20 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] ++ ([27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] ++ ([64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] ++ ([135,136,137,144,145,153,180,181,189])))) (chkL_app rQ20_0 (chkL_app rQ20_1 (chkL_app rQ20_2 (rQ20_3)))) (by decide +kernel)

theorem rQ21_0 : chkL cQ XL21 21 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] = true := by decide +kernel
theorem rQ21_1 : chkL cQ XL21 21 [45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] = true := by decide +kernel
theorem rQ21_2 : chkL cQ XL21 21 [108,135,136,144,180] = true := by decide +kernel
theorem rQ21 : ∀ v < 225, 21 + sz v + (cQ).μ ≤ 26 → chkR cQ XL21 (sz v) v (21 + sz v + (cQ).μ) (nth tl [] (21 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] ++ ([45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] ++ ([108,135,136,144,180]))) (chkL_app rQ21_0 (chkL_app rQ21_1 (rQ21_2))) (by decide +kernel)

theorem rQ22_0 : chkL cQ XL22 22 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] = true := by decide +kernel
theorem rQ22_1 : chkL cQ XL22 22 [63,90,91,99,135] = true := by decide +kernel
theorem rQ22 : ∀ v < 225, 22 + sz v + (cQ).μ ≤ 26 → chkR cQ XL22 (sz v) v (22 + sz v + (cQ).μ) (nth tl [] (22 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] ++ ([63,90,91,99,135])) (chkL_app rQ22_0 (rQ22_1)) (by decide +kernel)

theorem rQ23_0 : chkL cQ XL23 23 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rQ23 : ∀ v < 225, 23 + sz v + (cQ).μ ≤ 26 → chkR cQ XL23 (sz v) v (23 + sz v + (cQ).μ) (nth tl [] (23 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,9,10,18,45,46,54,90]) (rQ23_0) (by decide +kernel)

theorem rQ24_0 : chkL cQ XL24 24 [0,1,9,45] = true := by decide +kernel
theorem rQ24 : ∀ v < 225, 24 + sz v + (cQ).μ ≤ 26 → chkR cQ XL24 (sz v) v (24 + sz v + (cQ).μ) (nth tl [] (24 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,9,45]) (rQ24_0) (by decide +kernel)

theorem rQ25_0 : chkL cQ XL25 25 [0] = true := by decide +kernel
theorem rQ25 : ∀ v < 225, 25 + sz v + (cQ).μ ≤ 26 → chkR cQ XL25 (sz v) v (25 + sz v + (cQ).μ) (nth tl [] (25 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0]) (rQ25_0) (by decide +kernel)

end Chess.R5.T.Typ
