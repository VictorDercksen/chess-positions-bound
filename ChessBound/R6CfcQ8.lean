import ChessBound.R6CfEnd
/-! # Colour-free rows, `cQ`: one marked man and a pawn, 16 to 19 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cQ16_0 : chkL tlX cQ XL16 16 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cQ16_1 : chkL tlX cQ XL16 16 [15,16,17,18,19,20,21,22,23,24,25,27,28,29,30] = true := by decide +kernel
theorem cQ16_2 : chkL tlX cQ XL16 16 [31,32,33,36,37,38,39,40,41,45,46,47,48,49,50] = true := by decide +kernel
theorem cQ16_3 : chkL tlX cQ XL16 16 [51,52,53,54,55,56,57,58,59,60,61,63,64,65,66] = true := by decide +kernel
theorem cQ16_4 : chkL tlX cQ XL16 16 [67,68,69,72,73,74,75,76,77,81,82,83,84,85,90] = true := by decide +kernel
theorem cQ16_5 : chkL tlX cQ XL16 16 [91,92,93,94,95,96,97,99,100,101,102,103,104,105,108] = true := by decide +kernel
theorem cQ16_6 : chkL tlX cQ XL16 16 [109,110,111,112,113,117,118,119,120,121,126,127,128,129,135] = true := by decide +kernel
theorem cQ16_7 : chkL tlX cQ XL16 16 [136,137,138,139,140,141,144,145,146,147,148,149,153,154,155] = true := by decide +kernel
theorem cQ16_8 : chkL tlX cQ XL16 16 [156,157,162,163,164,165,171,172,173,180,181,182,183,184,185] = true := by decide +kernel
theorem cQ16_9 : chkL tlX cQ XL16 16 [189,190,191,192,193,198,199,200,201,207,208,209,216,217] = true := by decide +kernel
theorem rcQ16 : ∀ v < 225, 16 + sz v + (cQ).μ ≤ 26 → chkR cQ XL16 (sz v) v (16 + sz v + (cQ).μ) (nth tlX [] (16 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,27,28,29,30] ++ ([31,32,33,36,37,38,39,40,41,45,46,47,48,49,50] ++ ([51,52,53,54,55,56,57,58,59,60,61,63,64,65,66] ++ ([67,68,69,72,73,74,75,76,77,81,82,83,84,85,90] ++ ([91,92,93,94,95,96,97,99,100,101,102,103,104,105,108] ++ ([109,110,111,112,113,117,118,119,120,121,126,127,128,129,135] ++ ([136,137,138,139,140,141,144,145,146,147,148,149,153,154,155] ++ ([156,157,162,163,164,165,171,172,173,180,181,182,183,184,185] ++ ([189,190,191,192,193,198,199,200,201,207,208,209,216,217])))))))))) (chkL_app cQ16_0 (chkL_app cQ16_1 (chkL_app cQ16_2 (chkL_app cQ16_3 (chkL_app cQ16_4 (chkL_app cQ16_5 (chkL_app cQ16_6 (chkL_app cQ16_7 (chkL_app cQ16_8 (cQ16_9)))))))))) (by decide +kernel)

theorem cQ17_0 : chkL tlX cQ XL17 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cQ17_1 : chkL tlX cQ XL17 17 [15,16,18,19,20,21,22,23,24,27,28,29,30,31,32] = true := by decide +kernel
theorem cQ17_2 : chkL tlX cQ XL17 17 [36,37,38,39,40,45,46,47,48,49,50,51,52,54,55] = true := by decide +kernel
theorem cQ17_3 : chkL tlX cQ XL17 17 [56,57,58,59,60,63,64,65,66,67,68,72,73,74,75] = true := by decide +kernel
theorem cQ17_4 : chkL tlX cQ XL17 17 [76,81,82,83,84,90,91,92,93,94,95,96,99,100,101] = true := by decide +kernel
theorem cQ17_5 : chkL tlX cQ XL17 17 [102,103,104,108,109,110,111,112,117,118,119,120,126,127,128] = true := by decide +kernel
theorem cQ17_6 : chkL tlX cQ XL17 17 [135,136,137,138,139,140,144,145,146,147,148,153,154,155,156] = true := by decide +kernel
theorem cQ17_7 : chkL tlX cQ XL17 17 [162,163,164,171,172,180,181,182,183,184,189,190,191,192,198] = true := by decide +kernel
theorem cQ17_8 : chkL tlX cQ XL17 17 [199,200,207,208,216] = true := by decide +kernel
theorem rcQ17 : ∀ v < 225, 17 + sz v + (cQ).μ ≤ 26 → chkR cQ XL17 (sz v) v (17 + sz v + (cQ).μ) (nth tlX [] (17 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,18,19,20,21,22,23,24,27,28,29,30,31,32] ++ ([36,37,38,39,40,45,46,47,48,49,50,51,52,54,55] ++ ([56,57,58,59,60,63,64,65,66,67,68,72,73,74,75] ++ ([76,81,82,83,84,90,91,92,93,94,95,96,99,100,101] ++ ([102,103,104,108,109,110,111,112,117,118,119,120,126,127,128] ++ ([135,136,137,138,139,140,144,145,146,147,148,153,154,155,156] ++ ([162,163,164,171,172,180,181,182,183,184,189,190,191,192,198] ++ ([199,200,207,208,216]))))))))) (chkL_app cQ17_0 (chkL_app cQ17_1 (chkL_app cQ17_2 (chkL_app cQ17_3 (chkL_app cQ17_4 (chkL_app cQ17_5 (chkL_app cQ17_6 (chkL_app cQ17_7 (cQ17_8))))))))) (by decide +kernel)

theorem cQ18_0 : chkL tlX cQ XL18 18 [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] = true := by decide +kernel
theorem cQ18_1 : chkL tlX cQ XL18 18 [18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] = true := by decide +kernel
theorem cQ18_2 : chkL tlX cQ XL18 18 [45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] = true := by decide +kernel
theorem cQ18_3 : chkL tlX cQ XL18 18 [65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] = true := by decide +kernel
theorem cQ18_4 : chkL tlX cQ XL18 18 [95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] = true := by decide +kernel
theorem cQ18_5 : chkL tlX cQ XL18 18 [135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] = true := by decide +kernel
theorem cQ18_6 : chkL tlX cQ XL18 18 [180,181,182,183,189,190,191,198,199,207] = true := by decide +kernel
theorem rcQ18 : ∀ v < 225, 18 + sz v + (cQ).μ ≤ 26 → chkR cQ XL18 (sz v) v (18 + sz v + (cQ).μ) (nth tlX [] (18 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] ++ ([18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] ++ ([45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] ++ ([65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] ++ ([95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] ++ ([135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] ++ ([180,181,182,183,189,190,191,198,199,207]))))))) (chkL_app cQ18_0 (chkL_app cQ18_1 (chkL_app cQ18_2 (chkL_app cQ18_3 (chkL_app cQ18_4 (chkL_app cQ18_5 (cQ18_6))))))) (by decide +kernel)

theorem cQ19_0 : chkL tlX cQ XL19 19 [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] = true := by decide +kernel
theorem cQ19_1 : chkL tlX cQ XL19 19 [20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] = true := by decide +kernel
theorem cQ19_2 : chkL tlX cQ XL19 19 [50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] = true := by decide +kernel
theorem cQ19_3 : chkL tlX cQ XL19 19 [90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] = true := by decide +kernel
theorem cQ19_4 : chkL tlX cQ XL19 19 [135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] = true := by decide +kernel
theorem cQ19_5 : chkL tlX cQ XL19 19 [198] = true := by decide +kernel
theorem rcQ19 : ∀ v < 225, 19 + sz v + (cQ).μ ≤ 26 → chkR cQ XL19 (sz v) v (19 + sz v + (cQ).μ) (nth tlX [] (19 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] ++ ([20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] ++ ([50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] ++ ([90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] ++ ([135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] ++ ([198])))))) (chkL_app cQ19_0 (chkL_app cQ19_1 (chkL_app cQ19_2 (chkL_app cQ19_3 (chkL_app cQ19_4 (cQ19_5)))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
