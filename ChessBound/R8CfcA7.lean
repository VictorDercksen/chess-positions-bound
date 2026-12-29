import ChessBound.R8CfEnd
/-! # Colour-free rows, `cA`: two marked men, all types but `bO`, 14 to 16 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cA14_0 : chkL tlX cA XL14 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cA14_1 : chkL tlX cA XL14 14 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cA14_2 : chkL tlX cA XL14 14 [30,31,32,33,34,36,37,38,39,40,41,42,45,46,47] = true := by decide +kernel
theorem cA14_3 : chkL tlX cA XL14 14 [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] = true := by decide +kernel
theorem cA14_4 : chkL tlX cA XL14 14 [63,64,65,66,67,68,69,70,72,73,74,75,76,77,78] = true := by decide +kernel
theorem cA14_5 : chkL tlX cA XL14 14 [81,82,83,84,85,86,90,91,92,93,94,95,96,97,98] = true := by decide +kernel
theorem cA14_6 : chkL tlX cA XL14 14 [99,100,101,102,103,104,105,106,108,109,110,111,112,113,114] = true := by decide +kernel
theorem cA14_7 : chkL tlX cA XL14 14 [117,118,119,120,121,122,126,127,128,129,130,135,136,137,138] = true := by decide +kernel
theorem cA14_8 : chkL tlX cA XL14 14 [139,140,141,142,144,145,146,147,148,149,150,153,154,155,156] = true := by decide +kernel
theorem cA14_9 : chkL tlX cA XL14 14 [157,158,162,163,164,165,166,171,172,173,174,180,181,182,183] = true := by decide +kernel
theorem cA14_10 : chkL tlX cA XL14 14 [184,185,186,189,190,191,192,193,194,198,199,200,201,202,207] = true := by decide +kernel
theorem cA14_11 : chkL tlX cA XL14 14 [208,209,210,216,217,218] = true := by decide +kernel
theorem rcA14 : ∀ v < 225, 14 + sz v + (cA).μ ≤ 26 → chkR cA XL14 (sz v) v (14 + sz v + (cA).μ) (nth tlX [] (14 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,36,37,38,39,40,41,42,45,46,47] ++ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] ++ ([63,64,65,66,67,68,69,70,72,73,74,75,76,77,78] ++ ([81,82,83,84,85,86,90,91,92,93,94,95,96,97,98] ++ ([99,100,101,102,103,104,105,106,108,109,110,111,112,113,114] ++ ([117,118,119,120,121,122,126,127,128,129,130,135,136,137,138] ++ ([139,140,141,142,144,145,146,147,148,149,150,153,154,155,156] ++ ([157,158,162,163,164,165,166,171,172,173,174,180,181,182,183] ++ ([184,185,186,189,190,191,192,193,194,198,199,200,201,202,207] ++ ([208,209,210,216,217,218])))))))))))) (chkL_app cA14_0 (chkL_app cA14_1 (chkL_app cA14_2 (chkL_app cA14_3 (chkL_app cA14_4 (chkL_app cA14_5 (chkL_app cA14_6 (chkL_app cA14_7 (chkL_app cA14_8 (chkL_app cA14_9 (chkL_app cA14_10 (cA14_11)))))))))))) (by decide +kernel)

theorem cA15_0 : chkL tlX cA XL15 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cA15_1 : chkL tlX cA XL15 15 [15,16,17,18,19,20,21,22,23,24,25,27,28,29,30] = true := by decide +kernel
theorem cA15_2 : chkL tlX cA XL15 15 [31,32,33,36,37,38,39,40,41,45,46,47,48,49,50] = true := by decide +kernel
theorem cA15_3 : chkL tlX cA XL15 15 [51,52,53,54,55,56,57,58,59,60,61,63,64,65,66] = true := by decide +kernel
theorem cA15_4 : chkL tlX cA XL15 15 [67,68,69,72,73,74,75,76,77,81,82,83,84,85,90] = true := by decide +kernel
theorem cA15_5 : chkL tlX cA XL15 15 [91,92,93,94,95,96,97,99,100,101,102,103,104,105,108] = true := by decide +kernel
theorem cA15_6 : chkL tlX cA XL15 15 [109,110,111,112,113,117,118,119,120,121,126,127,128,129,135] = true := by decide +kernel
theorem cA15_7 : chkL tlX cA XL15 15 [136,137,138,139,140,141,144,145,146,147,148,149,153,154,155] = true := by decide +kernel
theorem cA15_8 : chkL tlX cA XL15 15 [156,157,162,163,164,165,171,172,173,180,181,182,183,184,185] = true := by decide +kernel
theorem cA15_9 : chkL tlX cA XL15 15 [189,190,191,192,193,198,199,200,201,207,208,209,216,217] = true := by decide +kernel
theorem rcA15 : ∀ v < 225, 15 + sz v + (cA).μ ≤ 26 → chkR cA XL15 (sz v) v (15 + sz v + (cA).μ) (nth tlX [] (15 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,27,28,29,30] ++ ([31,32,33,36,37,38,39,40,41,45,46,47,48,49,50] ++ ([51,52,53,54,55,56,57,58,59,60,61,63,64,65,66] ++ ([67,68,69,72,73,74,75,76,77,81,82,83,84,85,90] ++ ([91,92,93,94,95,96,97,99,100,101,102,103,104,105,108] ++ ([109,110,111,112,113,117,118,119,120,121,126,127,128,129,135] ++ ([136,137,138,139,140,141,144,145,146,147,148,149,153,154,155] ++ ([156,157,162,163,164,165,171,172,173,180,181,182,183,184,185] ++ ([189,190,191,192,193,198,199,200,201,207,208,209,216,217])))))))))) (chkL_app cA15_0 (chkL_app cA15_1 (chkL_app cA15_2 (chkL_app cA15_3 (chkL_app cA15_4 (chkL_app cA15_5 (chkL_app cA15_6 (chkL_app cA15_7 (chkL_app cA15_8 (cA15_9)))))))))) (by decide +kernel)

theorem cA16_0 : chkL tlX cA XL16 16 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cA16_1 : chkL tlX cA XL16 16 [15,16,18,19,20,21,22,23,24,27,28,29,30,31,32] = true := by decide +kernel
theorem cA16_2 : chkL tlX cA XL16 16 [36,37,38,39,40,45,46,47,48,49,50,51,52,54,55] = true := by decide +kernel
theorem cA16_3 : chkL tlX cA XL16 16 [56,57,58,59,60,63,64,65,66,67,68,72,73,74,75] = true := by decide +kernel
theorem cA16_4 : chkL tlX cA XL16 16 [76,81,82,83,84,90,91,92,93,94,95,96,99,100,101] = true := by decide +kernel
theorem cA16_5 : chkL tlX cA XL16 16 [102,103,104,108,109,110,111,112,117,118,119,120,126,127,128] = true := by decide +kernel
theorem cA16_6 : chkL tlX cA XL16 16 [135,136,137,138,139,140,144,145,146,147,148,153,154,155,156] = true := by decide +kernel
theorem cA16_7 : chkL tlX cA XL16 16 [162,163,164,171,172,180,181,182,183,184,189,190,191,192,198] = true := by decide +kernel
theorem cA16_8 : chkL tlX cA XL16 16 [199,200,207,208,216] = true := by decide +kernel
theorem rcA16 : ∀ v < 225, 16 + sz v + (cA).μ ≤ 26 → chkR cA XL16 (sz v) v (16 + sz v + (cA).μ) (nth tlX [] (16 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,18,19,20,21,22,23,24,27,28,29,30,31,32] ++ ([36,37,38,39,40,45,46,47,48,49,50,51,52,54,55] ++ ([56,57,58,59,60,63,64,65,66,67,68,72,73,74,75] ++ ([76,81,82,83,84,90,91,92,93,94,95,96,99,100,101] ++ ([102,103,104,108,109,110,111,112,117,118,119,120,126,127,128] ++ ([135,136,137,138,139,140,144,145,146,147,148,153,154,155,156] ++ ([162,163,164,171,172,180,181,182,183,184,189,190,191,192,198] ++ ([199,200,207,208,216]))))))))) (chkL_app cA16_0 (chkL_app cA16_1 (chkL_app cA16_2 (chkL_app cA16_3 (chkL_app cA16_4 (chkL_app cA16_5 (chkL_app cA16_6 (chkL_app cA16_7 (cA16_8))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cg
