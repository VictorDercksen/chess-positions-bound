import ChessBound.R6CfEnd
/-! # Colour-free rows, `cS`: at most one checker, 16 to 18 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cS16_0 : chkL tlX cS XL16 16 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS16_1 : chkL tlX cS XL16 16 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cS16_2 : chkL tlX cS XL16 16 [30,31,32,33,34,36,37,38,39,40,41,42,45,46,47] = true := by decide +kernel
theorem cS16_3 : chkL tlX cS XL16 16 [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] = true := by decide +kernel
theorem cS16_4 : chkL tlX cS XL16 16 [63,64,65,66,67,68,69,70,72,73,74,75,76,77,78] = true := by decide +kernel
theorem cS16_5 : chkL tlX cS XL16 16 [81,82,83,84,85,86,90,91,92,93,94,95,96,97,98] = true := by decide +kernel
theorem cS16_6 : chkL tlX cS XL16 16 [99,100,101,102,103,104,105,106,108,109,110,111,112,113,114] = true := by decide +kernel
theorem cS16_7 : chkL tlX cS XL16 16 [117,118,119,120,121,122,126,127,128,129,130,135,136,137,138] = true := by decide +kernel
theorem cS16_8 : chkL tlX cS XL16 16 [139,140,141,142,144,145,146,147,148,149,150,153,154,155,156] = true := by decide +kernel
theorem cS16_9 : chkL tlX cS XL16 16 [157,158,162,163,164,165,166,171,172,173,174,180,181,182,183] = true := by decide +kernel
theorem cS16_10 : chkL tlX cS XL16 16 [184,185,186,189,190,191,192,193,194,198,199,200,201,202,207] = true := by decide +kernel
theorem cS16_11 : chkL tlX cS XL16 16 [208,209,210,216,217,218] = true := by decide +kernel
theorem rcS16 : ∀ v < 225, 16 + sz v + (cS).μ ≤ 26 → chkR cS XL16 (sz v) v (16 + sz v + (cS).μ) (nth tlX [] (16 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,36,37,38,39,40,41,42,45,46,47] ++ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] ++ ([63,64,65,66,67,68,69,70,72,73,74,75,76,77,78] ++ ([81,82,83,84,85,86,90,91,92,93,94,95,96,97,98] ++ ([99,100,101,102,103,104,105,106,108,109,110,111,112,113,114] ++ ([117,118,119,120,121,122,126,127,128,129,130,135,136,137,138] ++ ([139,140,141,142,144,145,146,147,148,149,150,153,154,155,156] ++ ([157,158,162,163,164,165,166,171,172,173,174,180,181,182,183] ++ ([184,185,186,189,190,191,192,193,194,198,199,200,201,202,207] ++ ([208,209,210,216,217,218])))))))))))) (chkL_app cS16_0 (chkL_app cS16_1 (chkL_app cS16_2 (chkL_app cS16_3 (chkL_app cS16_4 (chkL_app cS16_5 (chkL_app cS16_6 (chkL_app cS16_7 (chkL_app cS16_8 (chkL_app cS16_9 (chkL_app cS16_10 (cS16_11)))))))))))) (by decide +kernel)

theorem cS17_0 : chkL tlX cS XL17 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS17_1 : chkL tlX cS XL17 17 [15,16,17,18,19,20,21,22,23,24,25,27,28,29,30] = true := by decide +kernel
theorem cS17_2 : chkL tlX cS XL17 17 [31,32,33,36,37,38,39,40,41,45,46,47,48,49,50] = true := by decide +kernel
theorem cS17_3 : chkL tlX cS XL17 17 [51,52,53,54,55,56,57,58,59,60,61,63,64,65,66] = true := by decide +kernel
theorem cS17_4 : chkL tlX cS XL17 17 [67,68,69,72,73,74,75,76,77,81,82,83,84,85,90] = true := by decide +kernel
theorem cS17_5 : chkL tlX cS XL17 17 [91,92,93,94,95,96,97,99,100,101,102,103,104,105,108] = true := by decide +kernel
theorem cS17_6 : chkL tlX cS XL17 17 [109,110,111,112,113,117,118,119,120,121,126,127,128,129,135] = true := by decide +kernel
theorem cS17_7 : chkL tlX cS XL17 17 [136,137,138,139,140,141,144,145,146,147,148,149,153,154,155] = true := by decide +kernel
theorem cS17_8 : chkL tlX cS XL17 17 [156,157,162,163,164,165,171,172,173,180,181,182,183,184,185] = true := by decide +kernel
theorem cS17_9 : chkL tlX cS XL17 17 [189,190,191,192,193,198,199,200,201,207,208,209,216,217] = true := by decide +kernel
theorem rcS17 : ∀ v < 225, 17 + sz v + (cS).μ ≤ 26 → chkR cS XL17 (sz v) v (17 + sz v + (cS).μ) (nth tlX [] (17 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,27,28,29,30] ++ ([31,32,33,36,37,38,39,40,41,45,46,47,48,49,50] ++ ([51,52,53,54,55,56,57,58,59,60,61,63,64,65,66] ++ ([67,68,69,72,73,74,75,76,77,81,82,83,84,85,90] ++ ([91,92,93,94,95,96,97,99,100,101,102,103,104,105,108] ++ ([109,110,111,112,113,117,118,119,120,121,126,127,128,129,135] ++ ([136,137,138,139,140,141,144,145,146,147,148,149,153,154,155] ++ ([156,157,162,163,164,165,171,172,173,180,181,182,183,184,185] ++ ([189,190,191,192,193,198,199,200,201,207,208,209,216,217])))))))))) (chkL_app cS17_0 (chkL_app cS17_1 (chkL_app cS17_2 (chkL_app cS17_3 (chkL_app cS17_4 (chkL_app cS17_5 (chkL_app cS17_6 (chkL_app cS17_7 (chkL_app cS17_8 (cS17_9)))))))))) (by decide +kernel)

theorem cS18_0 : chkL tlX cS XL18 18 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS18_1 : chkL tlX cS XL18 18 [15,16,18,19,20,21,22,23,24,27,28,29,30,31,32] = true := by decide +kernel
theorem cS18_2 : chkL tlX cS XL18 18 [36,37,38,39,40,45,46,47,48,49,50,51,52,54,55] = true := by decide +kernel
theorem cS18_3 : chkL tlX cS XL18 18 [56,57,58,59,60,63,64,65,66,67,68,72,73,74,75] = true := by decide +kernel
theorem cS18_4 : chkL tlX cS XL18 18 [76,81,82,83,84,90,91,92,93,94,95,96,99,100,101] = true := by decide +kernel
theorem cS18_5 : chkL tlX cS XL18 18 [102,103,104,108,109,110,111,112,117,118,119,120,126,127,128] = true := by decide +kernel
theorem cS18_6 : chkL tlX cS XL18 18 [135,136,137,138,139,140,144,145,146,147,148,153,154,155,156] = true := by decide +kernel
theorem cS18_7 : chkL tlX cS XL18 18 [162,163,164,171,172,180,181,182,183,184,189,190,191,192,198] = true := by decide +kernel
theorem cS18_8 : chkL tlX cS XL18 18 [199,200,207,208,216] = true := by decide +kernel
theorem rcS18 : ∀ v < 225, 18 + sz v + (cS).μ ≤ 26 → chkR cS XL18 (sz v) v (18 + sz v + (cS).μ) (nth tlX [] (18 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,18,19,20,21,22,23,24,27,28,29,30,31,32] ++ ([36,37,38,39,40,45,46,47,48,49,50,51,52,54,55] ++ ([56,57,58,59,60,63,64,65,66,67,68,72,73,74,75] ++ ([76,81,82,83,84,90,91,92,93,94,95,96,99,100,101] ++ ([102,103,104,108,109,110,111,112,117,118,119,120,126,127,128] ++ ([135,136,137,138,139,140,144,145,146,147,148,153,154,155,156] ++ ([162,163,164,171,172,180,181,182,183,184,189,190,191,192,198] ++ ([199,200,207,208,216]))))))))) (chkL_app cS18_0 (chkL_app cS18_1 (chkL_app cS18_2 (chkL_app cS18_3 (chkL_app cS18_4 (chkL_app cS18_5 (chkL_app cS18_6 (chkL_app cS18_7 (cS18_8))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
