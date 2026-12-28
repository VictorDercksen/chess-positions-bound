import ChessBound.R6CfEnd
/-! # Colour-free rows, `cS`: at most one checker, 2 to 3 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cS2_0 : chkL tlX cS XL2 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS2_1 : chkL tlX cS XL2 2 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cS2_2 : chkL tlX cS XL2 2 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cS2_3 : chkL tlX cS XL2 2 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cS2_4 : chkL tlX cS XL2 2 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cS2_5 : chkL tlX cS XL2 2 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cS2_6 : chkL tlX cS XL2 2 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cS2_7 : chkL tlX cS XL2 2 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cS2_8 : chkL tlX cS XL2 2 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cS2_9 : chkL tlX cS XL2 2 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cS2_10 : chkL tlX cS XL2 2 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cS2_11 : chkL tlX cS XL2 2 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cS2_12 : chkL tlX cS XL2 2 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cS2_13 : chkL tlX cS XL2 2 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cS2_14 : chkL tlX cS XL2 2 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcS2 : ∀ v < 225, 2 + sz v + (cS).μ ≤ 26 → chkR cS XL2 (sz v) v (2 + sz v + (cS).μ) (nth tlX [] (2 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cS2_0 (chkL_app cS2_1 (chkL_app cS2_2 (chkL_app cS2_3 (chkL_app cS2_4 (chkL_app cS2_5 (chkL_app cS2_6 (chkL_app cS2_7 (chkL_app cS2_8 (chkL_app cS2_9 (chkL_app cS2_10 (chkL_app cS2_11 (chkL_app cS2_12 (chkL_app cS2_13 (cS2_14))))))))))))))) (by decide +kernel)

theorem cS3_0 : chkL tlX cS XL3 3 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS3_1 : chkL tlX cS XL3 3 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cS3_2 : chkL tlX cS XL3 3 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cS3_3 : chkL tlX cS XL3 3 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cS3_4 : chkL tlX cS XL3 3 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cS3_5 : chkL tlX cS XL3 3 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cS3_6 : chkL tlX cS XL3 3 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cS3_7 : chkL tlX cS XL3 3 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cS3_8 : chkL tlX cS XL3 3 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cS3_9 : chkL tlX cS XL3 3 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cS3_10 : chkL tlX cS XL3 3 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cS3_11 : chkL tlX cS XL3 3 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cS3_12 : chkL tlX cS XL3 3 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cS3_13 : chkL tlX cS XL3 3 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cS3_14 : chkL tlX cS XL3 3 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcS3 : ∀ v < 225, 3 + sz v + (cS).μ ≤ 26 → chkR cS XL3 (sz v) v (3 + sz v + (cS).μ) (nth tlX [] (3 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cS3_0 (chkL_app cS3_1 (chkL_app cS3_2 (chkL_app cS3_3 (chkL_app cS3_4 (chkL_app cS3_5 (chkL_app cS3_6 (chkL_app cS3_7 (chkL_app cS3_8 (chkL_app cS3_9 (chkL_app cS3_10 (chkL_app cS3_11 (chkL_app cS3_12 (chkL_app cS3_13 (cS3_14))))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
