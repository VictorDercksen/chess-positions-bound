import ChessBound.R6CfEnd
/-! # Colour-free rows, `cA`: two marked men, all types but `bO`, 4 to 5 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cA4_0 : chkL tlX cA XL4 4 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cA4_1 : chkL tlX cA XL4 4 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cA4_2 : chkL tlX cA XL4 4 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cA4_3 : chkL tlX cA XL4 4 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cA4_4 : chkL tlX cA XL4 4 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cA4_5 : chkL tlX cA XL4 4 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cA4_6 : chkL tlX cA XL4 4 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cA4_7 : chkL tlX cA XL4 4 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cA4_8 : chkL tlX cA XL4 4 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cA4_9 : chkL tlX cA XL4 4 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cA4_10 : chkL tlX cA XL4 4 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cA4_11 : chkL tlX cA XL4 4 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cA4_12 : chkL tlX cA XL4 4 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cA4_13 : chkL tlX cA XL4 4 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cA4_14 : chkL tlX cA XL4 4 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcA4 : ∀ v < 225, 4 + sz v + (cA).μ ≤ 26 → chkR cA XL4 (sz v) v (4 + sz v + (cA).μ) (nth tlX [] (4 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cA4_0 (chkL_app cA4_1 (chkL_app cA4_2 (chkL_app cA4_3 (chkL_app cA4_4 (chkL_app cA4_5 (chkL_app cA4_6 (chkL_app cA4_7 (chkL_app cA4_8 (chkL_app cA4_9 (chkL_app cA4_10 (chkL_app cA4_11 (chkL_app cA4_12 (chkL_app cA4_13 (cA4_14))))))))))))))) (by decide +kernel)

theorem cA5_0 : chkL tlX cA XL5 5 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cA5_1 : chkL tlX cA XL5 5 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cA5_2 : chkL tlX cA XL5 5 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cA5_3 : chkL tlX cA XL5 5 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cA5_4 : chkL tlX cA XL5 5 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cA5_5 : chkL tlX cA XL5 5 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cA5_6 : chkL tlX cA XL5 5 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cA5_7 : chkL tlX cA XL5 5 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cA5_8 : chkL tlX cA XL5 5 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cA5_9 : chkL tlX cA XL5 5 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cA5_10 : chkL tlX cA XL5 5 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cA5_11 : chkL tlX cA XL5 5 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cA5_12 : chkL tlX cA XL5 5 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cA5_13 : chkL tlX cA XL5 5 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cA5_14 : chkL tlX cA XL5 5 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcA5 : ∀ v < 225, 5 + sz v + (cA).μ ≤ 26 → chkR cA XL5 (sz v) v (5 + sz v + (cA).μ) (nth tlX [] (5 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cA5_0 (chkL_app cA5_1 (chkL_app cA5_2 (chkL_app cA5_3 (chkL_app cA5_4 (chkL_app cA5_5 (chkL_app cA5_6 (chkL_app cA5_7 (chkL_app cA5_8 (chkL_app cA5_9 (chkL_app cA5_10 (chkL_app cA5_11 (chkL_app cA5_12 (chkL_app cA5_13 (cA5_14))))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
