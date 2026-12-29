import ChessBound.R6CfEnd
/-! # Colour-free rows, `cA`: two marked men, all types but `bO`, 0 to 1 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cA0_0 : chkL tlX cA XL0 0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cA0_1 : chkL tlX cA XL0 0 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cA0_2 : chkL tlX cA XL0 0 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cA0_3 : chkL tlX cA XL0 0 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cA0_4 : chkL tlX cA XL0 0 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cA0_5 : chkL tlX cA XL0 0 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cA0_6 : chkL tlX cA XL0 0 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cA0_7 : chkL tlX cA XL0 0 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cA0_8 : chkL tlX cA XL0 0 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cA0_9 : chkL tlX cA XL0 0 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cA0_10 : chkL tlX cA XL0 0 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cA0_11 : chkL tlX cA XL0 0 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cA0_12 : chkL tlX cA XL0 0 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cA0_13 : chkL tlX cA XL0 0 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cA0_14 : chkL tlX cA XL0 0 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcA0 : ∀ v < 225, 0 + sz v + (cA).μ ≤ 26 → chkR cA XL0 (sz v) v (0 + sz v + (cA).μ) (nth tlX [] (0 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cA0_0 (chkL_app cA0_1 (chkL_app cA0_2 (chkL_app cA0_3 (chkL_app cA0_4 (chkL_app cA0_5 (chkL_app cA0_6 (chkL_app cA0_7 (chkL_app cA0_8 (chkL_app cA0_9 (chkL_app cA0_10 (chkL_app cA0_11 (chkL_app cA0_12 (chkL_app cA0_13 (cA0_14))))))))))))))) (by decide +kernel)

theorem cA1_0 : chkL tlX cA XL1 1 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cA1_1 : chkL tlX cA XL1 1 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cA1_2 : chkL tlX cA XL1 1 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cA1_3 : chkL tlX cA XL1 1 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cA1_4 : chkL tlX cA XL1 1 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cA1_5 : chkL tlX cA XL1 1 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cA1_6 : chkL tlX cA XL1 1 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cA1_7 : chkL tlX cA XL1 1 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cA1_8 : chkL tlX cA XL1 1 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cA1_9 : chkL tlX cA XL1 1 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cA1_10 : chkL tlX cA XL1 1 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cA1_11 : chkL tlX cA XL1 1 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cA1_12 : chkL tlX cA XL1 1 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cA1_13 : chkL tlX cA XL1 1 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cA1_14 : chkL tlX cA XL1 1 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcA1 : ∀ v < 225, 1 + sz v + (cA).μ ≤ 26 → chkR cA XL1 (sz v) v (1 + sz v + (cA).μ) (nth tlX [] (1 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cA1_0 (chkL_app cA1_1 (chkL_app cA1_2 (chkL_app cA1_3 (chkL_app cA1_4 (chkL_app cA1_5 (chkL_app cA1_6 (chkL_app cA1_7 (chkL_app cA1_8 (chkL_app cA1_9 (chkL_app cA1_10 (chkL_app cA1_11 (chkL_app cA1_12 (chkL_app cA1_13 (cA1_14))))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
