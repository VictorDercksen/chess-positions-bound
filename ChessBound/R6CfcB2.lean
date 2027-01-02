import ChessBound.R6CfEnd
/-! # Colour-free rows, `cB`: two marked men, type `bO`, 4 to 5 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cB4_0 : chkL tlX cB XL4 4 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB4_1 : chkL tlX cB XL4 4 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB4_2 : chkL tlX cB XL4 4 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cB4_3 : chkL tlX cB XL4 4 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cB4_4 : chkL tlX cB XL4 4 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cB4_5 : chkL tlX cB XL4 4 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cB4_6 : chkL tlX cB XL4 4 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cB4_7 : chkL tlX cB XL4 4 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cB4_8 : chkL tlX cB XL4 4 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cB4_9 : chkL tlX cB XL4 4 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cB4_10 : chkL tlX cB XL4 4 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cB4_11 : chkL tlX cB XL4 4 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cB4_12 : chkL tlX cB XL4 4 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cB4_13 : chkL tlX cB XL4 4 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cB4_14 : chkL tlX cB XL4 4 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcB4 : ∀ v < 225, 4 + sz v + (cB).μ ≤ 26 → chkR cB XL4 (sz v) v (4 + sz v + (cB).μ) (nth tlX [] (4 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cB4_0 (chkL_app cB4_1 (chkL_app cB4_2 (chkL_app cB4_3 (chkL_app cB4_4 (chkL_app cB4_5 (chkL_app cB4_6 (chkL_app cB4_7 (chkL_app cB4_8 (chkL_app cB4_9 (chkL_app cB4_10 (chkL_app cB4_11 (chkL_app cB4_12 (chkL_app cB4_13 (cB4_14))))))))))))))) (by decide +kernel)

theorem cB5_0 : chkL tlX cB XL5 5 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB5_1 : chkL tlX cB XL5 5 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB5_2 : chkL tlX cB XL5 5 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cB5_3 : chkL tlX cB XL5 5 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cB5_4 : chkL tlX cB XL5 5 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cB5_5 : chkL tlX cB XL5 5 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cB5_6 : chkL tlX cB XL5 5 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cB5_7 : chkL tlX cB XL5 5 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cB5_8 : chkL tlX cB XL5 5 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cB5_9 : chkL tlX cB XL5 5 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cB5_10 : chkL tlX cB XL5 5 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cB5_11 : chkL tlX cB XL5 5 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cB5_12 : chkL tlX cB XL5 5 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cB5_13 : chkL tlX cB XL5 5 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cB5_14 : chkL tlX cB XL5 5 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcB5 : ∀ v < 225, 5 + sz v + (cB).μ ≤ 26 → chkR cB XL5 (sz v) v (5 + sz v + (cB).μ) (nth tlX [] (5 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cB5_0 (chkL_app cB5_1 (chkL_app cB5_2 (chkL_app cB5_3 (chkL_app cB5_4 (chkL_app cB5_5 (chkL_app cB5_6 (chkL_app cB5_7 (chkL_app cB5_8 (chkL_app cB5_9 (chkL_app cB5_10 (chkL_app cB5_11 (chkL_app cB5_12 (chkL_app cB5_13 (cB5_14))))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
