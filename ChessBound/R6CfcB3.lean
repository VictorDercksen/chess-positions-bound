import ChessBound.R6CfEnd
/-! # Colour-free rows, `cB`: two marked men, type `bO`, 6 to 7 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cB6_0 : chkL tlX cB XL6 6 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB6_1 : chkL tlX cB XL6 6 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB6_2 : chkL tlX cB XL6 6 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cB6_3 : chkL tlX cB XL6 6 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cB6_4 : chkL tlX cB XL6 6 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cB6_5 : chkL tlX cB XL6 6 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cB6_6 : chkL tlX cB XL6 6 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cB6_7 : chkL tlX cB XL6 6 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cB6_8 : chkL tlX cB XL6 6 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cB6_9 : chkL tlX cB XL6 6 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cB6_10 : chkL tlX cB XL6 6 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cB6_11 : chkL tlX cB XL6 6 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cB6_12 : chkL tlX cB XL6 6 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cB6_13 : chkL tlX cB XL6 6 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cB6_14 : chkL tlX cB XL6 6 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcB6 : ∀ v < 225, 6 + sz v + (cB).μ ≤ 26 → chkR cB XL6 (sz v) v (6 + sz v + (cB).μ) (nth tlX [] (6 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cB6_0 (chkL_app cB6_1 (chkL_app cB6_2 (chkL_app cB6_3 (chkL_app cB6_4 (chkL_app cB6_5 (chkL_app cB6_6 (chkL_app cB6_7 (chkL_app cB6_8 (chkL_app cB6_9 (chkL_app cB6_10 (chkL_app cB6_11 (chkL_app cB6_12 (chkL_app cB6_13 (cB6_14))))))))))))))) (by decide +kernel)

theorem cB7_0 : chkL tlX cB XL7 7 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB7_1 : chkL tlX cB XL7 7 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB7_2 : chkL tlX cB XL7 7 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cB7_3 : chkL tlX cB XL7 7 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cB7_4 : chkL tlX cB XL7 7 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cB7_5 : chkL tlX cB XL7 7 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cB7_6 : chkL tlX cB XL7 7 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cB7_7 : chkL tlX cB XL7 7 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cB7_8 : chkL tlX cB XL7 7 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cB7_9 : chkL tlX cB XL7 7 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cB7_10 : chkL tlX cB XL7 7 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cB7_11 : chkL tlX cB XL7 7 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] = true := by decide +kernel
theorem cB7_12 : chkL tlX cB XL7 7 [180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem cB7_13 : chkL tlX cB XL7 7 [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] = true := by decide +kernel
theorem cB7_14 : chkL tlX cB XL7 7 [210,211,212,213,214,215,216,217,218,219,220,221,222,223,224] = true := by decide +kernel
theorem rcB7 : ∀ v < 225, 7 + sz v + (cB).μ ≤ 26 → chkR cB XL7 (sz v) v (7 + sz v + (cB).μ) (nth tlX [] (7 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,179] ++ ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,197,198,199,200,201,202,203,204,205,206,207,208,209] ++ ([210,211,212,213,214,215,216,217,218,219,220,221,222,223,224]))))))))))))))) (chkL_app cB7_0 (chkL_app cB7_1 (chkL_app cB7_2 (chkL_app cB7_3 (chkL_app cB7_4 (chkL_app cB7_5 (chkL_app cB7_6 (chkL_app cB7_7 (chkL_app cB7_8 (chkL_app cB7_9 (chkL_app cB7_10 (chkL_app cB7_11 (chkL_app cB7_12 (chkL_app cB7_13 (cB7_14))))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
