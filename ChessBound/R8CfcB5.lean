import ChessBound.R8CfEnd
/-! # Colour-free rows, `cB`: two marked men, type `bO`, 10 to 11 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cB10_0 : chkL tlX cB XL10 10 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB10_1 : chkL tlX cB XL10 10 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB10_2 : chkL tlX cB XL10 10 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cB10_3 : chkL tlX cB XL10 10 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cB10_4 : chkL tlX cB XL10 10 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cB10_5 : chkL tlX cB XL10 10 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cB10_6 : chkL tlX cB XL10 10 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cB10_7 : chkL tlX cB XL10 10 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cB10_8 : chkL tlX cB XL10 10 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cB10_9 : chkL tlX cB XL10 10 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cB10_10 : chkL tlX cB XL10 10 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cB10_11 : chkL tlX cB XL10 10 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,180] = true := by decide +kernel
theorem cB10_12 : chkL tlX cB XL10 10 [181,182,183,184,185,186,187,188,189,190,191,192,193,194,195] = true := by decide +kernel
theorem cB10_13 : chkL tlX cB XL10 10 [196,197,198,199,200,201,202,203,204,205,206,207,208,209,210] = true := by decide +kernel
theorem cB10_14 : chkL tlX cB XL10 10 [211,212,213,214,216,217,218,219,220,221,222] = true := by decide +kernel
theorem rcB10 : ∀ v < 225, 10 + sz v + (cB).μ ≤ 26 → chkR cB XL10 (sz v) v (10 + sz v + (cB).μ) (nth tlX [] (10 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,180] ++ ([181,182,183,184,185,186,187,188,189,190,191,192,193,194,195] ++ ([196,197,198,199,200,201,202,203,204,205,206,207,208,209,210] ++ ([211,212,213,214,216,217,218,219,220,221,222]))))))))))))))) (chkL_app cB10_0 (chkL_app cB10_1 (chkL_app cB10_2 (chkL_app cB10_3 (chkL_app cB10_4 (chkL_app cB10_5 (chkL_app cB10_6 (chkL_app cB10_7 (chkL_app cB10_8 (chkL_app cB10_9 (chkL_app cB10_10 (chkL_app cB10_11 (chkL_app cB10_12 (chkL_app cB10_13 (cB10_14))))))))))))))) (by decide +kernel)

theorem cB11_0 : chkL tlX cB XL11 11 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB11_1 : chkL tlX cB XL11 11 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB11_2 : chkL tlX cB XL11 11 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cB11_3 : chkL tlX cB XL11 11 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cB11_4 : chkL tlX cB XL11 11 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cB11_5 : chkL tlX cB XL11 11 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cB11_6 : chkL tlX cB XL11 11 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cB11_7 : chkL tlX cB XL11 11 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cB11_8 : chkL tlX cB XL11 11 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,135] = true := by decide +kernel
theorem cB11_9 : chkL tlX cB XL11 11 [136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] = true := by decide +kernel
theorem cB11_10 : chkL tlX cB XL11 11 [151,152,153,154,155,156,157,158,159,160,161,162,163,164,165] = true := by decide +kernel
theorem cB11_11 : chkL tlX cB XL11 11 [166,167,168,169,171,172,173,174,175,176,177,180,181,182,183] = true := by decide +kernel
theorem cB11_12 : chkL tlX cB XL11 11 [184,185,186,187,188,189,190,191,192,193,194,195,196,197,198] = true := by decide +kernel
theorem cB11_13 : chkL tlX cB XL11 11 [199,200,201,202,203,204,205,207,208,209,210,211,212,213,216] = true := by decide +kernel
theorem cB11_14 : chkL tlX cB XL11 11 [217,218,219,220,221] = true := by decide +kernel
theorem rcB11 : ∀ v < 225, 11 + sz v + (cB).μ ≤ 26 → chkR cB XL11 (sz v) v (11 + sz v + (cB).μ) (nth tlX [] (11 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,135] ++ ([136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] ++ ([151,152,153,154,155,156,157,158,159,160,161,162,163,164,165] ++ ([166,167,168,169,171,172,173,174,175,176,177,180,181,182,183] ++ ([184,185,186,187,188,189,190,191,192,193,194,195,196,197,198] ++ ([199,200,201,202,203,204,205,207,208,209,210,211,212,213,216] ++ ([217,218,219,220,221]))))))))))))))) (chkL_app cB11_0 (chkL_app cB11_1 (chkL_app cB11_2 (chkL_app cB11_3 (chkL_app cB11_4 (chkL_app cB11_5 (chkL_app cB11_6 (chkL_app cB11_7 (chkL_app cB11_8 (chkL_app cB11_9 (chkL_app cB11_10 (chkL_app cB11_11 (chkL_app cB11_12 (chkL_app cB11_13 (cB11_14))))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cg
