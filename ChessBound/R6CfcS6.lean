import ChessBound.R6CfEnd
/-! # Colour-free rows, `cS`: at most one checker, 12 to 13 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cS12_0 : chkL tlX cS XL12 12 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS12_1 : chkL tlX cS XL12 12 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cS12_2 : chkL tlX cS XL12 12 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cS12_3 : chkL tlX cS XL12 12 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cS12_4 : chkL tlX cS XL12 12 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cS12_5 : chkL tlX cS XL12 12 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cS12_6 : chkL tlX cS XL12 12 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cS12_7 : chkL tlX cS XL12 12 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cS12_8 : chkL tlX cS XL12 12 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] = true := by decide +kernel
theorem cS12_9 : chkL tlX cS XL12 12 [135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem cS12_10 : chkL tlX cS XL12 12 [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] = true := by decide +kernel
theorem cS12_11 : chkL tlX cS XL12 12 [165,166,167,168,169,170,171,172,173,174,175,176,177,178,180] = true := by decide +kernel
theorem cS12_12 : chkL tlX cS XL12 12 [181,182,183,184,185,186,187,188,189,190,191,192,193,194,195] = true := by decide +kernel
theorem cS12_13 : chkL tlX cS XL12 12 [196,197,198,199,200,201,202,203,204,205,206,207,208,209,210] = true := by decide +kernel
theorem cS12_14 : chkL tlX cS XL12 12 [211,212,213,214,216,217,218,219,220,221,222] = true := by decide +kernel
theorem rcS12 : ∀ v < 225, 12 + sz v + (cS).μ ≤ 26 → chkR cS XL12 (sz v) v (12 + sz v + (cS).μ) (nth tlX [] (12 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,134] ++ ([135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,152,153,154,155,156,157,158,159,160,161,162,163,164] ++ ([165,166,167,168,169,170,171,172,173,174,175,176,177,178,180] ++ ([181,182,183,184,185,186,187,188,189,190,191,192,193,194,195] ++ ([196,197,198,199,200,201,202,203,204,205,206,207,208,209,210] ++ ([211,212,213,214,216,217,218,219,220,221,222]))))))))))))))) (chkL_app cS12_0 (chkL_app cS12_1 (chkL_app cS12_2 (chkL_app cS12_3 (chkL_app cS12_4 (chkL_app cS12_5 (chkL_app cS12_6 (chkL_app cS12_7 (chkL_app cS12_8 (chkL_app cS12_9 (chkL_app cS12_10 (chkL_app cS12_11 (chkL_app cS12_12 (chkL_app cS12_13 (cS12_14))))))))))))))) (by decide +kernel)

theorem cS13_0 : chkL tlX cS XL13 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS13_1 : chkL tlX cS XL13 13 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cS13_2 : chkL tlX cS XL13 13 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cS13_3 : chkL tlX cS XL13 13 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cS13_4 : chkL tlX cS XL13 13 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cS13_5 : chkL tlX cS XL13 13 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cS13_6 : chkL tlX cS XL13 13 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cS13_7 : chkL tlX cS XL13 13 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cS13_8 : chkL tlX cS XL13 13 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,135] = true := by decide +kernel
theorem cS13_9 : chkL tlX cS XL13 13 [136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] = true := by decide +kernel
theorem cS13_10 : chkL tlX cS XL13 13 [151,152,153,154,155,156,157,158,159,160,161,162,163,164,165] = true := by decide +kernel
theorem cS13_11 : chkL tlX cS XL13 13 [166,167,168,169,171,172,173,174,175,176,177,180,181,182,183] = true := by decide +kernel
theorem cS13_12 : chkL tlX cS XL13 13 [184,185,186,187,188,189,190,191,192,193,194,195,196,197,198] = true := by decide +kernel
theorem cS13_13 : chkL tlX cS XL13 13 [199,200,201,202,203,204,205,207,208,209,210,211,212,213,216] = true := by decide +kernel
theorem cS13_14 : chkL tlX cS XL13 13 [217,218,219,220,221] = true := by decide +kernel
theorem rcS13 : ∀ v < 225, 13 + sz v + (cS).μ ≤ 26 → chkR cS XL13 (sz v) v (13 + sz v + (cS).μ) (nth tlX [] (13 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,135] ++ ([136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] ++ ([151,152,153,154,155,156,157,158,159,160,161,162,163,164,165] ++ ([166,167,168,169,171,172,173,174,175,176,177,180,181,182,183] ++ ([184,185,186,187,188,189,190,191,192,193,194,195,196,197,198] ++ ([199,200,201,202,203,204,205,207,208,209,210,211,212,213,216] ++ ([217,218,219,220,221]))))))))))))))) (chkL_app cS13_0 (chkL_app cS13_1 (chkL_app cS13_2 (chkL_app cS13_3 (chkL_app cS13_4 (chkL_app cS13_5 (chkL_app cS13_6 (chkL_app cS13_7 (chkL_app cS13_8 (chkL_app cS13_9 (chkL_app cS13_10 (chkL_app cS13_11 (chkL_app cS13_12 (chkL_app cS13_13 (cS13_14))))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
