import ChessBound.R6CfEnd
/-! # Colour-free rows, `cQ`: one marked man and a pawn, 12 to 13 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cQ12_0 : chkL tlX cQ XL12 12 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cQ12_1 : chkL tlX cQ XL12 12 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cQ12_2 : chkL tlX cQ XL12 12 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cQ12_3 : chkL tlX cQ XL12 12 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cQ12_4 : chkL tlX cQ XL12 12 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cQ12_5 : chkL tlX cQ XL12 12 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] = true := by decide +kernel
theorem cQ12_6 : chkL tlX cQ XL12 12 [90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] = true := by decide +kernel
theorem cQ12_7 : chkL tlX cQ XL12 12 [105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] = true := by decide +kernel
theorem cQ12_8 : chkL tlX cQ XL12 12 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,135] = true := by decide +kernel
theorem cQ12_9 : chkL tlX cQ XL12 12 [136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] = true := by decide +kernel
theorem cQ12_10 : chkL tlX cQ XL12 12 [151,152,153,154,155,156,157,158,159,160,161,162,163,164,165] = true := by decide +kernel
theorem cQ12_11 : chkL tlX cQ XL12 12 [166,167,168,169,171,172,173,174,175,176,177,180,181,182,183] = true := by decide +kernel
theorem cQ12_12 : chkL tlX cQ XL12 12 [184,185,186,187,188,189,190,191,192,193,194,195,196,197,198] = true := by decide +kernel
theorem cQ12_13 : chkL tlX cQ XL12 12 [199,200,201,202,203,204,205,207,208,209,210,211,212,213,216] = true := by decide +kernel
theorem cQ12_14 : chkL tlX cQ XL12 12 [217,218,219,220,221] = true := by decide +kernel
theorem rcQ12 : ∀ v < 225, 12 + sz v + (cQ).μ ≤ 26 → chkR cQ XL12 (sz v) v (12 + sz v + (cQ).μ) (nth tlX [] (12 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,89] ++ ([90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] ++ ([105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ++ ([120,121,122,123,124,125,126,127,128,129,130,131,132,133,135] ++ ([136,137,138,139,140,141,142,143,144,145,146,147,148,149,150] ++ ([151,152,153,154,155,156,157,158,159,160,161,162,163,164,165] ++ ([166,167,168,169,171,172,173,174,175,176,177,180,181,182,183] ++ ([184,185,186,187,188,189,190,191,192,193,194,195,196,197,198] ++ ([199,200,201,202,203,204,205,207,208,209,210,211,212,213,216] ++ ([217,218,219,220,221]))))))))))))))) (chkL_app cQ12_0 (chkL_app cQ12_1 (chkL_app cQ12_2 (chkL_app cQ12_3 (chkL_app cQ12_4 (chkL_app cQ12_5 (chkL_app cQ12_6 (chkL_app cQ12_7 (chkL_app cQ12_8 (chkL_app cQ12_9 (chkL_app cQ12_10 (chkL_app cQ12_11 (chkL_app cQ12_12 (chkL_app cQ12_13 (cQ12_14))))))))))))))) (by decide +kernel)

theorem cQ13_0 : chkL tlX cQ XL13 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cQ13_1 : chkL tlX cQ XL13 13 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cQ13_2 : chkL tlX cQ XL13 13 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cQ13_3 : chkL tlX cQ XL13 13 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cQ13_4 : chkL tlX cQ XL13 13 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cQ13_5 : chkL tlX cQ XL13 13 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,90] = true := by decide +kernel
theorem cQ13_6 : chkL tlX cQ XL13 13 [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105] = true := by decide +kernel
theorem cQ13_7 : chkL tlX cQ XL13 13 [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120] = true := by decide +kernel
theorem cQ13_8 : chkL tlX cQ XL13 13 [121,122,123,124,126,127,128,129,130,131,132,135,136,137,138] = true := by decide +kernel
theorem cQ13_9 : chkL tlX cQ XL13 13 [139,140,141,142,143,144,145,146,147,148,149,150,151,152,153] = true := by decide +kernel
theorem cQ13_10 : chkL tlX cQ XL13 13 [154,155,156,157,158,159,160,162,163,164,165,166,167,168,171] = true := by decide +kernel
theorem cQ13_11 : chkL tlX cQ XL13 13 [172,173,174,175,176,180,181,182,183,184,185,186,187,188,189] = true := by decide +kernel
theorem cQ13_12 : chkL tlX cQ XL13 13 [190,191,192,193,194,195,196,198,199,200,201,202,203,204,207] = true := by decide +kernel
theorem cQ13_13 : chkL tlX cQ XL13 13 [208,209,210,211,212,216,217,218,219,220] = true := by decide +kernel
theorem rcQ13 : ∀ v < 225, 13 + sz v + (cQ).μ ≤ 26 → chkR cQ XL13 (sz v) v (13 + sz v + (cQ).μ) (nth tlX [] (13 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,90] ++ ([91,92,93,94,95,96,97,98,99,100,101,102,103,104,105] ++ ([106,107,108,109,110,111,112,113,114,115,116,117,118,119,120] ++ ([121,122,123,124,126,127,128,129,130,131,132,135,136,137,138] ++ ([139,140,141,142,143,144,145,146,147,148,149,150,151,152,153] ++ ([154,155,156,157,158,159,160,162,163,164,165,166,167,168,171] ++ ([172,173,174,175,176,180,181,182,183,184,185,186,187,188,189] ++ ([190,191,192,193,194,195,196,198,199,200,201,202,203,204,207] ++ ([208,209,210,211,212,216,217,218,219,220])))))))))))))) (chkL_app cQ13_0 (chkL_app cQ13_1 (chkL_app cQ13_2 (chkL_app cQ13_3 (chkL_app cQ13_4 (chkL_app cQ13_5 (chkL_app cQ13_6 (chkL_app cQ13_7 (chkL_app cQ13_8 (chkL_app cQ13_9 (chkL_app cQ13_10 (chkL_app cQ13_11 (chkL_app cQ13_12 (cQ13_13)))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
