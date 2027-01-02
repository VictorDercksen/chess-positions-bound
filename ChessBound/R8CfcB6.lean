import ChessBound.R8CfEnd
/-! # Colour-free rows, `cB`: two marked men, type `bO`, 12 to 13 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cB12_0 : chkL tlX cB XL12 12 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB12_1 : chkL tlX cB XL12 12 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB12_2 : chkL tlX cB XL12 12 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cB12_3 : chkL tlX cB XL12 12 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cB12_4 : chkL tlX cB XL12 12 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cB12_5 : chkL tlX cB XL12 12 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,90] = true := by decide +kernel
theorem cB12_6 : chkL tlX cB XL12 12 [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105] = true := by decide +kernel
theorem cB12_7 : chkL tlX cB XL12 12 [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120] = true := by decide +kernel
theorem cB12_8 : chkL tlX cB XL12 12 [121,122,123,124,126,127,128,129,130,131,132,135,136,137,138] = true := by decide +kernel
theorem cB12_9 : chkL tlX cB XL12 12 [139,140,141,142,143,144,145,146,147,148,149,150,151,152,153] = true := by decide +kernel
theorem cB12_10 : chkL tlX cB XL12 12 [154,155,156,157,158,159,160,162,163,164,165,166,167,168,171] = true := by decide +kernel
theorem cB12_11 : chkL tlX cB XL12 12 [172,173,174,175,176,180,181,182,183,184,185,186,187,188,189] = true := by decide +kernel
theorem cB12_12 : chkL tlX cB XL12 12 [190,191,192,193,194,195,196,198,199,200,201,202,203,204,207] = true := by decide +kernel
theorem cB12_13 : chkL tlX cB XL12 12 [208,209,210,211,212,216,217,218,219,220] = true := by decide +kernel
theorem rcB12 : ∀ v < 225, 12 + sz v + (cB).μ ≤ 26 → chkR cB XL12 (sz v) v (12 + sz v + (cB).μ) (nth tlX [] (12 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,90] ++ ([91,92,93,94,95,96,97,98,99,100,101,102,103,104,105] ++ ([106,107,108,109,110,111,112,113,114,115,116,117,118,119,120] ++ ([121,122,123,124,126,127,128,129,130,131,132,135,136,137,138] ++ ([139,140,141,142,143,144,145,146,147,148,149,150,151,152,153] ++ ([154,155,156,157,158,159,160,162,163,164,165,166,167,168,171] ++ ([172,173,174,175,176,180,181,182,183,184,185,186,187,188,189] ++ ([190,191,192,193,194,195,196,198,199,200,201,202,203,204,207] ++ ([208,209,210,211,212,216,217,218,219,220])))))))))))))) (chkL_app cB12_0 (chkL_app cB12_1 (chkL_app cB12_2 (chkL_app cB12_3 (chkL_app cB12_4 (chkL_app cB12_5 (chkL_app cB12_6 (chkL_app cB12_7 (chkL_app cB12_8 (chkL_app cB12_9 (chkL_app cB12_10 (chkL_app cB12_11 (chkL_app cB12_12 (cB12_13)))))))))))))) (by decide +kernel)

theorem cB13_0 : chkL tlX cB XL13 13 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cB13_1 : chkL tlX cB XL13 13 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cB13_2 : chkL tlX cB XL13 13 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,45] = true := by decide +kernel
theorem cB13_3 : chkL tlX cB XL13 13 [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] = true := by decide +kernel
theorem cB13_4 : chkL tlX cB XL13 13 [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75] = true := by decide +kernel
theorem cB13_5 : chkL tlX cB XL13 13 [76,77,78,79,81,82,83,84,85,86,87,90,91,92,93] = true := by decide +kernel
theorem cB13_6 : chkL tlX cB XL13 13 [94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] = true := by decide +kernel
theorem cB13_7 : chkL tlX cB XL13 13 [109,110,111,112,113,114,115,117,118,119,120,121,122,123,126] = true := by decide +kernel
theorem cB13_8 : chkL tlX cB XL13 13 [127,128,129,130,131,135,136,137,138,139,140,141,142,143,144] = true := by decide +kernel
theorem cB13_9 : chkL tlX cB XL13 13 [145,146,147,148,149,150,151,153,154,155,156,157,158,159,162] = true := by decide +kernel
theorem cB13_10 : chkL tlX cB XL13 13 [163,164,165,166,167,171,172,173,174,175,180,181,182,183,184] = true := by decide +kernel
theorem cB13_11 : chkL tlX cB XL13 13 [185,186,187,189,190,191,192,193,194,195,198,199,200,201,202] = true := by decide +kernel
theorem cB13_12 : chkL tlX cB XL13 13 [203,207,208,209,210,211,216,217,218,219] = true := by decide +kernel
theorem rcB13 : ∀ v < 225, 13 + sz v + (cB).μ ≤ 26 → chkR cB XL13 (sz v) v (13 + sz v + (cB).μ) (nth tlX [] (13 + sz v + (cB).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,45] ++ ([46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] ++ ([61,62,63,64,65,66,67,68,69,70,71,72,73,74,75] ++ ([76,77,78,79,81,82,83,84,85,86,87,90,91,92,93] ++ ([94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] ++ ([109,110,111,112,113,114,115,117,118,119,120,121,122,123,126] ++ ([127,128,129,130,131,135,136,137,138,139,140,141,142,143,144] ++ ([145,146,147,148,149,150,151,153,154,155,156,157,158,159,162] ++ ([163,164,165,166,167,171,172,173,174,175,180,181,182,183,184] ++ ([185,186,187,189,190,191,192,193,194,195,198,199,200,201,202] ++ ([203,207,208,209,210,211,216,217,218,219]))))))))))))) (chkL_app cB13_0 (chkL_app cB13_1 (chkL_app cB13_2 (chkL_app cB13_3 (chkL_app cB13_4 (chkL_app cB13_5 (chkL_app cB13_6 (chkL_app cB13_7 (chkL_app cB13_8 (chkL_app cB13_9 (chkL_app cB13_10 (chkL_app cB13_11 (cB13_12))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cg
