import ChessBound.R6CfEnd
/-! # Colour-free rows, `cQ`: one marked man and a pawn, 14 to 15 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cQ14_0 : chkL tlX cQ XL14 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cQ14_1 : chkL tlX cQ XL14 14 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cQ14_2 : chkL tlX cQ XL14 14 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,45] = true := by decide +kernel
theorem cQ14_3 : chkL tlX cQ XL14 14 [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] = true := by decide +kernel
theorem cQ14_4 : chkL tlX cQ XL14 14 [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75] = true := by decide +kernel
theorem cQ14_5 : chkL tlX cQ XL14 14 [76,77,78,79,81,82,83,84,85,86,87,90,91,92,93] = true := by decide +kernel
theorem cQ14_6 : chkL tlX cQ XL14 14 [94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] = true := by decide +kernel
theorem cQ14_7 : chkL tlX cQ XL14 14 [109,110,111,112,113,114,115,117,118,119,120,121,122,123,126] = true := by decide +kernel
theorem cQ14_8 : chkL tlX cQ XL14 14 [127,128,129,130,131,135,136,137,138,139,140,141,142,143,144] = true := by decide +kernel
theorem cQ14_9 : chkL tlX cQ XL14 14 [145,146,147,148,149,150,151,153,154,155,156,157,158,159,162] = true := by decide +kernel
theorem cQ14_10 : chkL tlX cQ XL14 14 [163,164,165,166,167,171,172,173,174,175,180,181,182,183,184] = true := by decide +kernel
theorem cQ14_11 : chkL tlX cQ XL14 14 [185,186,187,189,190,191,192,193,194,195,198,199,200,201,202] = true := by decide +kernel
theorem cQ14_12 : chkL tlX cQ XL14 14 [203,207,208,209,210,211,216,217,218,219] = true := by decide +kernel
theorem rcQ14 : ∀ v < 225, 14 + sz v + (cQ).μ ≤ 26 → chkR cQ XL14 (sz v) v (14 + sz v + (cQ).μ) (nth tlX [] (14 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,45] ++ ([46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] ++ ([61,62,63,64,65,66,67,68,69,70,71,72,73,74,75] ++ ([76,77,78,79,81,82,83,84,85,86,87,90,91,92,93] ++ ([94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] ++ ([109,110,111,112,113,114,115,117,118,119,120,121,122,123,126] ++ ([127,128,129,130,131,135,136,137,138,139,140,141,142,143,144] ++ ([145,146,147,148,149,150,151,153,154,155,156,157,158,159,162] ++ ([163,164,165,166,167,171,172,173,174,175,180,181,182,183,184] ++ ([185,186,187,189,190,191,192,193,194,195,198,199,200,201,202] ++ ([203,207,208,209,210,211,216,217,218,219]))))))))))))) (chkL_app cQ14_0 (chkL_app cQ14_1 (chkL_app cQ14_2 (chkL_app cQ14_3 (chkL_app cQ14_4 (chkL_app cQ14_5 (chkL_app cQ14_6 (chkL_app cQ14_7 (chkL_app cQ14_8 (chkL_app cQ14_9 (chkL_app cQ14_10 (chkL_app cQ14_11 (cQ14_12))))))))))))) (by decide +kernel)

theorem cQ15_0 : chkL tlX cQ XL15 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cQ15_1 : chkL tlX cQ XL15 15 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cQ15_2 : chkL tlX cQ XL15 15 [30,31,32,33,34,36,37,38,39,40,41,42,45,46,47] = true := by decide +kernel
theorem cQ15_3 : chkL tlX cQ XL15 15 [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] = true := by decide +kernel
theorem cQ15_4 : chkL tlX cQ XL15 15 [63,64,65,66,67,68,69,70,72,73,74,75,76,77,78] = true := by decide +kernel
theorem cQ15_5 : chkL tlX cQ XL15 15 [81,82,83,84,85,86,90,91,92,93,94,95,96,97,98] = true := by decide +kernel
theorem cQ15_6 : chkL tlX cQ XL15 15 [99,100,101,102,103,104,105,106,108,109,110,111,112,113,114] = true := by decide +kernel
theorem cQ15_7 : chkL tlX cQ XL15 15 [117,118,119,120,121,122,126,127,128,129,130,135,136,137,138] = true := by decide +kernel
theorem cQ15_8 : chkL tlX cQ XL15 15 [139,140,141,142,144,145,146,147,148,149,150,153,154,155,156] = true := by decide +kernel
theorem cQ15_9 : chkL tlX cQ XL15 15 [157,158,162,163,164,165,166,171,172,173,174,180,181,182,183] = true := by decide +kernel
theorem cQ15_10 : chkL tlX cQ XL15 15 [184,185,186,189,190,191,192,193,194,198,199,200,201,202,207] = true := by decide +kernel
theorem cQ15_11 : chkL tlX cQ XL15 15 [208,209,210,216,217,218] = true := by decide +kernel
theorem rcQ15 : ∀ v < 225, 15 + sz v + (cQ).μ ≤ 26 → chkR cQ XL15 (sz v) v (15 + sz v + (cQ).μ) (nth tlX [] (15 + sz v + (cQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,36,37,38,39,40,41,42,45,46,47] ++ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] ++ ([63,64,65,66,67,68,69,70,72,73,74,75,76,77,78] ++ ([81,82,83,84,85,86,90,91,92,93,94,95,96,97,98] ++ ([99,100,101,102,103,104,105,106,108,109,110,111,112,113,114] ++ ([117,118,119,120,121,122,126,127,128,129,130,135,136,137,138] ++ ([139,140,141,142,144,145,146,147,148,149,150,153,154,155,156] ++ ([157,158,162,163,164,165,166,171,172,173,174,180,181,182,183] ++ ([184,185,186,189,190,191,192,193,194,198,199,200,201,202,207] ++ ([208,209,210,216,217,218])))))))))))) (chkL_app cQ15_0 (chkL_app cQ15_1 (chkL_app cQ15_2 (chkL_app cQ15_3 (chkL_app cQ15_4 (chkL_app cQ15_5 (chkL_app cQ15_6 (chkL_app cQ15_7 (chkL_app cQ15_8 (chkL_app cQ15_9 (chkL_app cQ15_10 (cQ15_11)))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
