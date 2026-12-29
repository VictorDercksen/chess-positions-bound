import ChessBound.R8CfEnd
/-! # Colour-free rows, `dA`: two marked men, all types but `bO`, 12 to 13 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem dA12_0 : chkL tlE dA XL12 12 [5,6,7,8,13,14,15,16,17,21,22,23,24,25,26] = true := by decide +kernel
theorem dA12_1 : chkL tlE dA XL12 12 [29,30,31,32,33,34,35,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem dA12_2 : chkL tlE dA XL12 12 [49,50,51,52,53,57,58,59,60,61,62,65,66,67,68] = true := by decide +kernel
theorem dA12_3 : chkL tlE dA XL12 12 [69,70,71,73,74,75,76,77,78,79,80,81,82,83,84] = true := by decide +kernel
theorem dA12_4 : chkL tlE dA XL12 12 [85,86,87,88,93,94,95,96,97,98,101,102,103,104,105] = true := by decide +kernel
theorem dA12_5 : chkL tlE dA XL12 12 [106,107,109,110,111,112,113,114,115,116,117,118,119,120,121] = true := by decide +kernel
theorem dA12_6 : chkL tlE dA XL12 12 [122,123,124,126,127,128,129,130,131,132,137,138,139,140,141] = true := by decide +kernel
theorem dA12_7 : chkL tlE dA XL12 12 [142,143,145,146,147,148,149,150,151,152,153,154,155,156,157] = true := by decide +kernel
theorem dA12_8 : chkL tlE dA XL12 12 [158,159,160,162,163,164,165,166,167,168,171,172,173,174,175] = true := by decide +kernel
theorem dA12_9 : chkL tlE dA XL12 12 [176,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem dA12_10 : chkL tlE dA XL12 12 [195,196,198,199,200,201,202,203,204,207,208,209,210,211,212] = true := by decide +kernel
theorem dA12_11 : chkL tlE dA XL12 12 [216,217,218,219,220] = true := by decide +kernel
theorem dA12_12 : chkL tlE dA XL12 12 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36,45,46,47,48,54,55,56,63,64,72,90,91,92,99,100,108,135,136,144,180] = true := by decide +kernel
theorem rdA12 : ∀ v < 225, 12 + sz v + (dA).μ ≤ 26 → chkR dA XL12 (sz v) v (12 + sz v + (dA).μ) (nth tlE [] (12 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [5,6,7,8,13,14,15,16,17,21,22,23,24,25,26] ++ ([29,30,31,32,33,34,35,37,38,39,40,41,42,43,44] ++ ([49,50,51,52,53,57,58,59,60,61,62,65,66,67,68] ++ ([69,70,71,73,74,75,76,77,78,79,80,81,82,83,84] ++ ([85,86,87,88,93,94,95,96,97,98,101,102,103,104,105] ++ ([106,107,109,110,111,112,113,114,115,116,117,118,119,120,121] ++ ([122,123,124,126,127,128,129,130,131,132,137,138,139,140,141] ++ ([142,143,145,146,147,148,149,150,151,152,153,154,155,156,157] ++ ([158,159,160,162,163,164,165,166,167,168,171,172,173,174,175] ++ ([176,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,198,199,200,201,202,203,204,207,208,209,210,211,212] ++ ([216,217,218,219,220] ++ ([0,1,2,3,4,9,10,11,12,18,19,20,27,28,36,45,46,47,48,54,55,56,63,64,72,90,91,92,99,100,108,135,136,144,180]))))))))))))) (chkL_app dA12_0 (chkL_app dA12_1 (chkL_app dA12_2 (chkL_app dA12_3 (chkL_app dA12_4 (chkL_app dA12_5 (chkL_app dA12_6 (chkL_app dA12_7 (chkL_app dA12_8 (chkL_app dA12_9 (chkL_app dA12_10 (chkL_app dA12_11 (dA12_12))))))))))))) (by decide +kernel)

theorem dA13_0 : chkL tlE dA XL13 13 [4,5,6,7,8,12,13,14,15,16,17,20,21,22,23] = true := by decide +kernel
theorem dA13_1 : chkL tlE dA XL13 13 [24,25,26,28,29,30,31,32,33,34,35,36,37,38,39] = true := by decide +kernel
theorem dA13_2 : chkL tlE dA XL13 13 [40,41,42,43,48,49,50,51,52,53,56,57,58,59,60] = true := by decide +kernel
theorem dA13_3 : chkL tlE dA XL13 13 [61,62,64,65,66,67,68,69,70,71,72,73,74,75,76] = true := by decide +kernel
theorem dA13_4 : chkL tlE dA XL13 13 [77,78,79,81,82,83,84,85,86,87,92,93,94,95,96] = true := by decide +kernel
theorem dA13_5 : chkL tlE dA XL13 13 [97,98,100,101,102,103,104,105,106,107,108,109,110,111,112] = true := by decide +kernel
theorem dA13_6 : chkL tlE dA XL13 13 [113,114,115,117,118,119,120,121,122,123,126,127,128,129,130] = true := by decide +kernel
theorem dA13_7 : chkL tlE dA XL13 13 [131,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem dA13_8 : chkL tlE dA XL13 13 [150,151,153,154,155,156,157,158,159,162,163,164,165,166,167] = true := by decide +kernel
theorem dA13_9 : chkL tlE dA XL13 13 [171,172,173,174,175,180,181,182,183,184,185,186,187,189,190] = true := by decide +kernel
theorem dA13_10 : chkL tlE dA XL13 13 [191,192,193,194,195,198,199,200,201,202,203,207,208,209,210] = true := by decide +kernel
theorem dA13_11 : chkL tlE dA XL13 13 [211,216,217,218,219] = true := by decide +kernel
theorem dA13_12 : chkL tlE dA XL13 13 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55,63,90,91,99,135] = true := by decide +kernel
theorem rdA13 : ∀ v < 225, 13 + sz v + (dA).μ ≤ 26 → chkR dA XL13 (sz v) v (13 + sz v + (dA).μ) (nth tlE [] (13 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [4,5,6,7,8,12,13,14,15,16,17,20,21,22,23] ++ ([24,25,26,28,29,30,31,32,33,34,35,36,37,38,39] ++ ([40,41,42,43,48,49,50,51,52,53,56,57,58,59,60] ++ ([61,62,64,65,66,67,68,69,70,71,72,73,74,75,76] ++ ([77,78,79,81,82,83,84,85,86,87,92,93,94,95,96] ++ ([97,98,100,101,102,103,104,105,106,107,108,109,110,111,112] ++ ([113,114,115,117,118,119,120,121,122,123,126,127,128,129,130] ++ ([131,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,153,154,155,156,157,158,159,162,163,164,165,166,167] ++ ([171,172,173,174,175,180,181,182,183,184,185,186,187,189,190] ++ ([191,192,193,194,195,198,199,200,201,202,203,207,208,209,210] ++ ([211,216,217,218,219] ++ ([0,1,2,3,9,10,11,18,19,27,45,46,47,54,55,63,90,91,99,135]))))))))))))) (chkL_app dA13_0 (chkL_app dA13_1 (chkL_app dA13_2 (chkL_app dA13_3 (chkL_app dA13_4 (chkL_app dA13_5 (chkL_app dA13_6 (chkL_app dA13_7 (chkL_app dA13_8 (chkL_app dA13_9 (chkL_app dA13_10 (chkL_app dA13_11 (dA13_12))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cg
