import ChessBound.R6CfEnd
/-! # Colour-free rows, `dS`: at most one checker, 14 to 15 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem dS14_0 : chkL tlE dS XL14 14 [5,6,7,8,13,14,15,16,17,21,22,23,24,25,26] = true := by decide +kernel
theorem dS14_1 : chkL tlE dS XL14 14 [29,30,31,32,33,34,35,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem dS14_2 : chkL tlE dS XL14 14 [49,50,51,52,53,57,58,59,60,61,62,65,66,67,68] = true := by decide +kernel
theorem dS14_3 : chkL tlE dS XL14 14 [69,70,71,73,74,75,76,77,78,79,80,81,82,83,84] = true := by decide +kernel
theorem dS14_4 : chkL tlE dS XL14 14 [85,86,87,88,93,94,95,96,97,98,101,102,103,104,105] = true := by decide +kernel
theorem dS14_5 : chkL tlE dS XL14 14 [106,107,109,110,111,112,113,114,115,116,117,118,119,120,121] = true := by decide +kernel
theorem dS14_6 : chkL tlE dS XL14 14 [122,123,124,126,127,128,129,130,131,132,137,138,139,140,141] = true := by decide +kernel
theorem dS14_7 : chkL tlE dS XL14 14 [142,143,145,146,147,148,149,150,151,152,153,154,155,156,157] = true := by decide +kernel
theorem dS14_8 : chkL tlE dS XL14 14 [158,159,160,162,163,164,165,166,167,168,171,172,173,174,175] = true := by decide +kernel
theorem dS14_9 : chkL tlE dS XL14 14 [176,181,182,183,184,185,186,187,188,189,190,191,192,193,194] = true := by decide +kernel
theorem dS14_10 : chkL tlE dS XL14 14 [195,196,198,199,200,201,202,203,204,207,208,209,210,211,212] = true := by decide +kernel
theorem dS14_11 : chkL tlE dS XL14 14 [216,217,218,219,220] = true := by decide +kernel
theorem dS14_12 : chkL tlE dS XL14 14 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36,45,46,47,48,54,55,56,63,64,72,90,91,92,99,100,108,135,136,144,180] = true := by decide +kernel
theorem rdS14 : ∀ v < 225, 14 + sz v + (dS).μ ≤ 26 → chkR dS XL14 (sz v) v (14 + sz v + (dS).μ) (nth tlE [] (14 + sz v + (dS).μ)) = true :=
  chkL_ok (vs := [5,6,7,8,13,14,15,16,17,21,22,23,24,25,26] ++ ([29,30,31,32,33,34,35,37,38,39,40,41,42,43,44] ++ ([49,50,51,52,53,57,58,59,60,61,62,65,66,67,68] ++ ([69,70,71,73,74,75,76,77,78,79,80,81,82,83,84] ++ ([85,86,87,88,93,94,95,96,97,98,101,102,103,104,105] ++ ([106,107,109,110,111,112,113,114,115,116,117,118,119,120,121] ++ ([122,123,124,126,127,128,129,130,131,132,137,138,139,140,141] ++ ([142,143,145,146,147,148,149,150,151,152,153,154,155,156,157] ++ ([158,159,160,162,163,164,165,166,167,168,171,172,173,174,175] ++ ([176,181,182,183,184,185,186,187,188,189,190,191,192,193,194] ++ ([195,196,198,199,200,201,202,203,204,207,208,209,210,211,212] ++ ([216,217,218,219,220] ++ ([0,1,2,3,4,9,10,11,12,18,19,20,27,28,36,45,46,47,48,54,55,56,63,64,72,90,91,92,99,100,108,135,136,144,180]))))))))))))) (chkL_app dS14_0 (chkL_app dS14_1 (chkL_app dS14_2 (chkL_app dS14_3 (chkL_app dS14_4 (chkL_app dS14_5 (chkL_app dS14_6 (chkL_app dS14_7 (chkL_app dS14_8 (chkL_app dS14_9 (chkL_app dS14_10 (chkL_app dS14_11 (dS14_12))))))))))))) (by decide +kernel)

theorem dS15_0 : chkL tlE dS XL15 15 [4,5,6,7,8,12,13,14,15,16,17,20,21,22,23] = true := by decide +kernel
theorem dS15_1 : chkL tlE dS XL15 15 [24,25,26,28,29,30,31,32,33,34,35,36,37,38,39] = true := by decide +kernel
theorem dS15_2 : chkL tlE dS XL15 15 [40,41,42,43,48,49,50,51,52,53,56,57,58,59,60] = true := by decide +kernel
theorem dS15_3 : chkL tlE dS XL15 15 [61,62,64,65,66,67,68,69,70,71,72,73,74,75,76] = true := by decide +kernel
theorem dS15_4 : chkL tlE dS XL15 15 [77,78,79,81,82,83,84,85,86,87,92,93,94,95,96] = true := by decide +kernel
theorem dS15_5 : chkL tlE dS XL15 15 [97,98,100,101,102,103,104,105,106,107,108,109,110,111,112] = true := by decide +kernel
theorem dS15_6 : chkL tlE dS XL15 15 [113,114,115,117,118,119,120,121,122,123,126,127,128,129,130] = true := by decide +kernel
theorem dS15_7 : chkL tlE dS XL15 15 [131,136,137,138,139,140,141,142,143,144,145,146,147,148,149] = true := by decide +kernel
theorem dS15_8 : chkL tlE dS XL15 15 [150,151,153,154,155,156,157,158,159,162,163,164,165,166,167] = true := by decide +kernel
theorem dS15_9 : chkL tlE dS XL15 15 [171,172,173,174,175,180,181,182,183,184,185,186,187,189,190] = true := by decide +kernel
theorem dS15_10 : chkL tlE dS XL15 15 [191,192,193,194,195,198,199,200,201,202,203,207,208,209,210] = true := by decide +kernel
theorem dS15_11 : chkL tlE dS XL15 15 [211,216,217,218,219] = true := by decide +kernel
theorem dS15_12 : chkL tlE dS XL15 15 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55,63,90,91,99,135] = true := by decide +kernel
theorem rdS15 : ∀ v < 225, 15 + sz v + (dS).μ ≤ 26 → chkR dS XL15 (sz v) v (15 + sz v + (dS).μ) (nth tlE [] (15 + sz v + (dS).μ)) = true :=
  chkL_ok (vs := [4,5,6,7,8,12,13,14,15,16,17,20,21,22,23] ++ ([24,25,26,28,29,30,31,32,33,34,35,36,37,38,39] ++ ([40,41,42,43,48,49,50,51,52,53,56,57,58,59,60] ++ ([61,62,64,65,66,67,68,69,70,71,72,73,74,75,76] ++ ([77,78,79,81,82,83,84,85,86,87,92,93,94,95,96] ++ ([97,98,100,101,102,103,104,105,106,107,108,109,110,111,112] ++ ([113,114,115,117,118,119,120,121,122,123,126,127,128,129,130] ++ ([131,136,137,138,139,140,141,142,143,144,145,146,147,148,149] ++ ([150,151,153,154,155,156,157,158,159,162,163,164,165,166,167] ++ ([171,172,173,174,175,180,181,182,183,184,185,186,187,189,190] ++ ([191,192,193,194,195,198,199,200,201,202,203,207,208,209,210] ++ ([211,216,217,218,219] ++ ([0,1,2,3,9,10,11,18,19,27,45,46,47,54,55,63,90,91,99,135]))))))))))))) (chkL_app dS15_0 (chkL_app dS15_1 (chkL_app dS15_2 (chkL_app dS15_3 (chkL_app dS15_4 (chkL_app dS15_5 (chkL_app dS15_6 (chkL_app dS15_7 (chkL_app dS15_8 (chkL_app dS15_9 (chkL_app dS15_10 (chkL_app dS15_11 (dS15_12))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
