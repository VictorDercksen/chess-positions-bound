import ChessBound.R6CfEnd
/-! # Colour-free rows, `cS`: at most one checker, 14 to 15 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cS14_0 : chkL tlX cS XL14 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS14_1 : chkL tlX cS XL14 14 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cS14_2 : chkL tlX cS XL14 14 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] = true := by decide +kernel
theorem cS14_3 : chkL tlX cS XL14 14 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] = true := by decide +kernel
theorem cS14_4 : chkL tlX cS XL14 14 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] = true := by decide +kernel
theorem cS14_5 : chkL tlX cS XL14 14 [75,76,77,78,79,80,81,82,83,84,85,86,87,88,90] = true := by decide +kernel
theorem cS14_6 : chkL tlX cS XL14 14 [91,92,93,94,95,96,97,98,99,100,101,102,103,104,105] = true := by decide +kernel
theorem cS14_7 : chkL tlX cS XL14 14 [106,107,108,109,110,111,112,113,114,115,116,117,118,119,120] = true := by decide +kernel
theorem cS14_8 : chkL tlX cS XL14 14 [121,122,123,124,126,127,128,129,130,131,132,135,136,137,138] = true := by decide +kernel
theorem cS14_9 : chkL tlX cS XL14 14 [139,140,141,142,143,144,145,146,147,148,149,150,151,152,153] = true := by decide +kernel
theorem cS14_10 : chkL tlX cS XL14 14 [154,155,156,157,158,159,160,162,163,164,165,166,167,168,171] = true := by decide +kernel
theorem cS14_11 : chkL tlX cS XL14 14 [172,173,174,175,176,180,181,182,183,184,185,186,187,188,189] = true := by decide +kernel
theorem cS14_12 : chkL tlX cS XL14 14 [190,191,192,193,194,195,196,198,199,200,201,202,203,204,207] = true := by decide +kernel
theorem cS14_13 : chkL tlX cS XL14 14 [208,209,210,211,212,216,217,218,219,220] = true := by decide +kernel
theorem rcS14 : ∀ v < 225, 14 + sz v + (cS).μ ≤ 26 → chkR cS XL14 (sz v) v (14 + sz v + (cS).μ) (nth tlX [] (14 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] ++ ([45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ++ ([60,61,62,63,64,65,66,67,68,69,70,71,72,73,74] ++ ([75,76,77,78,79,80,81,82,83,84,85,86,87,88,90] ++ ([91,92,93,94,95,96,97,98,99,100,101,102,103,104,105] ++ ([106,107,108,109,110,111,112,113,114,115,116,117,118,119,120] ++ ([121,122,123,124,126,127,128,129,130,131,132,135,136,137,138] ++ ([139,140,141,142,143,144,145,146,147,148,149,150,151,152,153] ++ ([154,155,156,157,158,159,160,162,163,164,165,166,167,168,171] ++ ([172,173,174,175,176,180,181,182,183,184,185,186,187,188,189] ++ ([190,191,192,193,194,195,196,198,199,200,201,202,203,204,207] ++ ([208,209,210,211,212,216,217,218,219,220])))))))))))))) (chkL_app cS14_0 (chkL_app cS14_1 (chkL_app cS14_2 (chkL_app cS14_3 (chkL_app cS14_4 (chkL_app cS14_5 (chkL_app cS14_6 (chkL_app cS14_7 (chkL_app cS14_8 (chkL_app cS14_9 (chkL_app cS14_10 (chkL_app cS14_11 (chkL_app cS14_12 (cS14_13)))))))))))))) (by decide +kernel)

theorem cS15_0 : chkL tlX cS XL15 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = true := by decide +kernel
theorem cS15_1 : chkL tlX cS XL15 15 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] = true := by decide +kernel
theorem cS15_2 : chkL tlX cS XL15 15 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,45] = true := by decide +kernel
theorem cS15_3 : chkL tlX cS XL15 15 [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] = true := by decide +kernel
theorem cS15_4 : chkL tlX cS XL15 15 [61,62,63,64,65,66,67,68,69,70,71,72,73,74,75] = true := by decide +kernel
theorem cS15_5 : chkL tlX cS XL15 15 [76,77,78,79,81,82,83,84,85,86,87,90,91,92,93] = true := by decide +kernel
theorem cS15_6 : chkL tlX cS XL15 15 [94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] = true := by decide +kernel
theorem cS15_7 : chkL tlX cS XL15 15 [109,110,111,112,113,114,115,117,118,119,120,121,122,123,126] = true := by decide +kernel
theorem cS15_8 : chkL tlX cS XL15 15 [127,128,129,130,131,135,136,137,138,139,140,141,142,143,144] = true := by decide +kernel
theorem cS15_9 : chkL tlX cS XL15 15 [145,146,147,148,149,150,151,153,154,155,156,157,158,159,162] = true := by decide +kernel
theorem cS15_10 : chkL tlX cS XL15 15 [163,164,165,166,167,171,172,173,174,175,180,181,182,183,184] = true := by decide +kernel
theorem cS15_11 : chkL tlX cS XL15 15 [185,186,187,189,190,191,192,193,194,195,198,199,200,201,202] = true := by decide +kernel
theorem cS15_12 : chkL tlX cS XL15 15 [203,207,208,209,210,211,216,217,218,219] = true := by decide +kernel
theorem rcS15 : ∀ v < 225, 15 + sz v + (cS).μ ≤ 26 → chkR cS XL15 (sz v) v (15 + sz v + (cS).μ) (nth tlX [] (15 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++ ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] ++ ([30,31,32,33,34,35,36,37,38,39,40,41,42,43,45] ++ ([46,47,48,49,50,51,52,53,54,55,56,57,58,59,60] ++ ([61,62,63,64,65,66,67,68,69,70,71,72,73,74,75] ++ ([76,77,78,79,81,82,83,84,85,86,87,90,91,92,93] ++ ([94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] ++ ([109,110,111,112,113,114,115,117,118,119,120,121,122,123,126] ++ ([127,128,129,130,131,135,136,137,138,139,140,141,142,143,144] ++ ([145,146,147,148,149,150,151,153,154,155,156,157,158,159,162] ++ ([163,164,165,166,167,171,172,173,174,175,180,181,182,183,184] ++ ([185,186,187,189,190,191,192,193,194,195,198,199,200,201,202] ++ ([203,207,208,209,210,211,216,217,218,219]))))))))))))) (chkL_app cS15_0 (chkL_app cS15_1 (chkL_app cS15_2 (chkL_app cS15_3 (chkL_app cS15_4 (chkL_app cS15_5 (chkL_app cS15_6 (chkL_app cS15_7 (chkL_app cS15_8 (chkL_app cS15_9 (chkL_app cS15_10 (chkL_app cS15_11 (cS15_12))))))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cf
