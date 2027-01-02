import ChessBound.R8CfEnd
/-! # Colour-free rows, `dQ`: one marked man and a pawn, 15 to 17 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem dQ15_0 : chkL tlE dQ XL15 15 [3,4,5,6,7,8,11,12,13,14,15,16,17,19,20] = true := by decide +kernel
theorem dQ15_1 : chkL tlE dQ XL15 15 [21,22,23,24,25,26,27,28,29,30,31,32,33,34,36] = true := by decide +kernel
theorem dQ15_2 : chkL tlE dQ XL15 15 [37,38,39,40,41,42,47,48,49,50,51,52,53,55,56] = true := by decide +kernel
theorem dQ15_3 : chkL tlE dQ XL15 15 [57,58,59,60,61,62,63,64,65,66,67,68,69,70,72] = true := by decide +kernel
theorem dQ15_4 : chkL tlE dQ XL15 15 [73,74,75,76,77,78,81,82,83,84,85,86,91,92,93] = true := by decide +kernel
theorem dQ15_5 : chkL tlE dQ XL15 15 [94,95,96,97,98,99,100,101,102,103,104,105,106,108,109] = true := by decide +kernel
theorem dQ15_6 : chkL tlE dQ XL15 15 [110,111,112,113,114,117,118,119,120,121,122,126,127,128,129] = true := by decide +kernel
theorem dQ15_7 : chkL tlE dQ XL15 15 [130,135,136,137,138,139,140,141,142,144,145,146,147,148,149] = true := by decide +kernel
theorem dQ15_8 : chkL tlE dQ XL15 15 [150,153,154,155,156,157,158,162,163,164,165,166,171,172,173] = true := by decide +kernel
theorem dQ15_9 : chkL tlE dQ XL15 15 [174,180,181,182,183,184,185,186,189,190,191,192,193,194,198] = true := by decide +kernel
theorem dQ15_10 : chkL tlE dQ XL15 15 [199,200,201,202,207,208,209,210,216,217,218] = true := by decide +kernel
theorem dQ15_11 : chkL tlE dQ XL15 15 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rdQ15 : ∀ v < 225, 15 + sz v + (dQ).μ ≤ 26 → chkR dQ XL15 (sz v) v (15 + sz v + (dQ).μ) (nth tlE [] (15 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [3,4,5,6,7,8,11,12,13,14,15,16,17,19,20] ++ ([21,22,23,24,25,26,27,28,29,30,31,32,33,34,36] ++ ([37,38,39,40,41,42,47,48,49,50,51,52,53,55,56] ++ ([57,58,59,60,61,62,63,64,65,66,67,68,69,70,72] ++ ([73,74,75,76,77,78,81,82,83,84,85,86,91,92,93] ++ ([94,95,96,97,98,99,100,101,102,103,104,105,106,108,109] ++ ([110,111,112,113,114,117,118,119,120,121,122,126,127,128,129] ++ ([130,135,136,137,138,139,140,141,142,144,145,146,147,148,149] ++ ([150,153,154,155,156,157,158,162,163,164,165,166,171,172,173] ++ ([174,180,181,182,183,184,185,186,189,190,191,192,193,194,198] ++ ([199,200,201,202,207,208,209,210,216,217,218] ++ ([0,1,2,9,10,18,45,46,54,90])))))))))))) (chkL_app dQ15_0 (chkL_app dQ15_1 (chkL_app dQ15_2 (chkL_app dQ15_3 (chkL_app dQ15_4 (chkL_app dQ15_5 (chkL_app dQ15_6 (chkL_app dQ15_7 (chkL_app dQ15_8 (chkL_app dQ15_9 (chkL_app dQ15_10 (dQ15_11)))))))))))) (by decide +kernel)

theorem dQ16_0 : chkL tlE dQ XL16 16 [2,3,4,5,6,7,8,10,11,12,13,14,15,16,17] = true := by decide +kernel
theorem dQ16_1 : chkL tlE dQ XL16 16 [18,19,20,21,22,23,24,25,27,28,29,30,31,32,33] = true := by decide +kernel
theorem dQ16_2 : chkL tlE dQ XL16 16 [36,37,38,39,40,41,46,47,48,49,50,51,52,53,54] = true := by decide +kernel
theorem dQ16_3 : chkL tlE dQ XL16 16 [55,56,57,58,59,60,61,63,64,65,66,67,68,69,72] = true := by decide +kernel
theorem dQ16_4 : chkL tlE dQ XL16 16 [73,74,75,76,77,81,82,83,84,85,90,91,92,93,94] = true := by decide +kernel
theorem dQ16_5 : chkL tlE dQ XL16 16 [95,96,97,99,100,101,102,103,104,105,108,109,110,111,112] = true := by decide +kernel
theorem dQ16_6 : chkL tlE dQ XL16 16 [113,117,118,119,120,121,126,127,128,129,135,136,137,138,139] = true := by decide +kernel
theorem dQ16_7 : chkL tlE dQ XL16 16 [140,141,144,145,146,147,148,149,153,154,155,156,157,162,163] = true := by decide +kernel
theorem dQ16_8 : chkL tlE dQ XL16 16 [164,165,171,172,173,180,181,182,183,184,185,189,190,191,192] = true := by decide +kernel
theorem dQ16_9 : chkL tlE dQ XL16 16 [193,198,199,200,201,207,208,209,216,217] = true := by decide +kernel
theorem dQ16_10 : chkL tlE dQ XL16 16 [0,1,9,45] = true := by decide +kernel
theorem rdQ16 : ∀ v < 225, 16 + sz v + (dQ).μ ≤ 26 → chkR dQ XL16 (sz v) v (16 + sz v + (dQ).μ) (nth tlE [] (16 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [2,3,4,5,6,7,8,10,11,12,13,14,15,16,17] ++ ([18,19,20,21,22,23,24,25,27,28,29,30,31,32,33] ++ ([36,37,38,39,40,41,46,47,48,49,50,51,52,53,54] ++ ([55,56,57,58,59,60,61,63,64,65,66,67,68,69,72] ++ ([73,74,75,76,77,81,82,83,84,85,90,91,92,93,94] ++ ([95,96,97,99,100,101,102,103,104,105,108,109,110,111,112] ++ ([113,117,118,119,120,121,126,127,128,129,135,136,137,138,139] ++ ([140,141,144,145,146,147,148,149,153,154,155,156,157,162,163] ++ ([164,165,171,172,173,180,181,182,183,184,185,189,190,191,192] ++ ([193,198,199,200,201,207,208,209,216,217] ++ ([0,1,9,45]))))))))))) (chkL_app dQ16_0 (chkL_app dQ16_1 (chkL_app dQ16_2 (chkL_app dQ16_3 (chkL_app dQ16_4 (chkL_app dQ16_5 (chkL_app dQ16_6 (chkL_app dQ16_7 (chkL_app dQ16_8 (chkL_app dQ16_9 (dQ16_10))))))))))) (by decide +kernel)

theorem dQ17_0 : chkL tlE dQ XL17 17 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] = true := by decide +kernel
theorem dQ17_1 : chkL tlE dQ XL17 17 [16,18,19,20,21,22,23,24,27,28,29,30,31,32,36] = true := by decide +kernel
theorem dQ17_2 : chkL tlE dQ XL17 17 [37,38,39,40,45,46,47,48,49,50,51,52,54,55,56] = true := by decide +kernel
theorem dQ17_3 : chkL tlE dQ XL17 17 [57,58,59,60,63,64,65,66,67,68,72,73,74,75,76] = true := by decide +kernel
theorem dQ17_4 : chkL tlE dQ XL17 17 [81,82,83,84,90,91,92,93,94,95,96,99,100,101,102] = true := by decide +kernel
theorem dQ17_5 : chkL tlE dQ XL17 17 [103,104,108,109,110,111,112,117,118,119,120,126,127,128,135] = true := by decide +kernel
theorem dQ17_6 : chkL tlE dQ XL17 17 [136,137,138,139,140,144,145,146,147,148,153,154,155,156,162] = true := by decide +kernel
theorem dQ17_7 : chkL tlE dQ XL17 17 [163,164,171,172,180,181,182,183,184,189,190,191,192,198,199] = true := by decide +kernel
theorem dQ17_8 : chkL tlE dQ XL17 17 [200,207,208,216] = true := by decide +kernel
theorem dQ17_9 : chkL tlE dQ XL17 17 [0] = true := by decide +kernel
theorem rdQ17 : ∀ v < 225, 17 + sz v + (dQ).μ ≤ 26 → chkR dQ XL17 (sz v) v (17 + sz v + (dQ).μ) (nth tlE [] (17 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] ++ ([16,18,19,20,21,22,23,24,27,28,29,30,31,32,36] ++ ([37,38,39,40,45,46,47,48,49,50,51,52,54,55,56] ++ ([57,58,59,60,63,64,65,66,67,68,72,73,74,75,76] ++ ([81,82,83,84,90,91,92,93,94,95,96,99,100,101,102] ++ ([103,104,108,109,110,111,112,117,118,119,120,126,127,128,135] ++ ([136,137,138,139,140,144,145,146,147,148,153,154,155,156,162] ++ ([163,164,171,172,180,181,182,183,184,189,190,191,192,198,199] ++ ([200,207,208,216] ++ ([0])))))))))) (chkL_app dQ17_0 (chkL_app dQ17_1 (chkL_app dQ17_2 (chkL_app dQ17_3 (chkL_app dQ17_4 (chkL_app dQ17_5 (chkL_app dQ17_6 (chkL_app dQ17_7 (chkL_app dQ17_8 (dQ17_9)))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cg
