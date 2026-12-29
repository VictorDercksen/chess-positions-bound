import ChessBound.R8ZEnd
/-! # Colour-free rows, `dZ`: no attacker, 16 to 18 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem dZ16_0 : chkL tlE dZ XL16 16 [3,4,5,6,7,8,11,12,13,14,15,16,17,19,20] = true := by decide +kernel
theorem dZ16_1 : chkL tlE dZ XL16 16 [21,22,23,24,25,26,27,28,29,30,31,32,33,34,36] = true := by decide +kernel
theorem dZ16_2 : chkL tlE dZ XL16 16 [37,38,39,40,41,42,47,48,49,50,51,52,53,55,56] = true := by decide +kernel
theorem dZ16_3 : chkL tlE dZ XL16 16 [57,58,59,60,61,62,63,64,65,66,67,68,69,70,72] = true := by decide +kernel
theorem dZ16_4 : chkL tlE dZ XL16 16 [73,74,75,76,77,78,81,82,83,84,85,86,91,92,93] = true := by decide +kernel
theorem dZ16_5 : chkL tlE dZ XL16 16 [94,95,96,97,98,99,100,101,102,103,104,105,106,108,109] = true := by decide +kernel
theorem dZ16_6 : chkL tlE dZ XL16 16 [110,111,112,113,114,117,118,119,120,121,122,126,127,128,129] = true := by decide +kernel
theorem dZ16_7 : chkL tlE dZ XL16 16 [130,135,136,137,138,139,140,141,142,144,145,146,147,148,149] = true := by decide +kernel
theorem dZ16_8 : chkL tlE dZ XL16 16 [150,153,154,155,156,157,158,162,163,164,165,166,171,172,173] = true := by decide +kernel
theorem dZ16_9 : chkL tlE dZ XL16 16 [174,180,181,182,183,184,185,186,189,190,191,192,193,194,198] = true := by decide +kernel
theorem dZ16_10 : chkL tlE dZ XL16 16 [199,200,201,202,207,208,209,210,216,217,218] = true := by decide +kernel
theorem dZ16_11 : chkL tlE dZ XL16 16 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rdZ16 : ∀ v < 225, 16 + sz v + (dZ).μ ≤ 26 → chkR dZ XL16 (sz v) v (16 + sz v + (dZ).μ) (nth tlE [] (16 + sz v + (dZ).μ)) = true :=
  chkL_ok (vs := [3,4,5,6,7,8,11,12,13,14,15,16,17,19,20] ++ ([21,22,23,24,25,26,27,28,29,30,31,32,33,34,36] ++ ([37,38,39,40,41,42,47,48,49,50,51,52,53,55,56] ++ ([57,58,59,60,61,62,63,64,65,66,67,68,69,70,72] ++ ([73,74,75,76,77,78,81,82,83,84,85,86,91,92,93] ++ ([94,95,96,97,98,99,100,101,102,103,104,105,106,108,109] ++ ([110,111,112,113,114,117,118,119,120,121,122,126,127,128,129] ++ ([130,135,136,137,138,139,140,141,142,144,145,146,147,148,149] ++ ([150,153,154,155,156,157,158,162,163,164,165,166,171,172,173] ++ ([174,180,181,182,183,184,185,186,189,190,191,192,193,194,198] ++ ([199,200,201,202,207,208,209,210,216,217,218] ++ ([0,1,2,9,10,18,45,46,54,90])))))))))))) (chkL_app dZ16_0 (chkL_app dZ16_1 (chkL_app dZ16_2 (chkL_app dZ16_3 (chkL_app dZ16_4 (chkL_app dZ16_5 (chkL_app dZ16_6 (chkL_app dZ16_7 (chkL_app dZ16_8 (chkL_app dZ16_9 (chkL_app dZ16_10 (dZ16_11)))))))))))) (by decide +kernel)

theorem dZ17_0 : chkL tlE dZ XL17 17 [2,3,4,5,6,7,8,10,11,12,13,14,15,16,17] = true := by decide +kernel
theorem dZ17_1 : chkL tlE dZ XL17 17 [18,19,20,21,22,23,24,25,27,28,29,30,31,32,33] = true := by decide +kernel
theorem dZ17_2 : chkL tlE dZ XL17 17 [36,37,38,39,40,41,46,47,48,49,50,51,52,53,54] = true := by decide +kernel
theorem dZ17_3 : chkL tlE dZ XL17 17 [55,56,57,58,59,60,61,63,64,65,66,67,68,69,72] = true := by decide +kernel
theorem dZ17_4 : chkL tlE dZ XL17 17 [73,74,75,76,77,81,82,83,84,85,90,91,92,93,94] = true := by decide +kernel
theorem dZ17_5 : chkL tlE dZ XL17 17 [95,96,97,99,100,101,102,103,104,105,108,109,110,111,112] = true := by decide +kernel
theorem dZ17_6 : chkL tlE dZ XL17 17 [113,117,118,119,120,121,126,127,128,129,135,136,137,138,139] = true := by decide +kernel
theorem dZ17_7 : chkL tlE dZ XL17 17 [140,141,144,145,146,147,148,149,153,154,155,156,157,162,163] = true := by decide +kernel
theorem dZ17_8 : chkL tlE dZ XL17 17 [164,165,171,172,173,180,181,182,183,184,185,189,190,191,192] = true := by decide +kernel
theorem dZ17_9 : chkL tlE dZ XL17 17 [193,198,199,200,201,207,208,209,216,217] = true := by decide +kernel
theorem dZ17_10 : chkL tlE dZ XL17 17 [0,1,9,45] = true := by decide +kernel
theorem rdZ17 : ∀ v < 225, 17 + sz v + (dZ).μ ≤ 26 → chkR dZ XL17 (sz v) v (17 + sz v + (dZ).μ) (nth tlE [] (17 + sz v + (dZ).μ)) = true :=
  chkL_ok (vs := [2,3,4,5,6,7,8,10,11,12,13,14,15,16,17] ++ ([18,19,20,21,22,23,24,25,27,28,29,30,31,32,33] ++ ([36,37,38,39,40,41,46,47,48,49,50,51,52,53,54] ++ ([55,56,57,58,59,60,61,63,64,65,66,67,68,69,72] ++ ([73,74,75,76,77,81,82,83,84,85,90,91,92,93,94] ++ ([95,96,97,99,100,101,102,103,104,105,108,109,110,111,112] ++ ([113,117,118,119,120,121,126,127,128,129,135,136,137,138,139] ++ ([140,141,144,145,146,147,148,149,153,154,155,156,157,162,163] ++ ([164,165,171,172,173,180,181,182,183,184,185,189,190,191,192] ++ ([193,198,199,200,201,207,208,209,216,217] ++ ([0,1,9,45]))))))))))) (chkL_app dZ17_0 (chkL_app dZ17_1 (chkL_app dZ17_2 (chkL_app dZ17_3 (chkL_app dZ17_4 (chkL_app dZ17_5 (chkL_app dZ17_6 (chkL_app dZ17_7 (chkL_app dZ17_8 (chkL_app dZ17_9 (dZ17_10))))))))))) (by decide +kernel)

theorem dZ18_0 : chkL tlE dZ XL18 18 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] = true := by decide +kernel
theorem dZ18_1 : chkL tlE dZ XL18 18 [16,18,19,20,21,22,23,24,27,28,29,30,31,32,36] = true := by decide +kernel
theorem dZ18_2 : chkL tlE dZ XL18 18 [37,38,39,40,45,46,47,48,49,50,51,52,54,55,56] = true := by decide +kernel
theorem dZ18_3 : chkL tlE dZ XL18 18 [57,58,59,60,63,64,65,66,67,68,72,73,74,75,76] = true := by decide +kernel
theorem dZ18_4 : chkL tlE dZ XL18 18 [81,82,83,84,90,91,92,93,94,95,96,99,100,101,102] = true := by decide +kernel
theorem dZ18_5 : chkL tlE dZ XL18 18 [103,104,108,109,110,111,112,117,118,119,120,126,127,128,135] = true := by decide +kernel
theorem dZ18_6 : chkL tlE dZ XL18 18 [136,137,138,139,140,144,145,146,147,148,153,154,155,156,162] = true := by decide +kernel
theorem dZ18_7 : chkL tlE dZ XL18 18 [163,164,171,172,180,181,182,183,184,189,190,191,192,198,199] = true := by decide +kernel
theorem dZ18_8 : chkL tlE dZ XL18 18 [200,207,208,216] = true := by decide +kernel
theorem dZ18_9 : chkL tlE dZ XL18 18 [0] = true := by decide +kernel
theorem rdZ18 : ∀ v < 225, 18 + sz v + (dZ).μ ≤ 26 → chkR dZ XL18 (sz v) v (18 + sz v + (dZ).μ) (nth tlE [] (18 + sz v + (dZ).μ)) = true :=
  chkL_ok (vs := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] ++ ([16,18,19,20,21,22,23,24,27,28,29,30,31,32,36] ++ ([37,38,39,40,45,46,47,48,49,50,51,52,54,55,56] ++ ([57,58,59,60,63,64,65,66,67,68,72,73,74,75,76] ++ ([81,82,83,84,90,91,92,93,94,95,96,99,100,101,102] ++ ([103,104,108,109,110,111,112,117,118,119,120,126,127,128,135] ++ ([136,137,138,139,140,144,145,146,147,148,153,154,155,156,162] ++ ([163,164,171,172,180,181,182,183,184,189,190,191,192,198,199] ++ ([200,207,208,216] ++ ([0])))))))))) (chkL_app dZ18_0 (chkL_app dZ18_1 (chkL_app dZ18_2 (chkL_app dZ18_3 (chkL_app dZ18_4 (chkL_app dZ18_5 (chkL_app dZ18_6 (chkL_app dZ18_7 (chkL_app dZ18_8 (dZ18_9)))))))))) (by decide +kernel)

end Chess.R5.T.Typ.Cg
