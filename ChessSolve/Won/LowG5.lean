import ChessSolve.Won.LowG4

/-! Levels of the decision graph (generated). The kernel checks the paths and the numbers. -/

set_option Elab.async false

namespace Chess.Low.Won

def g13 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨14, 0, 0, [52, 35, 29, 23]⟩,
    ⟨0, 0, 0, [59, 42, 36, 19, 29, 23]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 0, 0, [23]⟩]),
  (⟨.black, .knight⟩, [⟨6, 0, 0, [2, 19, 29, 23]⟩]),
  (⟨.black, .bishop⟩, [⟨23, 0, 0, [37, 23]⟩]),
  (⟨.black, .rook⟩, [⟨6, 4194304, 0, [2, 3, 35, 37, 29, 30, 22, 23]⟩]),
  (⟨.black, .queen⟩, [⟨6, 4194304, 0, [2, 29, 22, 23]⟩])]

def V13 : Nat :=
  b64% "Ja+VNnZ1uW0fPlV0000000000d7Ee+Zxx00fPlU0000000003dJicJpQpW0fPkV000000000E5FVx-UiDW0fDlV00000000034+rGS3pim0fDkV000000000KQrV3TXG400f9lV0000000001pGCSLll600f9kV"

def E13 : Nat :=
  b64% "6106101106103107200051051000051000000070000000000000210520604104100004100003100000000000000000021040210210010210000000300000000000000000002"

theorem r13 : Right mask Safe T K2 l13 V13 :=
  level_fast T_ok K2_ok (st := true) (gs := g13) (M := 16777215) (ow := 0) (n := 7) (E := E13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r14

def g12 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨14, 0, 0, [52, 35, 29, 19, 34, 24]⟩,
    ⟨0, 0, 0, [59, 42, 36, 19, 34, 24]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 8192, 0, [35, 42, 24]⟩]),
  (⟨.white, .rook⟩, [⟨0, 1581056, 0, [59, 58, 42, 41, 25, 24]⟩]),
  (⟨.black, .knight⟩, [⟨6, 0, 0, [2, 19, 34, 24]⟩]),
  (⟨.black, .rook⟩, [⟨6, 5251072, 0, [2, 3, 35, 33, 25, 24]⟩]),
  (⟨.black, .queen⟩, [⟨6, 8224, 0, [2, 4, 20, 34, 42, 24]⟩])]

def V12 : Nat :=
  b64% "q3zXW7cQD00fPlV0000000005QZv2fZ9vW0fPkV000000000hl1UmnBNNm0fDlV0000000004uF1inpYom0fDkV000000000Pqc4OUmTM00f9lV"

def E12 : Nat :=
  b64% "410410410510110520600000000000000100004021021021000000011030000000000000000010200100100100000000001"

theorem r12 : Right mask Safe T K2 l12 V12 :=
  level_fast T_ok K2_ok (st := true) (gs := g12) (M := 16777215) (ow := 0) (n := 5) (E := E12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r13

def g11 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨14, 0, 0, [52, 35, 29, 23, 38]⟩]),
  (⟨.black, .knight⟩, [⟨6, 0, 0, [2, 19, 29, 23, 38]⟩]),
  (⟨.black, .bishop⟩, [⟨6, 4194304, 0, [2, 38]⟩,
    ⟨22, 0, 0, [38]⟩]),
  (⟨.black, .rook⟩, [⟨6, 4194304, 0, [2, 3, 35, 38]⟩]),
  (⟨.black, .queen⟩, [⟨6, 4194304, 0, [2, 38]⟩])]

def V11 : Nat :=
  b64% "5QZv2fZ9vW0vPkV0000000019kD5gjp1p00fPlV000000001P4ZfyN9-um0fDlV000000000Pqc4OUmTM00f9lV"

def E11 : Nat :=
  b64% "3200000000031031031031000040110110110110010200000000000000000"

theorem r11 : Right mask Safe T K2 l11 V11 :=
  level_fast T_ok K2_ok (st := true) (gs := g11) (M := 16777215) (ow := 0) (n := 4) (E := E11) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r12

def g10 : List (Piece × List Hop) := [
  (⟨.black, .knight⟩, [⟨20, 0, 0, [19, 29, 39]⟩])]

def V10 : Nat :=
  b64% "5QZv2fZ9vW0zPkV0000000019kD5gjp1p00jPlV000000001P4ZfyN9-um0jDlV000000000Pqc4OUmTM00j9lV"

def E10 : Nat :=
  b64% "3100021000110000100"

theorem r10 : Right mask Safe T K2 l10 V10 :=
  level_fast T_ok K2_ok (st := false) (gs := g10) (M := 16777215) (ow := 0) (n := 4) (E := E10) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r11

def g9 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨14, 0, 0, [52, 37, 27, 21]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 0, 0, [30, 21]⟩]),
  (⟨.black, .knight⟩, [⟨6, 0, 0, [2, 19, 4, 21]⟩]),
  (⟨.black, .rook⟩, [⟨6, 32, 0, [2, 4, 20, 21]⟩]),
  (⟨.black, .queen⟩, [⟨6, 32, 0, [2, 3, 21]⟩])]

def V9 : Nat :=
  b64% "GFhh7yfTiW0zPlV000000001ZYpA3CZV900jPlV000000001ov9kKrwTEm0jDlV"

def E9 : Nat :=
  b64% "31031031000000000000000000010000200000000000000101"

def m9 : List Hop := [⟨21, 0, 0, [38, 55]⟩]

theorem r9 : Right mask Safe T K1 l9 V9 :=
  level_move T_ok (K := K1) (K' := K2) (r := 21) (y := 55) (by decide +kernel) K1_ok K2_ok (st := true) (gs := g9)
    (mv := m9) (rl := [2097152]) (M := 16777215) (ow := 2097152) (n := 3) (E := E9) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r10

def g8 : List (Piece × List Hop) := [
  (⟨.black, .knight⟩, [⟨5, 0, 0, [4, 19, 36, 30, 47]⟩]),
  (⟨.black, .bishop⟩, [⟨22, 0, 0, [47]⟩,
    ⟨5, 4194304, 0, [4, 11, 47]⟩]),
  (⟨.black, .rook⟩, [⟨5, 4194304, 0, [4, 3, 35, 39, 47]⟩]),
  (⟨.black, .queen⟩, [⟨5, 4194304, 0, [4, 2, 47]⟩])]

def V8 : Nat :=
  b64% "1poUrB9CyrW0zPlV000000001ov9kKrwTEm0zDlV000000006EBCeCoDya00jPl-000000001ZYpA3CZV900jPlV000000001ov9kKrwTEm0jDlV"

def E8 : Nat :=
  b64% "110000200000000100000011011012011000000000000000100000000000000"

def m8 : List Hop := [⟨22, 0, 0, [11]⟩]

theorem r8 : Right mask Safe T K0 l8 V8 :=
  level_move T_ok (K := K0) (K' := K1) (r := 22) (y := 11) (by decide +kernel) K0_ok K1_ok (st := true) (gs := g8)
    (mv := m8) (rl := [4194304]) (M := 16777215) (ow := 4194304) (n := 5) (E := E8) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r9

def g7 : List (Piece × List Hop) := [
  (⟨.black, .bishop⟩, [⟨22, 0, 0, [20, 41, 32]⟩,
    ⟨5, 0, 0, [4, 11, 20, 41, 32]⟩]),
  (⟨.black, .rook⟩, [⟨5, 0, 0, [4, 3, 35, 34, 42, 40, 32]⟩,
    ⟨19, 0, 0, [42, 40, 32]⟩]),
  (⟨.black, .queen⟩, [⟨5, 0, 0, [4, 2, 20, 41, 32]⟩,
    ⟨17, 0, 0, [52, 59, 32]⟩])]

def V7 : Nat :=
  b64% "3NLH-ELmR+W0zPlV000000003boJSfhqwTW0zDlV000000001ZYpA3CZV900lPlV000000001ZYpA3CZV900jvlV00000000Aupc6MNuP-00jPl-000000005OhTA+XlNiG0jDl-"

def E7 : Nat :=
  b64% "11040000000010300001200000012000000000110110120200100100200"

theorem r7 : Right mask Safe T K0 l7 V7 :=
  level_fast T_ok K0_ok (st := true) (gs := g7) (M := 16777215) (ow := 0) (n := 6) (E := E7) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r8

def g6 : List (Piece × List Hop) := []

def V6 : Nat :=
  b64% "3NLH-ELmR+W0zPlV000000003boJSfhqwTW0zDlV000000001ZYpA3CZV900lPlV000000001ZYpA3CZV900jvlV00000000Aupc6MNuP-00jPl-000000005OhTA+XlNiG0jDl-"

def E6 : Nat :=
  b64% "50403020100"

theorem r6 : Right mask Safe T K0 l6 V6 :=
  level_fast T_ok K0_ok (st := true) (gs := g6) (M := 16777215) (ow := 0) (n := 6) (E := E6) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r7

def g5 : List (Piece × List Hop) := [
  (⟨.black, .knight⟩, [⟨5, 0, 0, [4, 19, 36, 42, 48]⟩]),
  (⟨.black, .bishop⟩, [⟨22, 0, 0, [20, 48]⟩]),
  (⟨.black, .rook⟩, [⟨19, 0, 0, [42, 40, 48]⟩,
    ⟨5, 0, 0, [4, 3, 35, 34, 42, 40, 48]⟩]),
  (⟨.black, .queen⟩, [⟨17, 0, 0, [52, 59, 32, 48]⟩,
    ⟨5, 0, 0, [4, 2, 20, 48]⟩])]

def V5 : Nat :=
  b64% "4wu59HYJx7W0-PlV000000003boJSfhqwTW0-DlV000000004wu59HYJx7W0zvlV000000003boJSfhqwTW0zjlV00000000K+pS41P9jwW0zPl-00000000GA2NWxbE74m0zDl-"

def E5 : Nat :=
  b64% "51031000000000410000000005100002100000041000000000000520520110510004204200104100"

theorem r6' : Right mask (Box [48, 49, 57, 14, 15, 6]) T K0 l6 V6 :=
  fun p b h => r6 p b (box_safe K0_ok (by decide +kernel) h)

theorem r5 : Right mask (Box [49, 57, 14, 15, 6]) T K0 l5 V5 :=
  level_box T_ok K0_ok (gs := g5) (M := 16777215) (ow := 0) (n := 6) (E := E5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r6'

def g4 : List (Piece × List Hop) := [
  (⟨.black, .knight⟩, [⟨5, 0, 8388608, [4, 19, 34, 49]⟩]),
  (⟨.black, .rook⟩, [⟨19, 0, 8388608, [50, 49]⟩,
    ⟨5, 0, 8388608, [4, 3, 35, 34, 50, 49]⟩]),
  (⟨.black, .queen⟩, [⟨17, 0, 8388608, [52, 59, 41, 49]⟩,
    ⟨5, 0, 8388608, [4, 3, 35, 49]⟩])]

def V4 : Nat :=
  b64% "9rmAIZ4dsF00-vlV00000000UqZcMaTna9W0-Pl-00000000NLc+QEytx-m0-Dl-00000000UqZcMaTna9W0zvl-00000000NLc+QEytx-m0zjl-"

def E4 : Nat :=
  b64% "510310000005201105100042001041000110320310000102202100"

theorem r4 : Right mask (Box [57, 14, 15, 6]) T K0 l4 V4 :=
  level_box T_ok K0_ok (gs := g4) (M := 16777215) (ow := 0) (n := 5) (E := E4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r5

def g3 : List (Piece × List Hop) := [
  (⟨.black, .knight⟩, [⟨5, 0, 8912896, [4, 19, 34, 40, 57]⟩]),
  (⟨.black, .rook⟩, [⟨19, 0, 8388608, [57]⟩]),
  (⟨.black, .queen⟩, [⟨17, 0, 8912896, [52, 59, 41, 57]⟩])]

def V3 : Nat :=
  b64% "17UtM-i0A+Y00-vl-00000000khDyqTvlt-W0-jl-"

def E3 : Nat :=
  b64% "310110410002100100000"

theorem r3 : Right mask (Box [14, 15, 6]) T K0 l3 V3 :=
  level_box T_ok K0_ok (gs := g3) (M := 16777215) (ow := 0) (n := 2) (E := E3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r4

def g2 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨14, 0, 2621440, [52, 35, 20, 14]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 0, 2621440, [23, 14]⟩])]

def V2 : Nat :=
  b64% "1sA5Jq9vwsXW0-zl-"

def E2 : Nat :=
  b64% "101100"

theorem r2 : Right mask (Box [15, 6]) T K0 l2 V2 :=
  level_box T_ok K0_ok (gs := g2) (M := 16777215) (ow := 0) (n := 1) (E := E2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r3

def g1 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨13, 0, 6815744, [27, 37, 20, 30, 15]⟩])]

def V1 : Nat :=
  b64% "1sA5Jq9vwsXW0--l-"

def E1 : Nat :=
  b64% "100"

theorem r1 : Right mask (Box [6]) T K0 l1 V1 :=
  level_box T_ok K0_ok (gs := g1) (M := 16777215) (ow := 0) (n := 1) (E := E1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r2

def g0 : List (Piece × List Hop) := [
  (⟨.white, .queen⟩, [⟨10, 0, 6815744, [2, 38, 6]⟩])]

def V0 : Nat := 16777215 + 34056594012629555736 <<< 32

def E0 : Nat :=
  b64% "100"

theorem r0 : Right mask (Box []) T K0 l0 V0 :=
  level_box T_ok K0_ok (gs := g0) (M := 16777215) (ow := 0) (n := 1) (E := E0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r1

end Chess.Low.Won
