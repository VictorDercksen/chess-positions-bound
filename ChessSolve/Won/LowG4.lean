import ChessSolve.Won.LowG3

/-! Levels of the decision graph (generated). The kernel checks the paths and the numbers. -/

set_option Elab.async false

namespace Chess.Low.Won

def g25 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨1, 135169, 0, [61, 51, 36, 26, 20, 3]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 8396864, 0, [35, 28, 10, 3]⟩]),
  (⟨.white, .rook⟩, [⟨12, 4202496, 0, [27, 3]⟩]),
  (⟨.white, .queen⟩, [⟨11, 5242881, 0, [42, 35, 27, 20, 2, 3]⟩]),
  (⟨.black, .knight⟩, [⟨8, 1152, 0, [1, 18, 3]⟩,
    ⟨7, 96, 0, [10, 2, 12, 27, 10, 20, 3]⟩]),
  (⟨.black, .bishop⟩, [⟨23, 8256, 0, [10, 3]⟩,
    ⟨8, 1088, 0, [1, 10, 3]⟩]),
  (⟨.black, .rook⟩, [⟨8, 1024, 0, [1, 3]⟩,
    ⟨7, 64, 0, [10, 2, 3]⟩]),
  (⟨.black, .queen⟩, [⟨8, 1024, 0, [1, 3]⟩,
    ⟨7, 64, 0, [10, 2, 3]⟩])]

def V25 : Nat :=
  b64% "14yeT-l00f0CU000000000003M90sCEW09GiU000000000000GLXnBqG09GeU000000000000Q8JDPQW09GCU000000000000LC+YmbG098iU000000000000RnQ6HiG098CU000000000001vg-M9xG091iU000000000004yNaVbtm090kU000000000002dA3ZXy0090iU0000000000009It1aZ0090eU000000000000WikmwXW090CU"

def E25 : Nat :=
  b64% "A10A10110A10000000000000B08108108208100000004100009000000000000000000021000080000000000000000000110000000000000000007100000000000061061062061000000000000070000000000000000410000000504204200004200000000000000021021022021011000000031040000000000000010000000000200100100200100000000000001"

theorem r25 : Right mask Safe T K4 l25 V25 :=
  level_fast T_ok K4_ok (st := true) (gs := g25) (M := 16777215) (ow := 0) (n := 11) (E := E25) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r26

def g24 : List (Piece × List Hop) := [
  (⟨.white, .bishop⟩, [⟨16, 0, 0, [37]⟩]),
  (⟨.white, .rook⟩, [⟨12, 0, 0, [27, 35, 37]⟩]),
  (⟨.white, .queen⟩, [⟨11, 32768, 0, [52, 43, 35, 37]⟩,
    ⟨11, 65536, 0, [36, 37]⟩]),
  (⟨.black, .knight⟩, [⟨7, 96, 0, [10, 2, 12, 27, 37]⟩,
    ⟨8, 1152, 0, [1, 18, 3, 20, 37]⟩]),
  (⟨.black, .bishop⟩, [⟨23, 0, 0, [37]⟩,
    ⟨8, 8397888, 0, [1, 37]⟩]),
  (⟨.black, .rook⟩, [⟨7, 4202560, 0, [10, 2, 3, 35, 37]⟩,
    ⟨8, 4203520, 0, [1, 3, 35, 37]⟩]),
  (⟨.black, .queen⟩, [⟨7, 4194368, 0, [10, 2, 20, 27, 35, 37]⟩,
    ⟨8, 4195328, 0, [1, 2, 20, 27, 35, 37]⟩])]

def V24 : Nat :=
  b64% "3i6i1Xh00f0iU000000000001bfNEwGW0f0CU00000000000E+od2AZG09GkU000000000007OnUhss009GiU000000000000PeOomNG09GeU000000000000wr1+Jy009GCU000000000000m+Of2HW098iU000000000004Wr2vhtG091iU00000000000CnrlABhm090kU000000000003j2EQkfW090iU000000000000WikmwXW090CU"

def E24 : Nat :=
  b64% "210000A1000000000000000010000000000000A091091000091000000031000820820820820710000210900000000000000000001108000000000000000000001070000000000000520000000600000000000000002100004021021000021000000000030120120120120010000000200000000000000000000000"

theorem r24 : Right mask Safe T K4 l24 V24 :=
  level_fast T_ok K4_ok (st := true) (gs := g24) (M := 16777215) (ow := 0) (n := 11) (E := E24) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r25

def g23 : List (Piece × List Hop) := [
  (⟨.white, .rook⟩, [⟨12, 0, 0, [27, 35, 37, 29]⟩]),
  (⟨.black, .knight⟩, [⟨7, 8256, 0, [10, 2, 19, 29]⟩,
    ⟨8, 1152, 0, [1, 18, 35, 29]⟩]),
  (⟨.black, .bishop⟩, [⟨7, 4194368, 0, [10, 2, 29]⟩]),
  (⟨.black, .rook⟩, [⟨7, 4202560, 0, [10, 2, 3, 35, 37, 29]⟩,
    ⟨8, 4203520, 0, [1, 3, 35, 37, 29]⟩]),
  (⟨.black, .queen⟩, [⟨7, 4194368, 0, [10, 2, 29]⟩,
    ⟨8, 4195328, 0, [1, 2, 29]⟩])]

def V23 : Nat :=
  b64% "EmQm66i00f0kU000000000006MbSxf200f0EU00000000000E+od2AZG09HkU00000000000TZ5wlRO009GkU000000000001CvAOH5m09GiU000000000003hK7vFm009GEU0000000000033vYa960098kU00000000000Ur9wmx8m091kU000000000003j2EQkfW091iU00000000000Eq8vgwc0090kU0000000000022ox3g60090EU"

def E23 : Nat :=
  b64% "A10A10A10A10000009109109109100000000000000000081000710710710710000006206200006200000051051051051000000410410410410000003103103103102100000000000000011000110110110110000000100100100100000"

theorem r23 : Right mask Safe T K4 l23 V23 :=
  level_fast T_ok K4_ok (st := false) (gs := g23) (M := 16777215) (ow := 0) (n := 11) (E := E23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r24

def g22 : List (Piece × List Hop) := [
  (⟨.white, .bishop⟩, [⟨15, 0, 0, [50]⟩,
    ⟨0, 0, 0, [59, 50]⟩]),
  (⟨.white, .rook⟩, [⟨12, 1081344, 0, [27, 43, 42, 50]⟩,
    ⟨0, 524288, 0, [59, 58, 50]⟩,
    ⟨12, 65537, 0, [27, 35, 36, 52, 50]⟩]),
  (⟨.white, .queen⟩, [⟨11, 0, 0, [59, 50]⟩]),
  (⟨.black, .knight⟩, [⟨7, 8256, 0, [10, 2, 19, 29, 35, 50]⟩]),
  (⟨.black, .bishop⟩, [⟨7, 4227136, 0, [10, 2, 29, 50]⟩]),
  (⟨.black, .rook⟩, [⟨7, 5283904, 0, [10, 2, 3, 43, 42, 50]⟩]),
  (⟨.black, .queen⟩, [⟨7, 4227136, 0, [10, 2, 29, 50]⟩])]

def V22 : Nat :=
  b64% "EmQm66i00f1kU00000000000L70D1lk00f0kU00000000000iXuXnbxG09HkU00000000000ar5XnUPG09GkU00000000000Hu2SF3i0098kU00000000000zgJrXsHW091kV00000000000yTRk6mKm091kU000000000003j2EQkfW091iU00000000000Gsxqkai0090kU"

def E22 : Nat :=
  b64% "A1000000000000000000910000000A00000000000000007100008061061061000051000000070000000000000000000110400000000000000003203200021021021021000011000030000000000000000000000200000000000000100000001"

theorem r22 : Right mask Safe T K4 l22 V22 :=
  level_fast T_ok K4_ok (st := true) (gs := g22) (M := 16777215) (ow := 0) (n := 9) (E := E22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r23

def g21 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨0, 1048576, 0, [59, 42, 36, 30]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 0, 0, [30]⟩]),
  (⟨.black, .knight⟩, [⟨6, 8192, 0, [2, 19, 36, 30]⟩]),
  (⟨.black, .bishop⟩, [⟨23, 0, 0, [37, 30]⟩]),
  (⟨.black, .rook⟩, [⟨7, 4202560, 0, [10, 2, 3, 35, 37, 29, 30]⟩,
    ⟨6, 4202496, 0, [2, 3, 35, 37, 29, 30]⟩]),
  (⟨.black, .queen⟩, [⟨7, 4194368, 0, [10, 2, 29, 30]⟩,
    ⟨6, 4194304, 0, [2, 29, 30]⟩])]

def V21 : Nat :=
  b64% "1BDsUCt0m0f1kU00000000000bzy1mKQ00f0kU00000000001e-KFuMG009HkU00000000000ri1MW35G09GkU00000000000Hu2SF3i0098kU00000000001w7lZeccG091kV000000000013tWAyDdm091kU00000000000Gsxqkai0090kU"

def E21 : Nat :=
  b64% "210000000000800000000100000000007000000000000021000060000000000000010000500000000000000000004000000000000000021030110110000000000000200000000000000000000"

theorem r21 : Right mask Safe T K4 l21 V21 :=
  level_fast T_ok K4_ok (st := true) (gs := g21) (M := 16777215) (ow := 0) (n := 8) (E := E21) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r22

def g20 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨0, 1056768, 0, [59, 42, 36, 19, 4]⟩]),
  (⟨.white, .rook⟩, [⟨12, 8388640, 0, [28, 4]⟩,
    ⟨12, 8224, 0, [27, 19, 20, 4]⟩,
    ⟨0, 9994272, 0, [59, 58, 42, 43, 35, 36, 4]⟩]),
  (⟨.black, .knight⟩, [⟨6, 8192, 0, [2, 19, 4]⟩]),
  (⟨.black, .bishop⟩, [⟨6, 4194304, 0, [2, 11, 4]⟩]),
  (⟨.black, .rook⟩, [⟨6, 0, 0, [2, 4]⟩]),
  (⟨.black, .queen⟩, [⟨6, 0, 0, [2, 4]⟩])]

def V20 : Nat :=
  b64% "1nBoVzBQm0f1kU00000000000bzy1mKQ00f0kU00000000002UhLcOPLG09HkU00000000000ri1MW35G09GkU00000000000Hu2SF3i0099kU000000000041slvX1rm091kV00000000001KkR-goJm091kU00000000000Gsxqkai0090kU"

def E20 : Nat :=
  b64% "620000700000000000000000006000000000000041000050000000000000000000400000000000003100000000000000000013011020000000000000010000100000000000000000000"

theorem r20 : Right mask Safe T K4 l20 V20 :=
  level_fast T_ok K4_ok (st := true) (gs := g20) (M := 16777215) (ow := 0) (n := 8) (E := E20) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r21

def g19 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨0, 65536, 0, [59, 44, 34]⟩]),
  (⟨.white, .bishop⟩, [⟨15, 0, 0, [34]⟩,
    ⟨0, 32768, 0, [59, 52, 34]⟩]),
  (⟨.white, .rook⟩, [⟨12, 0, 0, [34]⟩,
    ⟨0, 1572864, 0, [59, 58, 34]⟩]),
  (⟨.black, .knight⟩, [⟨6, 8192, 0, [2, 19, 34]⟩]),
  (⟨.black, .bishop⟩, [⟨6, 4194304, 0, [2, 20, 34]⟩]),
  (⟨.black, .rook⟩, [⟨6, 4202496, 0, [2, 3, 35, 34]⟩]),
  (⟨.black, .queen⟩, [⟨6, 4194304, 0, [2, 20, 34]⟩])]

def V19 : Nat :=
  b64% "2N9kXjVqm0f1kU00000000000ri1MW35G09OkU00000000003KNMyuSQW09HkU00000000000ri1MW35G09GkU00000000001ccURvr-m099kU00000000008023uXOn0091kV00000000001bbNqPM-m091kU"

def E19 : Nat :=
  b64% "6100000007000000000000000041000000000000000000410000000500000000000000000000004000000000000000011000030000000000000120120110200000000000000100000001"

theorem r19 : Right mask Safe T K4 l19 V19 :=
  level_fast T_ok K4_ok (st := true) (gs := g19) (M := 16777215) (ow := 0) (n := 7) (E := E19) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r20

def g18 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨0, 1048576, 0, [59, 42, 27, 37, 22]⟩]),
  (⟨.white, .bishop⟩, [⟨15, 0, 0, [22]⟩,
    ⟨0, 32768, 0, [59, 50, 22]⟩]),
  (⟨.white, .rook⟩, [⟨0, 1572864, 0, [59, 58, 34, 37, 29, 30, 22]⟩,
    ⟨12, 0, 0, [34, 37, 29, 30, 22]⟩])]

def V18 : Nat :=
  b64% "2N9kXjVqm0f9kU000000000075TBb8VUG0f1kV00000000002N9kXjVqm0f1kU00000000004A3OJOVVm09PkU00000000001hO2j06AW09OkU00000000004A3OJOVVm09HkU0000000000BDF0mL4mW099kV00000000003CBsGJC-W099kU0000000000CmoBLjTmG091kV00000000001bbNqPM-m091kU"

def E18 : Nat :=
  b64% "6100000061062061000000000000605204100000000031000050320000000402101102100000001000020010020010100000000000"

theorem r18 : Right mask Safe T K4 l18 V18 :=
  level_fast T_ok K4_ok (st := true) (gs := g18) (M := 16777215) (ow := 0) (n := 10) (E := E18) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r19

def g17 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨0, 65536, 0, [59, 44, 27, 33]⟩,
    ⟨0, 1048576, 0, [59, 42, 27, 33]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 1048576, 0, [35, 42, 33]⟩]),
  (⟨.white, .rook⟩, [⟨0, 1572864, 0, [59, 58, 34, 33]⟩,
    ⟨12, 0, 0, [34, 33]⟩]),
  (⟨.black, .bishop⟩, [⟨23, 1048576, 0, [42, 33]⟩])]

def V17 : Nat :=
  b64% "6XD6r5-KW0fHkU0000000000FxYTpm4Q00f9kV00000000005ZLao0iqG0f9kU0000000000OaYp+Gyu00f1kV000000000091dHGhofm09PkU00000000005lem7nsVW09HkU0000000000HbcjGxUlW099kV0000000000Fxyw+WBlm091kV"

def E17 : Nat :=
  b64% "410000710000003109100009100021000000000090110710000710800005202100006000000001000040000210000210300000100000101"

def m17 : List Hop := []

theorem r17 : Right mask Safe T K3 l17 V17 :=
  level_move T_ok (K := K3) (K' := K4) (r := 13) (y := 19) (by decide +kernel) K3_ok K4_ok (st := true) (gs := g17)
    (mv := m17) (rl := []) (M := 16777215) (ow := 8192) (n := 8) (E := E17) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r18

def g16 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨0, 1048576, 0, [59, 42, 25]⟩]),
  (⟨.white, .bishop⟩, [⟨15, 0, 0, [25]⟩]),
  (⟨.white, .rook⟩, [⟨0, 1581056, 0, [59, 58, 34, 33, 25]⟩]),
  (⟨.black, .knight⟩, [⟨6, 0, 0, [2, 19, 25]⟩]),
  (⟨.black, .bishop⟩, [⟨6, 4194304, 0, [2, 20, 34, 25]⟩]),
  (⟨.black, .rook⟩, [⟨6, 4202496, 0, [2, 3, 35, 33, 25]⟩]),
  (⟨.black, .queen⟩, [⟨6, 4194304, 0, [2, 20, 34, 25]⟩])]

def V16 : Nat :=
  b64% "6XD6r5-KW0fPkU0000000000pcmRM2QwW0f9kV00000000005ZLao0iqG0f9kU0000000000OaYp+Gyu00f1kV0000000000EnG1OTf9G09PkU00000000016MQr3jw+0099lV0000000000XXZeFRgVG099kV"

def E16 : Nat :=
  b64% "7100000000000000000051041051060000000000000000000000500000000000000000000004000000000000000021000030110110110110000000000000000000000000000100001"

def m16 : List Hop := []

theorem r16 : Right mask Safe T K2 l16 V16 :=
  level_move T_ok (K := K2) (K' := K3) (r := 20) (y := 42) (by decide +kernel) K2_ok K3_ok (st := true) (gs := g16)
    (mv := m16) (rl := []) (M := 16777215) (ow := 1048576) (n := 7) (E := E16) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r17

def g15 : List (Piece × List Hop) := [
  (⟨.white, .bishop⟩, [⟨15, 0, 0, [34, 41]⟩]),
  (⟨.white, .rook⟩, [⟨0, 524288, 0, [59, 58, 42, 41]⟩]),
  (⟨.black, .knight⟩, [⟨6, 0, 0, [2, 19, 29, 35, 41]⟩]),
  (⟨.black, .bishop⟩, [⟨6, 4194304, 0, [2, 20, 41]⟩]),
  (⟨.black, .rook⟩, [⟨6, 32, 0, [2, 4, 20, 19, 35, 34, 42, 41]⟩]),
  (⟨.black, .queen⟩, [⟨6, 32, 0, [2, 4, 20, 41]⟩])]

def V15 : Nat :=
  b64% "6XD6r5-KW0fPkU0000000003ER1jO9hg00f9lV0000000001Hkeq6K4cm0f9kV0000000000EnG1OTf9G09PkV0000000003CSfM1Sax0099lV0000000000XXZeFRgVG099kV"

def E15 : Nat :=
  b64% "60510510510510000000000000000000004103105000000000000021000000010010010010000000100000000000000000000"

theorem r15 : Right mask Safe T K2 l15 V15 :=
  level_fast T_ok K2_ok (st := true) (gs := g15) (M := 16777215) (ow := 0) (n := 6) (E := E15) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r16

def g14 : List (Piece × List Hop) := [
  (⟨.white, .knight⟩, [⟨14, 0, 0, [52, 35, 29, 19, 34, 40]⟩,
    ⟨0, 0, 0, [59, 42, 36, 19, 34, 40]⟩]),
  (⟨.white, .bishop⟩, [⟨16, 8192, 0, [35, 42, 33, 40]⟩]),
  (⟨.white, .rook⟩, [⟨0, 524288, 0, [59, 58, 42, 40]⟩]),
  (⟨.black, .knight⟩, [⟨6, 0, 0, [2, 19, 34, 40]⟩]),
  (⟨.black, .bishop⟩, [⟨23, 8192, 0, [42, 33, 40]⟩]),
  (⟨.black, .rook⟩, [⟨6, 32, 0, [2, 4, 20, 19, 35, 34, 42, 40]⟩]),
  (⟨.black, .queen⟩, [⟨6, 32, 0, [2, 4, 20, 41, 40]⟩])]

def V14 : Nat :=
  b64% "JZdKVHzzW0fPlU0000000001jYJ38ziP00fPkV00000000006XD6r5-KW0fPkU0000000001Hkeq6K4cm0fDkV000000000AG3bViYUPG0f9lV0000000001pGCSLll600f9kV0000000003umPQArWMm09PlV0000000004n1KEllaOm099lV"

def E14 : Nat :=
  b64% "510510000510000000000000000002100005103105200000000000000000000000050000000000000000000310003103101103100000000004000000001000000000000030210210000210000110000000100100000100000000001"

theorem r14 : Right mask Safe T K2 l14 V14 :=
  level_fast T_ok K2_ok (st := true) (gs := g14) (M := 16777215) (ow := 0) (n := 8) (E := E14) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) r15

end Chess.Low.Won
