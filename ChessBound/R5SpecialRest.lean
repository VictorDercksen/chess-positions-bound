import ChessBound.R5SpecialNum3
/-!
# Castling, and en passant with castling rights: kernel evaluation

This module imports `R5SpecialNum3` only so that the large evaluations are built one after the other.
-/

namespace Chess.Count

set_option maxRecDepth 100000
set_option Elab.async false

theorem rest0 : S (classesOf (2, none)) (fun x => x.1 * valS x.2) =
    17747833994330093266352241980838747282373662 := by decide +kernel

theorem rest1a : S (rowOf (14, some .white) (1, 0)) (fun x => x.1 * valS x.2) =
    111858067214034048723579760226685769330002 := by decide +kernel
theorem rest1b : S (rowOf (14, some .white) (2, 2)) (fun x => x.1 * valS x.2) =
    104334115695844018782422663468355172851884 := by decide +kernel
theorem rest1c : S (rowOf (14, some .white) (1, 3)) (fun x => x.1 * valS x.2) =
    8232598337923433224162952373414537262348 := by decide +kernel

theorem rest1 : S (classesOf (14, some .white)) (fun x => x.1 * valS x.2) =
    224424781247801500730165376068455479444234 := by
  unfold classesOf
  rw [S_append, S_append, rest1a, rest1b, rest1c]

theorem rest2a : S (rowOf (14, some .black) (1, 0)) (fun x => x.1 * valS x.2) =
    111856659661061406950500596544156259845138 := by decide +kernel
theorem rest2b : S (rowOf (14, some .black) (2, 2)) (fun x => x.1 * valS x.2) =
    104332779278014430092872989425452789694460 := by decide +kernel
theorem rest2c : S (rowOf (14, some .black) (1, 3)) (fun x => x.1 * valS x.2) =
    8232520570051404001017628758657914477798 := by decide +kernel

theorem rest2 : S (classesOf (14, some .black)) (fun x => x.1 * valS x.2) =
    224421959509127241044391214728266964017396 := by
  unfold classesOf
  rw [S_append, S_append, rest2a, rest2b, rest2c]

end Chess.Count
