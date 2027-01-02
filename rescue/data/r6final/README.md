# Frozen data of the target "A2": two machines, one table each, typed weights, exact double check patterns
D = side to move (king kd), M = side that just moved (king km). Rank 0 is M's first rank. n officers, a / b pawns of M / D, cap = min(38+f-2a-2b-n, 16-a-b).
Types of a king's square: 0 corner, 1 beside a corner on the edge, 2 other edge, 3 b2, 4 other second-ring squares, 5 the 16 inner squares. Machine E serves kd types 0, 1, 2, machine I serves 3, 4, 5.
The distance of the lines (DK) is a parameter: nothing here depends on it except `patterns_DK.txt`. Target DK = 4, fallback 3.

| File | Content | Used in Lean step |
|---|---|---|
| table_I.txt, table_E.txt | n a b cap c : integer constants | 2 (table), 3 (certificate, through g8_*) |
| factors_I.txt, factors_E.txt | (km group 0, 2, 5) (kd type) n F : factor F / 2^20. km group 0 = corner, 2 = edge, 5 = the rest | 2, 4 |
| marks_I.txt, marks_E.txt | same format, factor for shapes with two marked officers (S2) | 2, 5 |
| weights.txt | weights of flagged officers | 2, 4, 5 |
| g8_I.txt, g8_E.txt | a+b, then c for n = 0..30, one line per final pawn state in the order of lean5/vals/rows | 3 |
| mach_I.txt, mach_E.txt | integer machines in the format of ChessBound/R6Gen.lean (research/r6/mach.txt) | 3, 4, 5 |
| u8_I.txt, u8_E.txt | final values in the units of mach_* | 3 |
| patterns_3.txt, 4, 5 | file and rank of kd (files 0..3), kind, factor r, then triples file rank code: 3 = empty, 1 = marked officer of M, 4 = pawn of M | 5 |
| castle_factors.txt | machine, rooks of M, rooks of D with rights, n, factor on c | 6 |
| ep_g8.txt, ep_table.txt, ep_factors.txt, ep_mach_int.txt | machine for en passant (19 types, certificate only for a white lowest and a black pawn on adjacent files) | 7 |
| square_values.txt | values for comparison: S1 by types of the squares, S2 by the square of km | 4, 5 |

Claims to be checked in Lean:
1. Step 2, S1: for every class vector (o,g,h) at kd and (o',g',h') at km that the types allow (limits in weights.txt): letterings <= F/2^20 * c * product of weights. COMPUTED by ../chkfin.cpp: 411 million cases, 0 violations.
2. Step 2, S2: letterings with two marked officers (or a marked officer and a pawn) <= F/2^20 * c * r(kind) * weights, flags at kd only at distance 1 and a knight's move. COMPUTED: 0 violations against the tables t6a, t6p (mktab6.cpp).
3. Step 3: the certificate at depth 2, 244593 patterns, 359 states, numbers 0 to 26. COMPUTED in integers by pipe/cert6: 0 violations (files as they are here, before Lean).
4. Bad shapes (more doubly flagged than free officers): factor 0.163 * 2.2^-(n+1) with all weights times 2.2 (S1), 0.3062 * 2.4^-(n-1) with weights times 2.4 (S2). Lemma 2 of REPORT.md; 0.163 instead of 1/7 because the smallest weight is 0.86.
5. En passant: ep_table, ep_factors checked for all six types of kd (chkep.cpp, 411 million cases, 0 violations); certificate in integers (certe.cpp, depth 2, 334027 patterns): 0 violations. The files km+-1 do not use the forbidden square of a black pawn here.

**Digits: 192 bits, not 176.** These machines have values up to 2e6 (I) and 1e7 (E) at rare n, against 2e4 in mach.txt of branch r6. TEST with ev6 (present weights, only to see the rounding): machine I, square 67, 176 bits: 7.0 percent too large; 192 bits: equal to 240 bits in 6 digits or more (squares 33 and 67, both machines).

Extra Lean work: 1 none new for the certificate (two copies of the modules with other data). 2 new table check. 4 lines of kd in `Cell`, `dOp`, `Bd`, `fileAt`, weights by type of kd. 5 exact patterns from the proof of `reachable_double` (source square empty, before the farther checker), pattern states. 6 forced squares, table with fixed rooks. 7 types with a black pawn, pair of files.

NOT done: integer evaluation of the squares with the new weights and lines (values in square_values.txt are floating point); no part of this folder has been read by Lean.
