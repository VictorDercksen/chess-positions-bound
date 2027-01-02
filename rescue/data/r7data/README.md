# Frozen data of the second step (stages B and C), 29 December. State of each part is given; r6final2 stays valid for stage A
M = side that has just moved (king km), D = side to move (king kd). n officers, a / b pawns of M / D, cap = min(38+f-2a-2b-n, 16-a-b). Types of squares, limits and colours as in R6Iface, R6IfaceE.
E = machine for types 0 to 2 of kd, I = types 3 to 5. Group of km: 0 corner, 2 edge, 5 the rest. Factors have the denominator 2^20.

## s2: S2 with an own table and with lines followed (stage B). FROZEN 29 December 04:00
Statement for the table side (hypotheses as TableS2N): with n = l.length + mk.length, d = table_E2 / table_I2, g = marks_*2, gB = marksB_*2:
`NN2 a b f l mk * 16 * 100 * 2^20 * 512^l.length <= (if badC l then gB tm td n else g tm td n) * d td n a b f * rT ty * wt62 l * (16 + 3 * bad6 l)`
| File | Content |
|---|---|
| table_E2.txt, table_I2.txt | n a b cap d. For n >= 19 and cap <= n-12 from the exact number of letterings with colours (120 tuples), else colour-free. 0 exactly for n = 0 (81 tuples) |
| marks_E2.txt, marks_I2.txt | group, type of kd, n, g: the SAME number 1048579 for all types and n >= 1. One table serves all types; the table is the maximum over the types |
| marksB_E2.txt, marksB_I2.txt | gB, colour-free bound; equal to g for n <= 18, at most 24 percent larger (n = 19) |
| g8_E2.txt, g8_I2.txt | a+b, then d for n = 0..30, one line per final pawn state in the order of lean5/vals/rows |
| mach_E2.txt, mach_I2.txt, u8_*2.txt | integer machines in the format of R6Gen, present family of patterns (244593), sizes 84,88,88,76,62,42 |
| s2_values.txt | values per square of km (floating point), for comparison; total S2 = 4.013e43 (I 2.244, E 1.769), before bad shapes and rounding |
| MD5 | checksums |
Weights: `wt62`, unchanged (km 6/8, 6/8, 7/8; kd 49/64, 49/64, 56/64). rT unchanged.
Lines of kd: class o for the first man on a rank or FILE line of kd at distance 1 to 4 (all squares between empty; the men on the squares of the pattern itself are marked, not classified); class g only for the four
diagonal neighbours; class h as before. Vertical and horizontal lines cost states 29.7 instead of 18.7 per boundary; the vertical ones cost none. Any subset of these lines is valid with the same table.
Patterns: `DC.pats 4`, unchanged.
Machines: first lines `20 20 40 4` (I) and `20 20 40 6` (E), so 40 + 16 + 20 = 76 < 79. cert6: 244593 patterns, 0 violations for both in the first pass, no repairs. Loss of the compression 2.1 (I) and 2.9 percent (E) by kxs.
Rounding with the present weights (squares 33, 67): 192-bit digits 5e-5 or less above 240-bit digits.
Castling keeps the present machines and the table of r6final2.
Checks: colour-free part 214272 maxima, exact part 4320 maxima (cf2.txt, exm1.out, exm2.out), 0 violations, largest ratios 0.9999981 and 0.9999970 (../tracks/r6/s2/chkS2.py). The exact maxima exm* are floating point with
relative error below 1e-11; for two marks and n = 20 to 26 they were confirmed by proto2 in exact integers.

## ep: en passant as an own run (stage B). FROZEN by the evaluation agent, copied from branch r6e (research/r6), runs started 29 December 03:11
mach_P.txt, u8_P.txt (values), mach_Pt.txt, u8_Pt.txt (surplus, old term), rho.txt (rhoE in E7Fac: table E <= rho(n) * table I). The table is table_I of r6final2 for all types of kd; no new table statement.
Certificates: 213869 patterns, 0 violations for both (their cert6e). Sample of 194 of 3612 pairs with their integer program: whole 9.1e42 +- 0.3e42.
For comparison, my run with exact pawn states and the tables of r6final2: 7.31e42. The difference (0.018e44) is the price of one table and of 59 functions. A larger machine is possible later; it needs only a new certificate.

## stagec: checking pawns apart (stage C)
### h, hB, "no attacker". FROZEN 29 December 05:40
`NN2 a b f l [] * 16 * 2^20 * 512^l.length <= (if badC l then hB tm td n else h tm td n) * e td n a b f * wt62 l * (16 + 3 * bad6 l)`, n = l.length, the checking pawn not counted in n (it is one of the a pawns).
**e = c6N, the table of r6final2** (CHANGE of the first plan e = d: d is 0 for n = 0, where positions with a checking pawn exist, and d fits this case worse). So the machines with proved certificates for c6N (Es, It) serve this run.
| File | Content |
|---|---|
| h_E.txt, h_I.txt | group of km, type of kd, n, h (denominator 2^20). Good shapes: exact range n >= 19 and cap <= n-12 with colours, else colour-free |
| hB_E.txt, hB_I.txt | colour-free, hB >= h; equal for n <= 18, at most 22 percent larger (n = 19) |
Checks (../tracks/r6/s2/chkP.py): 76284 colour-free and 2160 exact maxima, 0 violations, largest ratios 0.9999982 and 0.9999977. Exact maxima in floating point, stored with 24 bits, enlarged by 2e-7.

### The two runs (definition; evaluation side)
- M's pawn attacks kd = (f, r) from (f-1, r-1) and (f+1, r-1). Main run (S1 machines with types 10 to 12, tables and factors of S1 unchanged): on these squares a pawn must be D's, but only if the file has one or two pawns and no
  forbidden square of km is in use there. In all other files nothing is excluded, so those boards stay in the main run and need no other.
- Pawn run: one pawn of M on one of the two squares, file with one or two pawns (types 7 to 9), no other attacker, r >= 3 (counted from 0 on M's side): the home rank rule. On the file of the pawn and on the other
  one the squares of km are not used. All lines of kd to distance 4 may be followed as in S1, or fewer: h does not depend on it.
- Home rank rule: a pawn of M on its home rank has never moved and its attack cannot be uncovered, so kd would have been in check before M's last move. 0 of 106307 legal positions rejected.
### S1 machines with types 10 to 12: running, NOT FROZEN
Types: 10 one black pawn; 11 two pawns, the lower black; 12 two pawns, the upper black (rows = rows of "k pawns" minus rows with the white pawn there). Patterns: at most two white marks (7 to 9), at distance 2 if two, and at
most two black marks (10 to 12), at distance 2 if two; 1089851 patterns.
