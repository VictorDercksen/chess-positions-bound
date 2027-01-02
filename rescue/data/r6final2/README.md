# Frozen data, second version: exact constants for both machines, new weights at D's king, exact marks

Same format as ../r6final (see the README there). Both machines, E (type of D's king 0 to 2) and I (3 to 5), changed. En passant files and `patterns_*` are unchanged: use those of ../r6final.

What is different from r6final
* `table_*`, `factors_*`: for n >= 19 and cap <= n - 12 from the exact number of letterings with the real colors, else from the bound without colors. Margin: factors 1e-6, constants 1.3e-7.
* `weights.txt`: NEW weights at D's king for S1 (line .915 .895 .880 .875 .860 .855, knight .952 .940 .935 .930 .923 .920 for types 0 to 5). Weights at M's king and for S2 as before, limits as before.
* `marks_*`: for the same tuples from the exact number, else without colors; margin 1e-6. For n = 1 the factor is not 0 (a checking pawn and one marked officer).
* `factorsB_*`, `marksB_*`: factors for shapes with more doubly classified officers than free ones in one color (colour-free bound with the new constants).
* `castle_factors.txt`: the old castling tables divided by the new constants (last column only tuples with positive weight in order_m3.txt).
* `g8_*`, `mach_*`, `u8_*`: machines for the new constants (kxs with the options of the frozen ones, pipe: gen, u8g, cert6, fin).

Hypotheses in Lean (R6IfaceE, commit b39ab0a): S1 and S2 for both machines need `Col6E`; factor fac or facB by `badC l`; term `3 * bad6 l` as before.

Checks: see LEAN_R6T.md, section "r6final2".
