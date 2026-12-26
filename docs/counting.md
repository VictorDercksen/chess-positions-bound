# Counting positions that satisfy `Inv`

(work in progress, see the table at the end)

## Rung 1: material, bishop colours, pawn files

A board is encoded by its pawn pattern and by one letter for each other square. For fixed numbers
`a`, `b` of white and black pawns and `m` matched pairs, the letters are placed kind by kind, so the
number of placements is a sum of products of binomial coefficients.

Bishops: if a side has `B >= 2` bishops, all on squares of one colour, the excess is one larger than
if both colours occur. For any colouring of `n` available squares, at least
`C(floor(n/2), B) + C(ceil(n/2), B)` choices are of a single colour (`bal_le`), which gives an upper
bound for the number of placements without tracking colours in the pawn pattern.

Pawn patterns are counted per file in a polynomial packed into one natural number (base `2^80`),
and the eight files are multiplied. The coefficient of `(a, b, m)` is a digit of that product
(`S_digit`).

Castling rights prescribe the king and rook squares. An en passant target prescribes two empty
squares, the pawn that advanced and the pawn beside it. This gives 480 cases with 27 distinct
values.
