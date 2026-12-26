# Counting positions that satisfy `Inv`

The invariant `Inv` (file `ChessBound/Inv.lean`) is a necessary condition for reachability. This
note describes how the number of positions satisfying it is bounded, and what is proved.

| Theorem | Uses | Bound |
|---|---|---|
| `Chess.inv_card` (`Count.lean`) | material, bishop colours, pawn files, castling, en passant | 5276337222093968215195061095136956576829200724 |
| `Chess.inv_card_safe` (`CountMain.lean`) | the same, and king safety for plain positions | 1460868971982229059776892288107090760808024762 |

Both are checked by the Lean kernel alone; `native_decide` is not used. "Plain" means: no castling
right and no en passant target.

Contributions to the second bound:

| Part | Bound |
|---|---|
| plain positions, one side to move | 683320135709438038203997064919146327235773971 |
| plain positions, both sides | 1366640271418876076407994129838292654471547942 |
| castling right and no en passant target | 56339957261132196149015708347774995576588998 |
| en passant target | 37888743302220787219882449921023110759887822 |

## Material and pawn files (first bound)

A board is encoded by its pawn pattern and by one letter for each other square. For fixed numbers
`a`, `b` of white and black pawns and `m` matched pairs, the letters are placed kind by kind, so the
number of placements is a sum of products of binomial coefficients (`asg_peel`, `side_free`).

Bishops: if a side has `B >= 2` bishops, all on squares of one colour, the excess is one larger than
if both colours occur. For any colouring of `n` available squares, at least
`C(floor(n/2), B) + C(ceil(n/2), B)` choices are of a single colour (`bal_le`). This gives an upper
bound for the number of placements without tracking square colours in the pawn pattern.

Pawn patterns are counted per file by a polynomial in (white pawns, black pawns, matched pairs),
packed into one natural number in base `2^80`. The eight files are multiplied, and the coefficient of
`(a, b, m)` is a digit of the product (`S_digit`).

Castling rights prescribe the king and rook squares. An en passant target prescribes two empty
squares, the pawn that advanced and the pawn beside it. This gives 480 cases with 27 distinct
values (`CountPos.lean`, `CountRung1.lean`).

## King safety (second bound)

Fix the side not to move and the square of its king.

1. A *shape* records for each square: empty, white pawn, black pawn, own king, enemy king, other
   man. A man that is the first on a rank or file ray from the king cannot be an enemy rook or queen
   (class `O`); the first on a diagonal cannot be an enemy bishop or queen (class `G`); a man a
   knight's move away cannot be an enemy knight (class `H`). The enemy king is not adjacent, and no
   enemy pawn attacks the king (`CountKing.lean`, `CountSafe.lean`, `CountCode.lean`).
2. For a shape with `K` men and class sizes `o`, `g`, `h`, the number of ways to choose the kinds of
   the men is at most an explicit sum `LV` (`asg_G2` in `CountLetter.lean`), with the bishop colour
   bound from above applied to both sides.
3. A table `c` with `LV(K,o,g,h) <= c(K,a,b,m) (3/4)^(o+g) (7/8)^h` for all class sizes is checked
   (`CountLV.lean`, `CountLVFast.lean`, `CountLet*.lean`). Hence the bound becomes the sum over
   shapes of a product weight times `c(K,a,b,m)`.
4. Product weights allow a recursion file by file, starting at the king's file, whose state is the
   set of rays (upwards diagonal, rank, downwards diagonal) that are still open
   (`CountShape.lean`, `CountWeight.lean`, `CountGeo.lean`). Polynomials in the numbers of white
   pawns, black pawns, matched pairs, men and enemy kings are packed in base `2^160`; terms with too
   many pawns or men are removed after each product with a bit mask (`CountMask.lean`,
   `CountPack.lean`, `CountCol.lean`). Exchanging the two sides of the king halves the work.

A separate C++ computation (not proved) gives 1197673340140480570490974350307548283489513592 plain
positions with the king of the side not to move unattacked, so the proved bound for this part is
about 14 percent too large. The loss comes from the weights in step 3 (estimated at about 4 percent
from a sample) and from the bishop colour bound when few squares are available. Castling and en
passant positions do not use king safety, and make up 6.4 percent of the bound.

## Checks

A C++ prototype with floating point arithmetic gives 1.36664e45 for the plain positions, equal to
the proved value in all printed digits. The fraction of Tromp's sample of 10^6 positions that
satisfies material, bishop colour and king safety conditions is 0.1411, that is about 1.23e45, and
is below the bound, as it must be.

## Building

The modules `CountRank0..7` and `CountLet0..3` contain the large kernel evaluations. They form an
import chain so that they are built one after the other. Peak memory is about 5 GB; these modules
take about 13 minutes on one core, and `CountRung1` takes about 3 minutes.
