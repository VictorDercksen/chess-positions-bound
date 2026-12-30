# C10 — 32 men with all pawns on their original squares

Base `acf22689758a12dba651332c126ae0dc9312e3d1`. The exact cardinality
challenge is open. The following results concern this class alone.

## M1 — No return and move geometry (G1)

`Chess.HomePawns.dense_iff` identifies the class using the two rank
predicates of C10. `no_return` says every reachable predecessor of a
member is a member. The population cannot increase. A pawn cannot
arrive at its own starting square because the previous pawn rank lies
between 1 and 6. Undo each move shape, including promotion and both
two-piece updates, to recover all sixteen original pawns.

`layout` fixes the 16 pawns and the central four men of both back ranks.
First remove every mobile man. Even there the central men have no exit
to an empty square. Additional blockers only shorten a slide.
`classify` states that a move ending in the class is a noncapturing
knight jump or a rook toggle inside a–b or g–h on its own rank. Neither
castling nor promotion is possible. Neither endpoint has an ep target.
The proof uses `ChessBound.Invariant` and the shape analysis in
`ChessBound.InvariantShape`. Geometry follows T4 in
[the experiment report](../exact/REPORT.md).

### Checks

Run `lake build ChessBound.HomePawns` from a clean checkout. In a scratch
Lean file import that module and run `#print axioms` on the four theorems
above. Only propext, Classical.choice and Quot.sound occur.

For this intermediate check I used a temporary reference module, separate
from the solution. It imports `ChessBound.InvariantCount` from clean main
and specifies Home, Dense, wall, slot, mobile, Layout, paired and Quiet
with the four signatures above in namespace Chess.HomePawns. As in C9,
add a temporary Challenge library in both copies. Use solution module
ChessBound.HomePawns, those four full theorem names, no definition names
and the three permitted axioms. From the reference copy run
`lake build Challenge` and `lake env leanexport Challenge > ../m1.ndjson`.
From the clean solution copy run
`lake comparator --paranoid --challenge-from-export=../m1.ndjson`.
All six kernels accepted (42.5 s, three Lean threads). This checks the
intermediate statements only. It does not check a position count.

The first sandbox launch failed before building because this host lacks
/root and /run/user. I used the repository's offline-bwrap with the two
temporary mounts omitted only when those paths do not exist. The
network namespace and read-only filesystem mounts stayed in place.

## M2 and M3 — Open

The separate baseline `g++ -O3 -std=c++17 research/exact/m0.cpp -o /tmp/chess-m0`
then `/tmp/chess-m0` reported 25,452,174 (G5). The independent
`python3 research/exact/naive_m0.py` agrees through nine plies only.
A Lean characterisation and a bijection remain to be checked.
