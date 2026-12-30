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

## M2 — Turn parity and a computational characterisation

`Chess.HomePawns.parity` formalises T4. The initial dark-square count
is even. Every classified move changes the square colour of one man,
so the number of occupants on dark squares is odd exactly when Black
is to move. The clean build of all 22 jobs took 8.0 seconds, with
only the three permitted axioms for parity. For a second clean
comparison I extended the intermediate reference with darkCount and
the signature of parity. I added Chess.HomePawns.parity to the four
names, exported to m2.ndjson and ran
`lake comparator --paranoid --challenge-from-export=../m2.ndjson`.
All six kernels accepted all five statements in 57.0 seconds (G1).
The reference contains no distance or cardinality claim.

**G5 count experiment.** Run `python3 research/home_pawns/check.py`.
It compiles `research/home_pawns/rank.cpp` with
`g++ -O3 -std=c++17 -Wall -Wextra -Werror`, runs the separate
`research/exact/m0.cpp` traversal with `g++ -O3 -std=c++17`, and
runs `python3 research/exact/naive_m0.py`. A clean run took 3.48,
4.35 and 3.34 seconds respectively plus 2.81 seconds compiling.
Largest child RSS was 1,312,476 KiB on Linux. The script checks
all 16 reached totals against m0, all 30 layers including the root,
the combined exclusions and the first ten layers against Python.

The new traversal uses unordered pairs among the 40 squares outside
the wall. For each of the four rooks the three digits stand for
retained at home, returned home with rights lost, or shifted one
square inward. Rights bits and ternary digits are in a1, h1, a8, h8
order, least significant first. Overlaps are discarded. Twelve of
the fixed men are on dark squares, so the eight mobile men determine
the turn. Only a knight can attack the opposing king through this
wall. Such a check permits no reply inside this class.

For each non-overlapping placement, count each turn with the nonmoving
king safe as valid. Then use T4 to keep one possible turn and again
require the nonmoving king to be safe. Reverse each knight jump or
directed rook move, including both possible predecessor rights for
an inward move. Check that the nonmoving king in the predecessor was
safe. A predecessor need not itself have a last move for this local
test. Separately run breadth-first search from the opening and assign
each visited state its minimum depth. For every visited non-root state,
the reverse pass must find a predecessor of rank exactly one lower.
This terminates at the unique rank-zero state. The program also rejects
a missed candidate with a possible last move. No discrepancy was found.

| Rights | Valid | After parity | No last move | Reached | Maximum rank |
|---:|---:|---:|---:|---:|---:|
| 0 | 10071072 | 5035536 | 7940 | 5027596 | 29 |
| 1 | 5035536 | 2517816 | 3974 | 2513842 | 29 |
| 2 | 5035536 | 2517720 | 3972 | 2513748 | 29 |
| 3 | 2517768 | 1258884 | 1987 | 1256897 | 29 |
| 4 | 5035536 | 2517720 | 3974 | 2513746 | 28 |
| 5 | 2517768 | 1258884 | 1988 | 1256896 | 25 |
| 6 | 2517768 | 1258836 | 1988 | 1256848 | 25 |
| 7 | 1258884 | 629254 | 993 | 628261 | 25 |
| 8 | 5035536 | 2517816 | 3972 | 2513844 | 28 |
| 9 | 2517768 | 1258932 | 1987 | 1256945 | 25 |
| 10 | 2517768 | 1258884 | 1987 | 1256897 | 25 |
| 11 | 1258884 | 629630 | 994 | 628636 | 25 |
| 12 | 2517768 | 1258884 | 1986 | 1256898 | 28 |
| 13 | 1258884 | 629630 | 994 | 628636 | 24 |
| 14 | 1258884 | 629254 | 994 | 628260 | 24 |
| 15 | 629442 | 314721 | 497 | 314224 | 21 |
| All | 50984802 | 25492401 | 40227 | 25452174 | 29 |

The two traversals use the same geometric reduction. Agreement can
miss a common modelling error. The full predecessor and distance
claims still need a Lean proof.

### Exact reduced move graph (G1)

In `ChessBound/HomePawns/Graph.lean`, `Layout.safe` reduces attacks
on e1 to enemy knights on f3 or d3, and attacks on e8 to f6 or d6.
A quiet move cannot change the enemy knights, so a checked player
has no reply remaining in the class (`no_reply`). For a reachable
dense parent, `edge_iff` proves both directions of the move test.
`visit_iff` proves that starting at the opening and taking only these
edges gives exactly the reachable dense positions. It does not assert
that the C++ traversal implements this graph correctly.

I moved the original proof unchanged to HomePawns/Basic.lean. A fresh
comparison added the four statements above and their definitions to
the intermediate challenge. The first export missed the throne
definition used by Lean to share a pattern matcher with danger.
The comparator rejected the declaration mismatch. I included throne
before danger in the reference, leaving the solution fixed. All six
kernels accepted all nine statements in 63.9 seconds with
`lake comparator --paranoid --challenge-from-export=../test.ndjson`.

## M3 — Encoding and a proved upper bound

**G1.** `Chess.reachable_home_pawns_upper` gives an injection from the
full predicate of C10 into `Fin 28627830`. This is an upper bound for
this class, with no restriction on the number of plies. The proof
does not use any output of the numerical experiments.

* Material.lean proves that a knight jump or a paired rook move
  preserves two knights per colour and one rook per wing.
* Pairs.lean indexes the 780 unordered pairs in the exact square
  order used in rank.cpp. Rooks.lean recovers each ternary digit.
  Rights distinguish a rook at home after an excursion from one
  that never moved.
* Encoding.lean proves both inverse laws. Decoding a reachable dense
  position's key restores the entire position. Reading any non-overlapping
  decoded key restores that key, even before checking reachability.
* Indexed.lean gives the flat index `(r * 780 + w) * 780 + b`.
  There are 49,280,400 raw slots, including overlaps. The initial
  index is 543658, with digits (0, 696, 778). `indexed_bijection`
  pairs the **visited** indices with precisely the desired positions.
* Compact.lean removes the four rook squares before choosing the white
  pair, leaving 630 choices on 36 squares. Removing that pair leaves
  561 choices on 34 squares for Black. The injection uses
  81 × 630 × 561 = 28,627,830 slots. Some have no legal history.

### Independent statement check

In a fresh reference copy of main at the base above, use the C9 setup
with only `ChessBound.Rules` imported. Retain the full C10 position
predicate. The intermediate statement is an **injection** from that
subtype into `Fin 28627830`, named `Chess.reachable_home_pawns_upper`.
This is a separate theorem. C10 still requires the exact bijection.

Use `lake build Challenge` and
`lake env leanexport Challenge > ../test.ndjson` in the reference copy.
With just this theorem in comparator.json and the same solution module,
permitted axioms and host mount setup as before, run
`lake comparator --paranoid --challenge-from-export=../test.ndjson`
from a fresh solution copy. All six kernels accepted (100.6 seconds,
three Lean threads, con-leche peak RSS 0.98 GiB). A separate
`lake build ChessBound.HomePawns` and `#print axioms` checked both
inverse laws, the indexed bijection and `card_of_ranked` with only
the permitted axioms. These intermediate checks do not certify the C++ code.

### Remaining proof

`HomePawns.card_of_ranked` reduces the final theorem to a finite set
of selected indices, a proof of its size, closure under the reduced
moves, inclusion of the root, and a strictly earlier selected parent
for every other member. The computations in M2 suggest how to supply
these data. The final comparator has not accepted a numerical bijection.
