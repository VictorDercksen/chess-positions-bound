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

### Exclusions from the candidate set

**G1.** `Chess.reachable_home_pawns_no_double` rules out two knights
checking the same king. The waiting king was safe before the last move.
Every enemy knight now checking it must have arrived on that move,
which has only one destination. This reasoning does not use a search.

**G1.** `Chess.home_pawns_blocked` exhibits 51 distinct positions that
are unreachable with both kings safe, all 32 men present and all pawns
home. A knight needs an empty origin that did not already attack the
waiting king. A rook needs its other slot empty and its right lost.
`can_retreat` proves this necessary test, including the initial case
which passes it directly. The 51 positions fail it. For example, in
index 486345, Black is to move, White has knights on g8 and h6, and
Black on f5 and g4. All rooks retain their rights. The sole empty
geometric origin for a white knight is f6 for the knight on g8.
From f6 it would already have checked the black king on e8.

The blocked line of rank.cpp supplies the sorted indices stored in
Blocked.lean. The kernel checks their order, read-back, both king
safety tests, the full class predicate and the obstruction. In a
scratch negative control I replaced the first entry with 543658
(the opening). Lean rejected the claim that all entries fail retreat.
This is an existence theorem. It does not assert that 51 exhausts
all unreachable boards whose kings are safe.

Reproduce the three unconditional results with
`bash research/home_pawns/check_partial.sh --paranoid` from a clean
checkout. The script uses the staged tree and temporary statements
importing only Rules from the pinned main commit. It does not check
the final C10 goal. The three-statement comparator passed all six
kernels in 212.8 s, con-leche peak RSS 2.51 GiB. I also ran the script
without --paranoid (112.6 s including export). The comparator checks
preceded the final conditional row assembly. The final module build,
axiom audit, skipped-file comparison and both paper number checks passed.

### A formula to test, and the two remaining obligations

**G5 for the board count.** `python3 research/home_pawns/check.py`
also evaluates a square-colour formula and compares each rights
bucket to the two traversals. Of 25,492,401 placements passing parity
and safety of the nonmoving king, the traversal excludes 40,176 double
checks and the 51 listed indices. The subtraction gives **25,452,174**.
All 16 buckets matched. Only the 51 indices are taken from the search
for this formula. The count of double checks comes from the formula
and is checked against the traversal.

For a fixed ternary rook configuration, let d be the number of dark
squares among the 36 remaining squares and l = 36 − d. The mobile
rooks occupy 20 − d dark squares. Choose the pair of the side to move
first, with i dark members. Exclude d6 and f6 (two dark squares) for
White or d3 and f3 (two light squares) for Black. The second pair can
use d − i dark and l − (2 − i) light squares. Keep exactly those j
for which 20 − d + i + j has the required parity. To remove double
checks, fix the second pair on its two checking squares and keep
the first pair off all four checking squares. The fixed pair contributes
even parity. Subtract the listed exceptions for this rook configuration.

**Lean status.** `sum_proposed` evaluates the sum of the 81 arithmetic
expressions in the kernel. It does not establish that each expression
counts the intended boards. `Seen.candidate` proves the filter loses no
reachable position. `card_of_rows_and_parents` shows precisely what is
still needed to establish the numerical bijection.

1. For each rook configuration, exhibit a duplicate-free enumeration
   of just its surviving indices with the proposed length (`Row`).
2. For each surviving index except the root, exhibit a surviving parent
   and a move with the right child and strictly smaller parent rank.
   `ranked_of_parents` then supplies closure. No shortest-path claim
   is needed.

The final comparator has not accepted a numerical bijection.

### M3 progress — exact candidate count

**G1 upper bound.** The first obligation above is closed. There are
exactly 25,452,174 candidate indices. Every visited index is a candidate.
The filtered upper bound alone does not prove reachability of all of them.

Grid uses a bit per labelled placement in a base-40 word. Placement,
Turn and Canonical relate these bits to the chess predicates, including
the individual rights, both king tests and all permutations of each
blocked index. Only increasing pairs enter the count. Population proves
the parallel addition of adjacent fields agrees with the length of
the filtered list of bit indices. Totals compares the result with
the proposed expression for each rook configuration. Rows constructs
each duplicate-free list and proves completeness and its length.

An initial joint reduction peaked at 6,878,168 KiB, over the module
limit. Three sequential groups of 27 with asynchronous elaboration
disabled took 19.5 s and 3,255,184 KiB in the standalone test. The clean
build took 24 s for Totals. At this revision the intermediate challenge
in check_partial.sh uses the stronger bound. The run of
`bash research/home_pawns/check_partial.sh` from a staged tree took
207.8 s including reference export. The default kernel accepted
Chess.reachable_home_pawns_filtered_upper, the double check exclusion
and the 51 witnesses. Same sandbox setup as M1. The numerical
bijection still needs a lower bound.
