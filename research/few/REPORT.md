# C9. Exact counts with few men

## M1. Two kings

**G1.** Exactly 7,224 reachable positions have at most two men. The clean
comparison against the C9 statement passed the default kernel in 1m19s
and printed `Your solution is okay!`. The independent count agreed.
The paranoid comparison passed in 2m16s. Lean paranoid, lean4lean,
nanoda, con-leche, con-ron and Lean default all accepted the solution.

Base `ffa033b2f528164acd535e60897901dc82217c40` on main. Work by Codex
(GPT-6), run by Victor Dercksen. The statement and the 48-ply game come
from work/C9.md. The comparator script follows research/solve_won/check.sh.
The separation of necessary and sufficient conditions follows
research/EXACT_PLAN.md.

### Argument

* The invariant supplies both kings. Clearing their two distinct squares
  removes two men. Every remaining square must be empty. The invariant
  excludes all rights and en passant, and the last mover's safety excludes
  adjacent kings.
* Order the squares by whose turn it is. The game reaches (e1, f4) with
  White to move. Seven further moves exchange the kings and give the same
  ordered pair with Black to move. Both replays use Low.play_next.
* The generator does a breadth-first search from this one ordered pair.
  For each other separated pair (x, y), the kernel checks a source z,
  separation of (z, x), adjacency of z to y and a strict depth decrease.
  The table is only a hint. The induction uses the actual legal move z to y
  from (z, x) with the opposite turn. The largest generated depth is 13.
* Sum 64 filtered row lengths to get 3,612 ordered pairs. Keeping the turn
  gives two disjoint copies. Recover the key from the turn and the two kings.
  The classification supplies the inverse direction.

### Reproduction

Run from the repository root with Lean 4.37.1. The check archives the Git
index and the base independently. Stage the intended files first if editing.

    python3 research/few/tree.py
    git diff --exit-code -- ChessBound/Few/Tree.lean
    python3 research/few/kings.py > /tmp/kings.txt
    lake build ChessBound.Few
    python3 tools/reach.py
    research/few/check.sh --paranoid

The generator reproduced the table byte for byte. The independent program
uses Cartesian coordinates, permutations and two graph traversals. Both
directions visited every legal placement from the supplied end position.
It lists 7,224 distinct rows as White square, Black square, turn. It does
not replay the opening. Lean checks that part. The build passed and the
axiom printout contained only propext, Classical.choice and Quot.sound.
The import audit listed 580 existing skipped files and no new ones.

The first comparison stopped before judging the solution because the host
lacked /root and /run/user. A separate Bubblewrap test failed to set up
loopback. I created the two empty mount points and used the existing S7
offline launcher. It retains the comparator's filesystem sandbox. The host
had 9.7 GiB RAM. Each comparison used four logical CPUs and three Lean
threads. The commands for this host were

    export LEAN_NUM_THREADS=3
    export COMPARATOR_BWRAP=$PWD/research/solve_won/offline-bwrap
    export TMPDIR=$(dirname "$PWD")
    time taskset -c 0-3 research/few/check.sh --paranoid
    time taskset -c 4-7 research/few/check.sh

### What failed and what comes next

A trial descent towards two opposite corner boxes had 16 non-root pairs
without a decreasing step. The checked predecessor tree eliminates the
need for geometric case splits. The full default library build and perft
were not run. No outside data are required.

For M2, separate the owner of the extra man from the side to move.
Examine missing quiet predecessors, then allow restored captured men,
promotions and castling. A missing quiet predecessor alone cannot exclude
a position. Establish reachable seeds for every surviving component before
trying to certify a larger count.

## M2. Three-man search, no comparator result

**G5 candidate.** The enumerator returns 3,895,474 positions with at most
three men. This includes the 7,224 from M1. The forward search and the
retrograde filter agree on membership for every static candidate. They
share attack and square functions, so this is not an independent G3 check
of the search. The Lean theorem still states K = 2.

Each row below is for **one** colour owning the third man. The program
runs both colours from their own games. The two sets have the same sizes.
The last column counts exclusions after static legality.

| Extra man | Reached | Excluded |
| --- | ---: | ---: |
| Pawn | 330,564 | 788 |
| Knight | 429,424 | 16 |
| Bishop | 416,482 | 746 |
| Rook without rights | 399,106 | 6 |
| Queen | 368,452 | 0 |
| Rook with a right | 97 | 114 |
| Total per colour | 1,944,125 | 1,670 |

### How to repeat the search

    python3 research/few/three.py > /tmp/three.txt
    python3 research/few/three.py --rejected > /tmp/rejected.txt
    LC_ALL=C sort -u /tmp/three.txt | wc -l
    sha256sum /tmp/three.txt /tmp/rejected.txt
    python3 research/few/verify_seeds.py

The first two commands build the search with g++ and replay the seeds with
research/v4/games/rules_own.py. They emit White king, Black king, turn,
extra piece and square, then any castling right. Upper case denotes White.
A dash means absent. There cannot be an en passant target, which needs two
pawns. The rejection list includes the two-ply bishop exclusions.

The 20 games in seeds.txt are inputs, chosen by cooperative play from the
initial board using research/v4/games/rules.py. I kept a home pawn and an
opposing knight, or a home king, rook and friendly knight. I preferred
captures, broke ties with a seeded random score and discarded games that
failed to leave exactly the required material and rights. The moves are
included in full so that reproducing the search needs no randomness.

A clean archive gave 3,895,474 distinct output rows in 31s and 3,340
distinct rejected rows in 29s. The lists had no overlap. The first list
was identical to the development run. The SHA-256 digests in command
order are

    ff11220aa7b5ea4ab6df8cc2981b210ff8a640424e8e918503e371948e1ee314
    70dc04a3dbee1a034f4254b531f0b384f5c85e4748554d18b777cacca128eec1

The last command generated 20 temporary Lean modules and checked the
2,400 plies against Low.play_next in 1m47s. All 20 end positions passed
and each axiom printout contained only the three permitted axioms.
This tests the openings only. The C++ search after them is unverified.

### Why a quiet search failed

* A king and pawn against a king can enter a checking position by taking
  a knight diagonally. Playing only quiet moves within three men missed
  these entries. Keeping a knight through promotion also supplies lost
  line blockers. For example, with White king b2, White rook a1, Black
  knight b1 and Black king d1, Rxb1 gives check. Erasing the knight in
  the predecessor would put Black in check before White's move.
* With one right left the owner cannot have just moved. Moving either
  remaining piece would lose the right. Keep the home pair fixed and let
  the other king take a friendly knight on its last move.
* One ply of retrograde analysis left six extra bishops per colour. For
  example, White king c2, White bishop b1, Black king a1, White to move
  passes that test. Black must have come from a2. The adjacent bishop
  check on a2 cannot be discovered. The bishop could only have arrived
  through a2 or c2, occupied by the two kings, and White cannot promote
  on b1. Restoring a captured man on a1 does not help.

### Remaining G1 work

The check for K = 3 must establish both directions inside Lean. Use
InvariantShape to restrict the last move, and repeat it for the forced
adjacent bishop checks. With a fixed pair of kings, represent available
third squares by a 64-bit mask. Sum the row counts over king pairs, turns,
material and rights. For the lower direction, avoid certifying the full
four-man search. Extract paths only for the three-man components that
need an opening, a capture or a promotion. The K = 2 predecessor induction
can then be reused in concept. The mask counts and the coverage of these
paths have not been verified in Lean.
