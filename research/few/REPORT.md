# C9. Exact counts with few men

## M1. Two kings

**G1.** Exactly 7,224 reachable positions have at most two men. The clean
comparison against the C9 statement passed the default kernel in 1m19s
and printed `Your solution is okay!`. The independent count agreed.
The additional paranoid comparison was started separately.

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
