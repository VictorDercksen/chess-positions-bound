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

For the M1 challenge use commit `ff5bf48` with Lean 4.37.1. The current
check targets M3. Run from the repository root. The check archives the Git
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

### What failed in M1

A trial descent towards two opposite corner boxes had 16 non-root pairs
without a decreasing step. The checked predecessor tree eliminates the
need for geometric case splits. The full default library build and perft
were not run. No outside data are required.

## M2. Three men

**G1.** Exactly 3,895,474 reachable positions have at most three men.
Of these, 3,888,250 have exactly three men and 7,224 have only the
kings. The default comparator accepted `Chess.reachable_men_card` and
printed `Your solution is okay!`. The independent listing agreed.
The statement counts positions, including the turn,
castling rights and en passant field. It does not count different games
to the same position separately.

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
    python3 research/few/compare_lists.py /tmp/three.txt /tmp/rejected.txt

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

The seed verification generated 20 temporary Lean modules and checked the
2,400 plies against Low.play_next in 1m47s. All 20 end positions passed
and each axiom printout contained only the three permitted axioms.
This command tests the openings only. The two directions of the C++
search share geometry code. Neither is used as a premise in Lean.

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

### From games to an exact count

1. **Classify the board.** `Placement.lean` removes both kings. When
   three men are present the remaining list has length one. Its member
   determines the owner, kind and square of the extra man. King uniqueness
   uses the singleton argument from `ChessBound/CheckRule.lean`. A surviving
   right requires a rook at its home square and its king at home. Two
   opposite pawns would be required for en passant.
2. **Build the static masks.** A layer fixes owner, kind, square and whether
   a right remains. Each of the 612 layers has a mask per turn. Bit
   `64 * b + w` records the owner's king on w and the other king on b.
   The static tests exclude overlaps, touching kings, back-rank pawns,
   inconsistent rights and attacks on the side that just moved.
   `Masks.lean` and `Bits.lean` relate the bit operations to the rules.
3. **Find enough entry points.** Starting from provisional a1/h8 king
   pairs, `proof.py` identifies gaps in the reach of quiet moves. It asks
   `routes.cpp` for games to those targets, the starting pawn placements
   and the placements with a right. The four-man search keeps a knight
   until a capture. The generated Games modules replay all 20 openings
   and 5,525 further plies along 438 paths with `Low.play_next`. The
   provisional pairs supply no reachability assumptions.
4. **Grow the forward masks.** The generator prioritises incoming moves
   adding the most new king pairs and alternates king steps to closure.
   `Forward.lean` checks the starts, transfers between layers including
   promotions, and each round of legal king moves. Every set bit therefore
   has a path from the initial position. The argument needs no assumption
   that the search exhausted its graph.
5. **Exclude the difference.** `Last.lean` uses `InvariantShape` to
   classify the last move. `Undo.lean` allows the captured man to have
   occupied the destination. `Retro.lean` proves the resulting necessary
   conditions, including the earlier bishop arrival and the loss of
   castling rights when a home square is touched. For each layer and
   turn, `Finish.lean` checks that the forward mask is contained in the
   static mask, the listed exceptions fill the difference exactly, and
   every exception fails the necessary test. Only 3,340 positions need
   that test.
6. **Count without duplication.** `Population.lean` relates recursive
   counts of set bits to filtered lists of bit indices. The generated
   table checks all the layers against a filtered Cartesian product.
   `Chess.Few.Three.readBack` in `Placement.lean` recovers the key from
   the position. Board size separates this list from the two-king list.
   `Combine.lean` indexes their concatenation by Fin and proves both
   injectivity and surjectivity.

### Reproduce M2

Use commit 614cbe6, where `check.sh` still targets three men. The theorem is
now called `Chess.reachable_three_card`. From the repository root with
Python 3, g++ and Lean 4.37.1, run

    export LEAN_NUM_THREADS=3
    python3 research/few/proof.py
    git diff --exit-code -- ChessBound/Few/
    lake build ChessBound.Few
    python3 tools/reach.py
    research/few/check.sh

The generator refuses to overwrite a file without its generated header.
The comparator script uses the Git index, so stage intended edits before
testing a changed version. It exports the challenge from the M1 base on
main, checks the independent listing and its distinct count, then invokes
`lake comparator --challenge-from-export=../challenge.ndjson`. On this host
use the same offline launcher, TMPDIR and CPU affinity as in M1.

### M2 checks and setbacks

* The first regeneration used a different heartbeat limit for the Games
  modules. The generator now preserves their lower limit of 8,000,000.
  A clean rerun reproduced every generated Lean module byte for byte.
  Regeneration during a development build caused Lake to reject two
  changed files. The subsequent build with stable inputs passed.
* A first combined mask proof exhausted resources during reduction.
  Separating the static membership lemma avoids expanding a large mask
  when the turn has not yet been fixed. The final build of
  `ChessBound.Few` passed all 228 jobs. The axiom printout for
  `Chess.reachable_men_card` lists only propext, Classical.choice and
  Quot.sound. The import audit returned the same 580 skipped modules
  as main, with no new ones.
* In the comparison archive the independent listing took 53s. It again
  had 3,895,474 distinct rows and the digest above. As an additional
  diagnostic, `compare_lists.py` reads the generated mask declarations
  and compares every bit with the listings by square, turn, man and
  castling right. Both lists matched in 3.6s. Separate negative tests
  detected a duplicate, a missing row, an altered right and a changed
  turn. This diagnostic is outside the proof and the enumerator.
* The comparison used a clean archive for each side, four logical CPUs,
  three Lean threads and a host with 9.7 GiB of RAM. The solution build
  started with the game and forward modules. Before comparison I checked
  all sources against a fresh archive and verified `Rules.lean` against
  main. The workspace restarted during the first comparison. I reran the
  comparator on the clean build with the same exported challenge. The
  solution exports before and after the restart were byte-identical.
  The clean build took about 14 minutes. The default comparator rerun
  accepted the solution in 29m17s. The judged Lean files are unchanged.
  The final generator adjustment, diagnostic and report do not enter the
  Lean imports.

The M2 proof is much larger than M1. I used the default comparator for
M2 and did not run the paranoid kernels, the full library build or perft
for this milestone. No external data are required.

### Beyond three men

For K = 4 the one-man layer no longer determines a unique owner. A
candidate extension would need to handle en passant, pairs of checking
men and interacting pawn paths. No count for K = 4 is claimed here.

## M3. At most four men

**G1.** Exactly 1,031,004,320 reachable positions have at most four men,
kings included. Lean's kernel accepts `Chess.reachable_men_card` with
the three permitted axioms, and a separate program gives the same number.
The comparator run on this commit was still going when this was written.

Base `47cccc073789a9423bbabf03ba04e57ce823b5e7`. The searches, games, en
passant, two rights and row coordinates are by Codex (GPT-6). The rows
with one right and with none, in the last section, are by Claude
(Opus 5.6). Both were run by Victor Dercksen. The sections in between
were written as the work went on and keep their original wording.

### Independent backward search (G5)

    g++ -O3 -Wall -Wextra -std=c++17 -fopenmp research/few/four.cpp -o /tmp/four
    OMP_NUM_THREADS=4 /tmp/four 1

The two non-kings are ordered by coloured kind and, for identical men,
by square. The program visits both turns, every subset of rights supported
by the home pieces, and both possibilities for the target when applicable.
It tests the safety of the last mover. For a recorded target it forces
the double step. For a missing target it disallows a double step that
would have set one. The search can restore a captured man of any non-king
kind, undo promotion, restore an en passant victim and undo castling.
The argument gives the number of plies to undo. Depth zero tests only the
static conditions. Depth one leaves 1,027,146,262 of 1,035,488,528 four-man
positions, including 84,732 of 87,572 with a target. These are candidate
counts. A backward path of bounded length need not reach the opening.

The two-pawn construction reuses the 4,096-bit pair masks, king steps and
sweep from M2. It keeps both pawns fixed while moving the kings on squares
safe from both pawn attacks. The first build of the new module failed on
inequality directions and Boolean simplifications. After correction,
`lake build ChessBound.Few.Four.Pawns` passed. No K = 4 comparison yet.

### En passant subset (G1)

`Chess.Few.Four.ep_card` enumerates 84,732 reachable positions with at
most four men and an en passant target. The Lean build and axiom check
passed. The clean subset comparator accepted this theorem on the retry
in 23m33s on four cores, using the default kernel. The separate program
returned 84,732 as well. This does not settle M3.

    python3 research/few/ep.py
    git diff --exit-code -- ChessBound/Few/Four/
    lake build ChessBound.Few.Four.Partition
    printf 'import ChessBound.Few.Four.Partition\n#print axioms Chess.Few.Four.ep_card\n#print axioms Chess.Few.Four.assemble\n' | lake env lean --stdin
    research/few/check_ep.sh

Use the M1 offline launcher and TMPDIR on this host. The script exports
a challenge for the subset from the M3 base and checks the depth-one
program count. It is separate from the acceptance check for all positions.

* A recorded target forces two opposing pawns. The kings and those two
  pawns fill the board, leaving no rook and no rights. The target and turn
  recover the home square of the double step. The enemy king was safe
  from the home pawn before the move. After the move the mover's king
  is safe from the adjacent pawn. Both kings avoid the four squares used
  by the pawns. These tests reject 2,840 of the 87,572 static candidates.
* The input ep.txt stores 36 cooperative games. Its columns are mover
  (0 White, 1 Black), home pawn, adjacent pawn, mover's king, enemy king,
  turn, then moves encoded as in seeds.txt. I searched with
  research/v4/games/rules.py, favouring captures and the advance of the
  adjacent pawn while keeping the home pawn fixed. The generator replays
  all 4,313 plies with rules_own.py. The generated Game modules independently
  replay them using Low.play_next. No search randomness is needed to repeat
  the checks.
* Starting from one game in each of 28 layers and moving just the kings
  missed eight pairs. With White a2 and Black b4, Black's king on a1
  could not have walked there if White's king was on c1 or c2. The other
  six are reflections. For these eight entries I searched with the pawn
  one step further back, moved the kings and then advanced that pawn.
  The eight extra games are stored in full. Twelve rounds of the two
  king sweeps plus those entries cover the masks. Double.lean then plays
  the double step. Rows.lean proves disjointness and completeness.
* Regenerating during a build invalidated four running jobs. The generator
  now skips identical files. The stable build passed all 174 jobs including
  Partition.lean. Both axiom lists contain only propext, Classical.choice
  and Quot.sound. The partition uses C11 to add the en passant subset to
  the M2 count, supplied as a hypothesis. The subtotal is 3,980,206.
  The remaining hypothesis is exactly four men with no target. There is
  no assumption that optimal play would choose a particular move.

### Forward and backward comparison (G5)

    g++ -O3 -Wall -Wextra -std=c++17 -fopenmp research/few/four.cpp -o /tmp/four
    OMP_NUM_THREADS=4 /tmp/four 3 > /tmp/back3
    OMP_NUM_THREADS=4 python3 research/few/four.py 3 > /tmp/forward3
    python3 research/few/compare_four.py /tmp/back3 /tmp/forward3

An earlier search required every previous non-capture to follow a
position without a target. This was too strong. The target could have
expired unused. The correction left the depth-three results unchanged.
The three-ply search leaves 1,027,136,722 four-man candidates. Adding M2
gives a cumulative candidate of 1,031,032,196. The program finds
1,084,176 double checks among the four-man candidates. These are search
results only.

The first forward experiment uses one game for every unordered pair of
home pawns. I used rules.py, keeping both pawns fixed and favouring
captures. The file home.txt gives the two pawn squares, White and Black
king squares, turn and moves. The rules_own.py replay caught the two
kings listed in the wrong order for black pawn pairs. After correction,
all 120 games (14,913 plies) replayed. These seeds have no rights.
No Lean proof uses home.txt.

A layer fixes the two extras in increasing order of coloured kind and
square. A bit for each pair of kings and turn starts clear except for
the seeds. Close each changed layer under king steps. Propagate the
results by legal moves of either extra, including promotions. Stop at
the fixed point. This run omits captures, rights and moves which would
set a target. It visited layers 315,410 times. The forward and backward
passes share geometry and safety tests. No part calls Lean.

The comparison checks the standalone backward set against its union with
the forward set. Their totals agree for every row at depth three. Of
1,026,892,196 candidates without rights or a target, the search reached
1,022,940,944. Gaps in this experiment include 789,750 for each colour
with two friendly pawns, 796,300 for opposing pawns and 4 for opposing
knights. A forward miss cannot justify an exclusion.

### Restoring a fifth and sixth man (G5)

    OMP_NUM_THREADS=4 /tmp/four 5 > /tmp/back5
    diff /tmp/back3 /tmp/back5
    OMP_NUM_THREADS=4 python3 research/few/four.py 3 --pawn-gaps > /tmp/cap3 2> /tmp/gaps
    python3 research/few/compare_four.py /tmp/back3 /tmp/cap3
    python3 research/few/close_pawns.py /tmp/cap3 /tmp/gaps

The depth-five results agree row by row with depth three. Only the depth
in the footer differs. I repeated both searches after correcting the
unused-target test. Agreement at two depths cannot rule out a longer
obstruction.

For each pair of home pawns, keep a spare knight that one of the pawns
can capture. Opposing pawns have two choices of knight colour. I used the
same cooperative generator as for home.txt, preserving one starting knight
and allowing it to move. The 184 games in knights.txt have the same format
with the knight colour and square inserted after the turn. The independent
replay checked all 22,820 plies. The forward search processes one game at a
time. It moves the kings and knight and pushes the pawns by single steps.
A pawn capture of the knight transfers its king pairs to the four-man
search. No king capture of the knight is used.

The union again agreed with every backward row. This raised the forward
count to 1,025,343,164 without rights or a target. The gaps with two pawns
fell to 50 White pairs, 50 Black pairs and 52 opposite pairs. For example,
with White Ka3, pawns a4 and b2, Black Kb5 and Black to play, the last
move needs a capture from b3. The b2 pawn cannot have supplied that pawn.
A second restored knight can account for its earlier arrival on the b-file.

For each of the 152 gaps, I undid king, knight and pawn moves, restoring
knights on diagonal pawn captures. A best-first search preferred pawns near
home and stopped with both home and both kings safe. Eighteen home
configurations of pawn files and knight colours sufficed. Cooperative
openings to those configurations were joined to the backward paths by
moving just the kings and knights, preferring smaller sums of ordinary
king and knight graph distances. The complete paths are in pawn_paths.txt.
Each line starts with pawn colour, square, second pawn colour, square,
White king, Black king and turn. The remaining fields are the moves.

The checker replayed 22,290 plies using rules_own.py and compared all
seven key fields with the exact gap list. It found one game per gap.
The two-pawn rows without a target thus agree in both directions in the
program at **29,605,556** (G5). This has no Lean certificate yet. The other
material rows without rights still have 1,548,880 unresolved candidates.
There are also 159,716 candidates with one right and 78 with two rights.
The forward test does not yet cover rights.

The first subset comparison built all 168 jobs and the independent count
matched, but the comparator rejected the statement. I had used the defined
name men in the theorem where the exported challenge uses allSq.countP.
The generator now emits the exact expression from the challenge.

### Castling rights (G5)

    python3 research/few/rights.py
    grep -E '^(sum [12]|Rr 2) ' /tmp/back3

There are 159,716 candidates with one right and 78 with two. The
forward program found paths to all 159,794. With two opposite rights
the home pairs occupy all four squares and no man can have moved last.
The eight static cases of that kind all failed the backward test. The
remaining two-right cases have both rooks of the same colour. There
cannot be three rights with four men.

I kept a home pair fixed and moved the other king, an extra pawn (with
promotions) or second fixed rook, and a friendly knight. The search
uses a separate visited array for each set of surviving rights. Losing
the knight to the other king or the extra man enters the four-man set.
This first pass missed 790 candidates. For a pawn belonging to the side
with a right, I also kept an opposing knight. Starting with that knight
alone failed, since the right holder would have no tempo while the pawn
remained at home. The six-man starts keep the friendly knight until the
opposing king or knight takes it. The home pawn can then move, including
a later capture of the opposing knight.

This left 22 candidates. In 14 a bishop stands between a rook with a
right and the opposing king on the same file. A pawn shielding the king
can advance on the file before the bishop takes it. In the other eight
an extra home-side rook supplies the victim on a corner. I searched
from cooperative games with these pieces, preferring small distances to
the desired squares. For two bishop cases the search limit was reached.
I reflected the ranks and exchanged colours in two other games,
replacing the first three plies with six. The new opening repeats a
knight move and splits a bishop move, compensating for White moving
first. The replay checks each complete game without a symmetry assumption.

The openings came from rules.py with the required home pieces fixed,
the spare pieces preserved, and captures preferred. The first six fields
of rights.txt are right holder, rook square, pawn or second rook square,
other king, friendly knight and turn. In rights_six.txt the first knight
belongs to the opponent and the friendly knight follows the turn.
The first five fields of rights_paths.txt are right holder, rook square,
extra man, other king and turn. The extra man is 64 times its zero-based
index in PNBRQpnbrq plus its square. Remaining columns are the moves.
The rules_own.py replays cover 7,837 plies in 66 five-man starts, 3,839
in 32 six-man starts and 1,977 in the last 22 games. The program checks
the last 22 against the precise keys left by the graph. No castling
count from this program has been checked in Lean.


### Kernel checks and sealed corners

    lake build ChessBound.Few
    printf 'import ChessBound.Few\n#print axioms Chess.Few.Four.ep_card\n#print axioms Chess.reachable_men_ep_subtotal\n#print axioms Chess.reachable_four_of_remainder\n#print axioms Chess.Few.Four.corners\n' | lake env lean --stdin
    python3 tools/reach.py | wc -l

The clean subset comparison above used tree
`7e7d46d150bfabd94ca993c84ace452bc580c36d`. Regenerating the 36 games
and the en passant rows gave no differences. The integrated build passed
320 jobs with the corner lemma. The four axiom checks reported only
propext, Classical.choice and Quot.sound. The original 580 skipped files
remain. The 3,980,206 subtotal now uses the actual M2 theorem. The
no-target premise in reachable_four_of_remainder is still open.

`Chess.Few.Four.corners` (G1, Lean build) excludes a friendly bishop
on a1 with a pawn on b2, h1 with g2 and the two Black reflections.
The pawn was there before every move of the game. Promotion cannot put a
bishop on its own back rank. Even on a board cleared of every other
obstacle the bishop cannot slide into the corner. Induction from the
initial board proves the exclusion for any number of men. A bounded
backward test can miss this because the kings can walk in cycles.

### Corrected search and the last 1,417 paths (G5)

To reproduce the earlier unfiltered search use commit 9604a27 without
the experimental promotion option. The current program applies the
corner rule on every backward ply, including restored positions. Depth
zero still counts all static boards. In the old depth-three table 26,164
boards already violated the rule at the root. A further 1,712 required
a predecessor violating it. The only changed rows are White and Black
pawn with a friendly bishop. The new standalone totals agree at depths
three and five, giving **1,031,004,320** including M2 (G5).

    g++ -O3 -Wall -Wextra -std=c++17 -fopenmp research/few/four.cpp -o /tmp/four
    export OMP_NUM_THREADS=4
    /tmp/four 3 > /tmp/back3
    /tmp/four 5 > /tmp/back5
    diff /tmp/back3 /tmp/back5
    python3 research/few/four.py 3 --promote > /tmp/paths 2> /tmp/missing
    python3 research/few/reconcile.py /tmp/back3 /tmp/paths /tmp/missing
    python3 research/few/rights.py

The spare knight can now survive one or two promotions. The first test
disagreed with the standalone backward search. When a slider took the
knight, its ray was tested against the other extra man but a king
between the two squares did not stop it. The corrected transfer masks
both kings off that segment. Each stage now takes one seed per pair
of destination and stationary squares. The forward union and backward
counts agreed before adding the corner exclusions. Of the 29,293 gaps
then left, 27,876 failed the corrected backward test. The 152 pawn games
and another 1,265 games replayed to precisely the residual 1,417 keys.
The full rerun with the exclusions agreed in all 55 material rows.
On four threads the depth-three search took 1m37s, depth five took
2m55s and the promotion search took 2m59s. Only the depth in the two
backward footers differed. The corrected promotion search reached
1,026,862,903 directly. The additional games brought the count to
1,026,864,320 without rights or target. Running rights.py again gave
159,794. Adding 84,732 targets and M2 gives 1,031,004,320 (G5).
The two searches share move geometry. This agreement cannot stand in
for Lean proofs of necessity, reachability and the size of the rows.

I undid moves, including captures, until both kings were safe and the
pawns were home. Where two bishops used the same square colour I undid a
promotion. I generated openings with that material using rules.py, then
joined them to the backward paths by favouring moves that shortened the
distance to those openings. Four cases needed a knight underpromotion
and seven men in the search. For 40 other cases I traced the predecessors
in the rights graph, then castled. All games are supplied, so these search
choices need not be reproduced. The 209 lines of starts.txt store shared
prefixes. In finish.txt the first seven integers are coloured kind,
square, coloured kind, square, White king, Black king, turn. Kinds use the
zero-based order PNBRQpnbrq. Then come a zero-based prefix index and the
remaining moves. A move is 64 times source plus destination, plus 4096
times the promotion index (N=1 through Q=4). The 1,265 paths expand to
168,308 plies. The replay uses rules_own.py and checks all position fields.

The Lean build also passed 322 jobs with Chess.Few.Four.oneSide (G1).
Its axiom check reported only the permitted three. When each side has
a right, the two home pairs are occupied. The last destination is
occupied too, and all four home squares were untouched. This contradicts
the four-man limit. This lemma alone does not count the castling rows.

### Two castling rights (G1, Lean build)

    python3 research/few/wings.py
    git diff --exit-code -- ChessBound/Few/Four/
    lake build ChessBound.Few
    printf 'import ChessBound.Few\n#print axioms Chess.Few.Four.Wings.card\n#print axioms Chess.reachable_four_by_rights\n' | lake env lean --stdin
    research/few/check_ep.sh --wings

At most four men and at least two rights give 78 reachable positions
in Chess.Few.Four.Wings.card. The build passed 334 jobs including the
integration. Both axiom lists contain only the permitted three. The
clean comparison of this row passed in 7m30s on four cores with the
default kernel. The exported challenge spells out both countP and the
sum of the four castling bits. The depth-one, depth-three and depth-five
programs all gave 78. The latter two found 39 for each colour.

The two rights must belong to one side by oneSide. Both home rooks and
the home king are untouched by the last move. The other king must have
moved, since those four pieces exhaust the board and the destination
is occupied. Its square and the owner of the rights determine the whole
position, including the turn. Testing that king's safety leaves 39
squares per colour. For reachability I used the two double-rook games
from rights.txt (217 plies), then searched breadth first moving the
spare knight and the opposing king until the king took the knight.
The 78 continuations in wings.txt contain 548 more plies. Each line
gives the owner, final opposing king square and moves. Both rules_own.py
and the Lean kernel replay these games. The generator checks the input
games and writes Wings0.lean and Wings1.lean.

The older K = 3 theorem remains unchanged. Chess.reachable_four_by_rights
now adds M2, en passant and two rights (3,980,284 in total) to exactly two
remaining hypotheses. Each asks for a bijection on four men without a
target. The program suggests 159,716 for one right and 1,026,864,320 for
zero rights. Neither bijection has been constructed in Lean. The full
K = 4 comparator has not been run.


### Coordinates for the remaining rows

    lake build ChessBound.Few
    printf 'import ChessBound.Few\n#print axioms Chess.Few.Four.Layout.countRows\n#print axioms Chess.Few.Four.Single.mobile\n#print axioms Chess.Few.Four.Single.fixed\n' | lake env lean --stdin
    python3 tools/reach.py | wc -l
    g++ -O3 -Wall -Wextra -std=c++17 -fopenmp research/few/four.cpp -o /tmp/four
    export OMP_NUM_THREADS=4
    /tmp/four 3 > /tmp/back3
    /tmp/four --layouts 1 | python3 research/few/layouts.py /tmp/back3 1
    /tmp/four --layouts 0 | python3 research/few/layouts.py /tmp/back3 0

The kernel now gives a way to count the remaining rows by masks (G1,
conditional). Layout.recover removes the kings and sorts the two other
pieces by square. Layout.unique reads back the turn, rights, both kings
and both non-kings. Layout.countRows takes a distinct list of row labels,
one king mask per label and an exact membership theorem, including
completeness for omitted labels. It converts a sum of mask populations
into the required bijection. It does not evaluate any particular list
or assume that backward candidates are reachable.

For one right, Single.fixed fixes one king coordinate. If the right
holder just moved, its king and rook could not have moved. The arrival
must therefore be the other non-king, it belongs to the holder and it
cannot be a pawn on its initial rank. This leaves 592 possible labels
per right when the holder is to move (62 squares times eight non-pawn
choices plus 48 times two pawn choices). In the other direction there
are 288 (62 times four plus 40). The program finds all 3,520 labels
nonempty, with 159,716 candidates in total (G5).

The layout mode enumerates by square first. It shares the backward
predicate with four.cpp. A line gives turn, four-bit rights mask, the
two squares, the two coloured kinds in PNBRQpnbrq order, then 64 words
from least to most significant. Word y has bit x for the moving king
on x and the previous mover's king on y, matching Three.ix. The stream
checker tests strict label order, overlaps, the held king and rook,
the last mover's colour restriction, and all material subtotals. Pipe
the large zero-right output directly to the checker.

The zero-right stream had 363,832 distinct rows and 1,026,864,320
candidate king pairs (G5). Both streams agreed with every material
subtotal. The first zero-right pipe started before layouts.py was
available. The complete rerun took 2m17s. The one-right output was
byte-identical with and without parallel emission. As negative tests,
duplicating a row, deleting one or overlapping the kings failed the
layout check. An illegal extra ply and a changed turn failed the
continuation replay.

The integrated Lean build passed 338 jobs. The three axiom checks
above reported only propext, Classical.choice and Quot.sound. There
are still 580 skipped files, none in Few. The next missing step is the
membership equivalence in Layout.countRows. For the single-right case,
use Single.fixed to store just the opposing king's 64 bits per label.
The search needs only one backward ply on that row. Its forward proof
must also handle the temporary five- and six-man positions. A raw mask
or a sum of its bits gives neither implication of the equivalence.

### Every row in Lean (G1)

Work by Claude (Opus 5.6), continuing from 614cbe6, run by Victor
Dercksen. All four remaining counts are now theorems. The rows use the
plan of M2, with masks over the 4,096 king pairs (bit 64b + w for White
king w and Black king b). A row is a list of the other men and a turn.

* *Reachable.* A certificate builds a mask from games and from rows that
  are already settled, by king steps, a move of a man, a capture or a
  promotion, and joins them (`Grid/Source.lean`). `Src` describes the
  steps and the kernel evaluates them on whole masks. The roots are 2,303
  positions after Codex's games, 80,953 plies after sharing prefixes.
  `Grid/Play.lean` replays a ply in 25 to 35 ms.
* *Not reachable.* `Grid/Prev.lean` lists everything the last move can have
  been, for any reachable four-man position without a target. `Quiet`
  tests all of these on masks, including captured men, promotions,
  castling, en passant, standing checks and corners sealed by pawns.
  `Dead` goes further back for the 9,546 single positions left over.
* *Complete.* `counts` accepts a row only if every one of the 4,096 pairs
  is either in the reachable mask or refuted. It adds the set bits.
  `Grid/Enum.lean` proves that the rows of the 55 pairs of men list every
  position once. `Men.lean` adds the totals and `Few.lean` joins them to
  M2, en passant and two rights.

The Lean build gives these totals.

| Rights, no target | Rows | Positions |
|---|---:|---:|
| None | 181,920 | 1,026,864,320 |
| White short, Black short | 600 each | 40,331 each |
| White long, Black long | 600 each | 39,527 each |

With 3,895,474 from M2, 84,732 with a target and 78 with two rights this
gives **1,031,004,320**. Codex's forward and backward programs had found
the same totals, and both figures 1,026,864,320 and 159,716, before any of
these rows existed. The Lean files and the C++ planner were written by a
different agent, but the planner starts from Codex's games and shares the
idea of masks. `four.cpp` and `four.py` share no code with the Lean files.

The certificates come from a planner in C++ (`grid/`). `closure.cpp`
settles rows with three men besides the kings by quiet moves from games,
`plan.cpp` picks a source for each row, and `right.cpp` does the same for
one right, where the king and rook stay at home. There a row is moved on
by shuffling the other man, and the rest by a breadth-first search with
up to six men. Nothing in these programs is trusted. An error would make a
module fail.

    python3 research/few/grid.py /tmp/rows
    git diff --exit-code -- ChessBound/Few/Four/
    lake build ChessBound.Few
    printf 'import ChessBound.Few\n#print axioms Chess.reachable_men_card\n' | lake env lean --stdin
    python3 tools/reach.py | wc -l
    research/few/check.sh

The Lean build passed all 2,764 jobs. The 1,193 generated modules took
2h06m on four cores of a cloud machine with 16 GB, and no module used
more than 3.3 GB. They hold 78 MB of text. The axiom printout for
`Chess.reachable_men_card` lists only propext, Classical.choice and
Quot.sound. The import audit still lists 580 skipped files, none in Few.
Planning takes about 10 minutes and writing the modules 15 seconds.

I ran Codex's programs again after the build. `four.cpp` at depth three
gave 1,031,004,320 in 60 s, `four.py` and `reconcile.py` reached all
1,026,864,320 positions without rights, and `rights.py` gave 40,331 and
39,527 for each colour. All agree with the Lean totals.

`check.sh` exports the challenge from main, builds the solution and hands
both to the comparator. The comparator replays every declaration in one
thread, so expect five to seven hours besides the build. The full library
build and the paranoid kernels were not run. In the full build of the
workflow, which uses three threads, these modules add close to three
hours, and its limit is 355 minutes.

### What went wrong on the way

* Replaying each game as in M2 took 70 ms a ply. `Play.lean` forces every
  numeral and works on the position code.
* Single modules first needed up to 6.2 GB, above the limit of 4.4 GB, and
  one build ran out of memory. The kernel keeps what it has computed until
  a declaration ends, so the rows are now split into smaller theorems by
  estimated cost.
* Lean rejected four rows with a bishop shut in behind its own unmoved
  pawn. The planner had written an empty certificate for them. No other
  row used them. The planner now skips them and the totals stayed the same.
* Ruling out one position with a queen took up to 3 s. Most origins of the
  last move fall at once, since a man that did not move had already given
  check. Testing that first made this about ten times faster.
* Long hexadecimal literals were slow to elaborate. Masks of settled rows
  are now built from pieces of 4,096 bits.
* A first claim about base rows was false when the last mover still had a
  right, since a king with a right has not stepped. Claims now carry the
  rights.
* With one right, quiet moves from the games did not reach all rows. The
  planner also needed two-step sources, promotions with check and a
  shuffle of the spare man to change the turn.
* The planner gives a different but equally valid choice when the games
  are read in another order. `grid.py` fixes the order.
