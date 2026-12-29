# Second count of the knight-mate positions in V0 (`S4-1`)

## Definition of the counted set

A position (`ChessBound/Rules.lean`) consists of a board placement, the side to move, castling rights and an en passant target. Squares are indexed `8 * rank + file` (`a1 = 0`, `h1 = 7`, `a8 = 56`, `h8 = 63`). A square is dark when `(file + rank) % 2 = 0` (`a1` is dark) and light otherwise.

The counted set (White to move) consists of all positions that satisfy the three parts below.

### 1. Metadata and Class F material (`research/lower/REPORT.md` §1)

- White is to move, no castling right is set, and there is no en passant target.
- Exactly 28 men stand on the board (36 empty squares), and there are no pawns.
- White has `nw` men (`12 <= nw <= 16`, including White's king) and Black has `28 - nw` men (including Black's king).
- White's king stands on `a1`, Black's king stands on `a8`, and no other king appears on the board.
- Each side has at least 1 queen, at least 2 rooks, at least 2 knights, at least 1 bishop on a dark square and at least 1 bishop on a light square.
- Across both sides together, at most 4 bishops stand on dark squares and at most 4 bishops stand on light squares.

### 2. V0 enclosure, tempo men and window (`research/lower/REPORT.md` §1, `research/check_lower/REPORT.md`, `research/solve/REPORT.md`)

- **Enclosed kings:** `b1` and `a2` hold a man from `{Q, R, B, N, b, n}`; `b2` holds a man from `{Q, R, B, N, r, n}`; `b8` and `a7` hold a man from `{q, r, b, n, B, N}`; `b7` holds a man from `{q, r, b, n, R, N}`. No Black knight stands on `b3` or `c2`, and no White knight stands on `b6` or `c7`. Consequently neither king is attacked.
- **White tempo man:** `(b1 in {Q, R} and c1 empty)` or `(a2 in {Q, R} and a3 empty)` or `(b2 in {Q, B} and c3 empty)`.
- **Black tempo man:** `(b8 in {q, r} and c8 empty)` or `(a7 in {q, r} and a6 empty)` or `(b7 in {q, b} and c6 empty)`.
- **Sparse window:** `research/solve/REPORT.md` specifies *"and the V0 condition on the window f1-h4"*: the 12-square rectangle `f1-h4` (`file in 5..7`, `rank in 0..3`, 6 dark and 6 light squares) holds at most 5 men in total, at most 3 dark-squared bishops and at most 3 light-squared bishops. (The proof of Theorem V0 in `research/lower/REPORT.md`, confirmed with proof-text repairs in `research/check_lower/REPORT.md` that do not change `V0`, allows **either** `f1-h4` **or** `f5-h8` to satisfy this bound; `--two-windows` counts that full `V0` superset.)

### 3. The 928 pairwise-disjoint boxes (`research/solve/boxes.py`)

Every non-king square is restricted to a subset of `{., N, B, R, Q, n, b, r, q}`:

- **Common V0 mask:** `b1, a2 in {N, B, R, Q, n, b}`, `b2 in {N, B, R, Q, n, r}`, `b3 != n`, `c2 != n`.
- **Ray helper `rays(sqs, bad, closed)`:** partitions a ray `sqs = [s_0, ..., s_{m-1}]` by the position `k` of the first man along the ray (`s_0, ..., s_{k-1}` empty, `s_k` non-empty and not in `bad`), plus the all-empty option `{s_0, ..., s_{m-1} empty}` when `closed` is false.
- **Family A — mate by a White knight on `c7` (280 boxes):**
  - Base: `b8 in {r, n}`, `a7 in {q, r, b, n}`, `b7 in {b, n}`, `c7 in {., q, r, b, n}`, `c8 not in {q, r}`, `d8 not in {q, b}`, `b6 != N`, and `s != n` for every `s in SA = [a6, e8, e6, d5, b5]`.
  - Mating knight source `src in 0..4`: `SA[0..src-1]` hold neither `N` nor `n`, and `SA[src] = N` (5 choices).
  - Unpinned / non-capturing rays against `c7`:
    - `c in rays([c6, c5, c4, c3, c2, c1], "qr", closed=false)` (7 choices),
    - `r in rays([d7, e7], "qr", closed=true)` (2 choices),
    - `d in rays([d6, e5], "qb", closed=true)` (2 choices),
    - `e`: either `b6` is non-empty and not in `{q, b}`, or `b6` is empty and `a5 not in {q, b}` (2 choices).
  - All `5 * 7 * 2 * 2 * 2 = 280` intersections are non-empty.
- **Family B — mate by a White knight on `b6` (648 boxes):**
  - Base: `a7 in {r, n}`, `b7 in {b, n}`, `b6 in {., q, r, b, n}`, `c7 != N`, `a5 not in {q, b}`, `a6 not in {q, r}`, and `s != n` for every `s in SB = [a4, c4, d5, d7, c8]`.
  - Disjointness split on `b8`: either `b8 in {q, b}`, or `b8 in {r, n}` together with `s != N` for every `s in SA` (so no Family B box overlaps any Family A box).
  - Mating knight source `src in 0..4`: `SB[0..src-1]` hold neither `N` nor `n`, and `SB[src] = N`.
  - Unpinned / non-capturing rays against `b6`:
    - `f`: either `rays([b5, b4, b3], "qr", closed=true)` (3 choices) or `b5, b4, b3` all empty with `b2 in {N, B, R, Q, n}` (4 choices total),
    - `r in rays([c6, d6, e6], "qr", closed=true)` (3 choices),
    - `d in rays([c5, d4, e3], "qb", closed=true)` (3 choices),
    - `e`: either `c7` is non-empty and not in `{q, b}`, or `c7` is empty and `d8 not in {q, b}` (2 choices).
  - Keeping intersections where every square mask is non-empty leaves `648` boxes (`928` boxes in total).

With the rank-flipped, colour-swapped mirror image (Black to move, mating White's enclosed king on `c2` or `b3`), there are `1,856` pairwise-disjoint boxes and the total count doubles.

## Check command

Run from the root of the repository:

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Werror research/solve_second/knight/knight_count.cpp -o /tmp/knight_count && /tmp/knight_count --self-test && rm -f /tmp/knight_count
```

`knight_count.cpp` uses exact 256-bit unsigned integers (`UInt256`, four 64-bit limbs with overflow checks). `research/solve/count.cpp` was not read or reused. `--stdin` also accepts box lines directly from `python3 research/solve/boxes.py` and gives the identical output.

## Results

All counts below have evidence grade **G4** (paper reachability proof of `V0` with independent second exact count; winner of the boxes proved in Lean in `Chess.Box.enclosedW_sound` / `Chess.Box.enclosedB_sound`).

| Set | Mate on `c7` (280 boxes) | Mate on `b6` (648 boxes) | Total with mirror image (1,856 boxes) | Command |
|---|---|---|---|---|
| `V0` with `f1-h4` sparse (`research/solve/REPORT.md`) | `1218414680037683203311608533020807` | `1490360281919209666846206936016838` | `5417549923913785740315630938075290` | `/tmp/knight_count` |
| Full `V0` (`f1-h4` or `f5-h8` sparse, `research/lower/REPORT.md`) | `1467214347275483254016199099205862` | `1816429069421397395653538838034760` | `6567286833393761299339475874481244` | `/tmp/knight_count --two-windows` |

Both `f1-h4` counts agree to all 34 digits with the first program's numbers in `work/S4-1.md`. `--self-test` also verifies `UInt256` arithmetic, exhaustive miniature brute-force agreement (both 1-window and 2-window), pairwise disjointness of all 928 boxes, exact agreement of minimized-DAG evaluation with per-box dynamic programming, and `|V0| = 1533754377168372960248069446605339072` (`research/lower/REPORT.md`).
