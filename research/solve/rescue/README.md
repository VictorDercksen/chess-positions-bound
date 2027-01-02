# Rescue of the solving work, 2 January 2027

Everything from the solving chat that was not on GitHub. The runs stopped on 29 December 2026 at 07:55 SAST, when the machine was paused. Nothing is running now. Nothing here changes a Lean file. The initial position of chess is not solved.

Grades follow `AGENTS.md`: G2 is the checker proved correct in Lean and run as a compiled program, G3 a separate checking program.

## State

### 8x8: share of random legal positions with a proved winner

| Part | Positions | State |
|---|---|---|
| First pass (`research/solve/census/sample10000.txt.xz`) | 5,669 solved of 10,000 | complete, on `main`, G2 |
| New: `8x8/results/solved_454.txt.xz` | 454 more | accepted by `solvecheck` with 0 rejected, G2 |
| Total | 6,123 of 10,000 (61.2%) | raw share, no new weighted estimate |
| Second pass, list `g2.in` | 765 of 3,271 tried, 310 solved | unfinished; 2,506 not tried (`inputs/g2_not_tried.txt.xz`) |

`g2.in` is sorted by engine score, clearest wins first. The success rate so far (310 of 765) is therefore not an estimate for the rest. 916 undecided positions with an engine score under 3 pawns are in neither list.

### 5x5 (Gardner): branches where one side is shown not to lose

| Side | Verified with `check2` (G3) | Not verified |
|---|---|---|
| White, after 1.a3 | Nc3 (on `main`), Nxa3, d3, e3 | bxa3, b3, c3 |
| Black, after | 1.Na3, 1.Nc3, 1.b3 | 1.a3, 1.c3, 1.d3, 1.e3 |

- 1.a3 bxa3: the search called the root settled once, but the repair step did not finish, so there is no certificate. Two positions below it are verified (`white_leaf1`, `white_leaf3`).
- Black 1.a3 and 1.c3: open after one round (work 6.7 and 7.0 million).
- Black 1.e3: stopped by a division by zero in `solve19`, fixed in `solve20`, not run again.
- Black 1.d3: started, then stopped after a few minutes. No useful state of its own.
- White b3 and c3: not run as separate branches.
- Nearly all positions the search found lost under 1.a3 bxa3 have 6 or 7 men. The next step was therefore complete tables for king and two men against king and two men (`mk6.cpp`).
- Those tables: 32 of 120 classes built (classes 0 to 31). `ver6` found no error in class 0 (every 7th entry) and class 9 (every 37th entry). The other classes are unchecked. The solver and `check2` do not use these tables yet; that code is not written.

## Folders

- `8x8/programs`: `gp4.cpp` is the current prover. `gp2` and `gp3` are earlier steps, made by `mk2.py` to `mk4.py`. `sfx.py` gives engine scores.
- `8x8/results`: `g2_unfinished` holds all 765 rows, solved or not. `solved_454` holds only the solved ones, with their certificates. `8x8/bench`: the small comparison runs.
- `5x5/programs`: `solve21.cpp` is the latest solver, `check2.cpp` the checker, `mk5.cpp` and `mk6.cpp` the table builders, `ckpt.cpp` the checkpoint packer.
- `5x5/certificates`: the verified sets. `5x5/logs`: logs of every branch.
- `5x5/checkpoints`: every position either side's runs had ever settled, merged without repeats: 68,338,222 for White, 76,335,510 for Black. These are search hints, not proofs. `adv_*.bin` are saved engine answers.
- `5x5/tables`: `tb.bin` (up to 4 men) and checksums of all tables.
- `early`: first trials from 27 December (boxes, census, class samples).
- `paper_sources`: number checks and data of the paper in `paper/values`.

## Resume

Scripts contain paths under `/home/claude`; adapt them. Engines: Stockfish 18 for 8x8, Fairy-Stockfish commit 9d543b4 for 5x5.

Check the new 8x8 certificates:

    lake build solvecheck
    xz -dc research/solve/rescue/8x8/results/solved_454.txt.xz | .lake/build/bin/solvecheck -q

Continue the 8x8 run. The path of Stockfish is in `ostart()`. Arguments: seconds for each position, smallest number of engine nodes:

    g++ -O3 -march=native -std=c++17 gp4.cpp -o gp4
    xz -dc g2_not_tried.txt.xz | BF=6 EF=3 MPV=1 SIMT=0 QF=30 QM=3000 ./gp4 20 1000 > g3

It took about 13 seconds a position with two other runs on two cores, so the rest needs about 9 hours.

Continue the 5x5 search, in one working folder with the programs:

    xz -dk tb.bin.xz                                   # tables up to 4 men
    g++ -O3 -march=native -std=c++17 mk5.cpp -o mk5; mkdir -p t5; ./mk5 0 & ./mk5 1 & wait   # 5-men tables
    g++ -O3 -march=native -std=c++17 mk6.cpp -o mk6; ./mk6          # 6-men tables, 120 classes, about 4.3 GB
    sha256sum -c --ignore-missing SHA256SUMS           # tables/SHA256SUMS, covers tb.bin, t5 and t6/0 to t6/31
    cat white.ckp.xz.part* | xz -d > white.ckp; ./ckpt unpack white.ckp white.bin
    ./ex21.sh w w_bxa3 "rnbqk/p1ppp/p4/1PPPP/RNBQK w" white.bin     # solve21 must be built; engine path in ostart()

Before the last line, it is better to first let `solve21` and `check2` read the 6-men tables. `ex21.sh` runs `check2` at the end. Only `VERIFIED` counts; "settled" in a log does not.

Check a verified 5x5 set:

    xz -dc black_1b3.txt.xz > s.txt; ./check2 set b tb.bin t5 s.txt "FEN"     # the FENs are below; the saved output is `<name>.check.txt`

| File | FEN |
|---|---|
| `black_1Na3` | `kqbnr/ppppp/4N/PPPPP/KQB1R b` |
| `black_1Nc3` | `kqbnr/ppppp/2N2/PPPPP/KQB1R b` |
| `black_1b3` | `kqbnr/ppppp/3P1/PPP1P/KQBNR b` |
| `white_1a3-Nxa3` | `kqb1r/ppppp/4n/PPPP1/KQBNR w` |
| `white_1a3-d3` | `rnbqk/ppp1p/P2p1/1PPPP/RNBQK w` |
| `white_1a3-e3` | `kqbnr/1pppp/p3P/PPPP1/KQBNR w` |
| `white_leaf1_under_1a3-bxa3` | `rnb1k/p3p/P1Pp1/5/RNB1K w` |
| `white_leaf3_under_1a3-bxa3` | `rnb1k/p3p/P1N2/2Pq1/R1B1K w` |

## Not in this folder

- The 5-men and 6-men tables (350 MB and 1.4 GB): the programs above rebuild them; checksums are included.
- Three samples of class V0 (438 MB). `sampv0.cpp` on `main` gives the first two exactly with `1500000 1` and `1500000 2`; the third is the rows of both whose last field is 1.
- Solver state after the last save: a few minutes of 1.a3 bxa3 and Black 1.d3, one 8x8 position, one table class. This is lost.
- Working notes and the briefing files for the paper, which are private.
