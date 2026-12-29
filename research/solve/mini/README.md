# 5x5 chess (Gardner minichess): towards a checkable draw certificate

**Not finished. The value of the start position is not proved here.** Seven opening branches are complete: four of the seven replies to 1.a3 for White, three of the seven first moves for Black.

The value (draw) was published by Mhalla and Prost in 2013 (arXiv 1307.7118). That proof rests partly on engine output and on judging final positions by eye. The aim here is a complete certificate that a separate program checks.

Rules: ordinary chess on 5x5, no double pawn step, no castling, no en passant. Infinite play is a draw.
Move counts from the start position (7, 53, 506, 4775, 52512) agree with the library pyffish.

## What is checked
| Claim | Certificate | Checks |
|---|---|---|
| After 1.a3 Nc3 White never loses | `data/a3-Nc3.txt.gz`, 164792 positions with White to move, each with one move | `check.cpp`: all positions and all 224082 replies. `ffcheck.py` with pyffish: 20000 random positions of the set |
| After 1.a3 Nxa3 White never loses | 635978 positions | `check.cpp`: all positions, 991625 replies; pyffish sample of 20000 |
| After 1.a3 d3 White never loses | 958294 positions | `check.cpp`: all positions, 1488683 replies; pyffish sample of 20000 |
| After 1.a3 e3 White never loses | 674852 positions | `check.cpp`: all positions, 1052355 replies; pyffish sample of 20000 |
| After 1.Na3 Black never loses | 765772 positions | `check.cpp`: all positions, 1113337 replies; pyffish sample of 20000 |
| After 1.Nc3 Black never loses | 994736 positions | `check.cpp`: all positions, 1538936 replies |
| After 1.b3 Black never loses | 2614991 positions | `check.cpp`: all positions, 3989607 replies; pyffish sample of 20000 |
| The table positions (at most 5 men) that are safe for one side form a closed set | tables rebuilt with the programs below | `check.cpp tables w`: 713641360 positions, 0 failures. `check.cpp tables b`: 204839110 positions, 0 failures. Both runs are needed for either side, because the 5-men files give White the extra man and the other case is read by turning the board |

These are program checks, not Lean proofs. In the knight branches a knight is given up at once, so they are easy ones.
The larger files (20 to 84 MB) are not in the repository yet. SHA-256: 1.a3 d3 `ea0cbad3d8f8897b7f82dd1fc52f981042151b54014caa6575880f0e914f37ea`, 1.a3 e3 `a5bd3c3c4aa40b9db7fbd17da0f856ae5970e844d839cdbfac63af47c24086f6`, 1.a3 Nxa3 `6a779181c1d07a44a6eb19b5ce293352a4addfa0299eadf0cb5796b901480f9f`, 1.Na3 `44ad6352e4d20f6535daf75dddb5e6e4f3ffe5ce4e2982c12ed8f659dbb39955`, 1.Nc3 `3ce6b624664775313cbe2e0e363aaa61b09bb1123c144520c65fa7486e2a11ef`, 1.b3 `3154ba4e741879c23430c94f8f966d3c2a64401565fa59afbbcfbc0014b2ea7c`.

## Form of a certificate
A set of positions with side S to move, each with one move. After that move every reply leads back into the set, or to a table position S does not lose, or to a bare enemy king. S is never mated in the set, so S never loses. One certificate for each side, from the start position, together prove a draw. Positions are stored up to left-right reflection.
Line: position, side to move, from, to, promotion (0 none, 1 N, 2 B, 3 R, 4 Q); squares 0 = a1, 1 = b1, 5 = a2.

## Run
    g++ -O3 -march=native -std=c++17 mktb.cpp -o mktb && ./mktb               # at most 4 men, 43 MB
    g++ -O3 -march=native -std=c++17 mk5.cpp -o mk5 && (./mk5 0 & ./mk5 1)     # 3 men against 2, 366 MB, about 10 minutes
    g++ -O3 -march=native -std=c++17 solve5.cpp -o solve5 -lpthread
    AX=2 FOC=400000 OM=15 OT=80 LA=200 ./solve5 w 4 250 1000000 out.txt checkpoint.bin "rnbqk/ppppp/P4/1PPPP/RNBQK b"   # OM=99 without Fairy-Stockfish
    g++ -O3 -march=native -std=c++17 check.cpp -o check                       # shares no code with the search
    ./check tables w tb.bin t5 && ./check tables b tb.bin t5
    ./check set w tb.bin t5 out.txt "r1bqk/ppppp/P1n2/1PPPP/RNBQK w"

`TRUST=1` replays the moves of a checkpoint without searching.

## What made the search work
1. Positions are assumed safe until refuted, so repetitions need no special care. Giving up too early can only make the search fail. The checker does not rely on this.
2. The search treats positions already in the set as goals, so a line ends as soon as it can be forced back into the set.
3. Tables for 5 men: before that, 92% of the set had 5 or 6 men.
4. Every choice gets a bounded amount of work, and the reply that is worst for S is tried first. Before that, only 1.6% of the explored positions were still in use.
5. For positions with many men the search may ask Fairy-Stockfish for advice (`OM`, `OT`; the path is set in the source). It gives 0.00 for the start position at depth 47. This is advice only and not part of any proof.
6. A cost model fitted to the work (engine calls) of 64071 settled positions: each enemy knight, bishop, rook or queen multiplies the work by 1.6 to 2.0, each enemy pawn by 1.2. It explains only about 24% of the variance. Preferring exchanges saved about a quarter of the work on a test batch of 16 positions.

7. A shallow search is better: depth 4 instead of 6 finished a test batch of 16 positions in 18 s instead of 45 s, with sets about 15% larger.

The output of the checker for every branch is in `checks/`.
