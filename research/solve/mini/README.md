# 5x5 chess (Gardner minichess): a checkable draw certificate

Status: **in progress, nothing is proved here yet.** The searches for both sides are still running.

The value (draw) was published by Mhalla and Prost in 2013 (arXiv 1307.7118). That proof rests partly on engine
output and on judging final positions by eye. The aim here is a complete certificate that a separate program checks.

Rules: ordinary chess on 5x5, no double pawn step, no castling, no en passant. Infinite play is a draw.
Move counts from the start position (7, 53, 506, 4775, 52512) agree with the independent library pyffish.

A certificate for side S is a set of positions with S to move, each with one move. After that move every reply leads
back into the set, or to a table position S does not lose, or to a bare enemy king. S is never mated in the set.
So S never loses. One certificate for each side together prove a draw.

    g++ -O3 -march=native -std=c++17 mktb.cpp -o mktb && ./mktb          # tables, at most 4 men, 43 MB
    g++ -O3 -march=native -std=c++17 mk5.cpp -o mk5 && ./mk5 0 & ./mk5 1  # tables, 3 men against 2, 366 MB
    g++ -O3 -march=native -std=c++17 solve5.cpp -o solve5 && ./ladder.sh w
    g++ -O3 -march=native -std=c++17 check.cpp -o check                  # shares no code with the search

`check.cpp` reads the 4-men tables only. It does not support the 5-men tables yet, so it cannot check the
current runs until that is added.
