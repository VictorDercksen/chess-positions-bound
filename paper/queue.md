# Accepted results and the papers

One row for each accepted result. `README.md` in this folder says how a row gets into a paper.

| Item | Claim | Grade | Source | By | Paper | State |
|---|---|---|---|---|---|---|
| L2 | At least 21894940609163855688761132182836480 (2.189e34) positions are reachable | G1 | `Chess.reachable_card_lower_region`, `ChessBound/RegOne.lean` | Claude (Anthropic) | count | waiting for [P1](../work/P1.md) |
| S7 | At least 14326108128307251291488009682236 (1.433e31) positions are reachable and have a side that can force mate. In all of them Black mates in one move | G1 | `Chess.reachable_won_card`, `ChessSolve/Won.lean`, `research/solve_won/REPORT.md` | Codex, GPT-6 | solve | waiting for [P2](../work/P2.md) |
| S4-1 | A separately written second program gives the same number of positions with a known winner by a knight mate: 5417549923913785740315630938075290 (5.418e33). The winner is proved in Lean, the reachability on paper | G4 | `research/solve_second/knight/README.md`, `research/solve_second/knight/knight_count.cpp` | Antigravity, model not shown | solve | waiting |
| C1-001 | Another 100 of the 4,467 parts of the positions with exactly one pawn, lines 2535 to 2634 of `research/v3/order.txt`, add about 9.705e38 to the lower bound on paper | G4 | `research/v3/batches/001.txt`, `research/v3/REPORT.md` | Antigravity, model not shown | count | waiting |
| C1-002 | Another 100 of the 4,467 parts of the positions with exactly one pawn, lines 2635 to 2734 of `research/v3/order.txt`, add about 8.226e38 to the lower bound on paper | G4 | `research/v3/batches/002.txt`, `research/v3/REPORT.md` | Antigravity, model not shown | count | waiting |
| C1-003 | Another 100 of the 4,467 parts of the positions with exactly one pawn, lines 2735 to 2834 of `research/v3/order.txt`, add about 7.028e38 to the lower bound on paper | G4 | `research/v3/batches/003.txt`, `research/v3/REPORT.md` | Antigravity, model not shown | count | waiting |
| C10 | Exactly 25452174 reachable positions have all 32 men and all 16 pawns on their starting squares, lost castling rights included | G1 | `Chess.reachable_home_pawns_card`, `ChessBound/HomePawns.lean`, `research/home_pawns/REPORT.md` | Codex, GPT-6 | count | waiting |
| C11 | Lower bounds, upper bounds and exact counts of reachable positions add up across a split into two classes that exclude each other, empty classes included. Applied to C9 and C10, the count of all other reachable positions stays a condition, so this gives no new number | G1 | `Chess.reachable_split_lower`, `Chess.reachable_split_upper`, `Chess.reachable_split_exact`, `ChessBound/SplitCount.lean`, `research/split_count/REPORT.md` | Codex, GPT-6 | count | waiting |
