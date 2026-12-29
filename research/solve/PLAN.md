# Solving experiments and earlier estimates

Use [the solve programme](PROGRAMME.md) for current milestones. The benchmark
below tests whether a short rule actually replaces search.

## Experiment record

1. Freeze a root, protected colour, rules, search budget and input digest.
   Give a complete position key, including turn, rights and en passant.
2. Save a baseline with one choice per distinct state. Record all reply edges
   and transpositions. Save the exact boundary of open obligations.
3. Replace repeated choices by a rule. Use the same leaves and policy first.
   Compare the decoded choices on every state. If the policy changes, recheck
   closure from the root and report the new boundary separately.
4. Compare total bytes, including exceptions and required tables, and time to
   check the result. Show a failure case by dropping a legal opponent reply.
   A smaller file alone gives no evidence that fewer positions need checking.
5. Freeze the rule generator before changing branch or board. Report failures
   and timeouts alongside successes.

## Historical plan

The remaining notes record the original estimates and targets. The Othello
analogy is a sensitivity exercise from one game. It gives neither a cost
bound nor a forecast for chess. The percentage target has been retired as
a measure of distance to a solution.

Written 27 December 2026, updated 28 December 2026. Companion to `exact-count-plan.md`. "e44" means times 10^44.

### Original question
Original idea: use the exact number N of reachable positions to solve chess.

Correction: N is a size. It does not say who wins from any position. Two games can have the same N and different results. N helps in three places only:
1. Length: a forced win from a reachable position takes fewer than N plies (proved in Lean, `Wins.length_lt`).
2. Table size: a full solution must assign a value to N positions, about 4.8e44.
3. Denominator: it turns "this share of random positions is decided" into a number of positions. An estimate of N is enough for this.

Refined goal: prove values from both sides, and measure progress as the share of all reachable positions whose value is proved. The initial position is the last milestone, not the first.

### The game
Rules of `ChessBound/Rules.lean`, no move counters, infinite play is a draw. Proved: automatic drawing rules (repetition, move counters) can only turn wins into draws (`WinsD.wins`). So a proof that the base game is a draw also covers those rules. A proof of a win would not.

### Principle: two one-sided proofs
| Claim | Certificate |
|---|---|
| A side wins | A finite strategy tree ending in checkmate |
| A side does not lose | A safe set: a set of positions the side never has to leave and in which it is never mated |
| Draw | Two safe sets, one for each side |

Safe sets always exist when the claim is true (`holds_iff`, `draw_iff`). They can be described by a rule and need not be listed.

### Cost of the initial position
Othello has about 1e28 positions, and its solution searched about 1.5e18 (arXiv:2310.19387). That is size to the power 0.65. The same power for chess gives about 1e29 positions. At 1e9 positions per second this is about 3e12 years. One data point, so only a rough scale. No known method makes this feasible.

### Historical tracks
| Track | Goal | State |
|---|---|---|
| S1 | A fast certificate checker, proved against the rules | about 15 to 35 ms per node, goal 10 ms |
| S2 | Census: a stronger prover, and draw certificates | 56.7% of a random sample has a proved winner, checked by compiled code that is proved correct for every position; first draw proved |
| S3 | One certificate for many positions (boxes), and a proved lower bound on the number of reachable positions with known value | 11716 boxes proved; they cover about 2.8e42 legal positions, estimated by sampling. Counted: 7.8e36 reachable positions with a known winner (winner in Lean, reachability on paper, count by program) |
| S4 | A complete small board: Gardner 5x5 chess, about 9e18 positions, known draw since 2013 (arXiv:1307.7118), as a certificate that a separate program checks, later in Lean | search running; seven opening branches complete, the largest with 2614991 positions |
| S5 | The initial position: "White does not lose" and "Black does not lose" as separate goals | no known route |

### Historical milestones
1. Definitions, certificates and checker in Lean. **Done.**
2. Checker below 10 ms per node. Partly: 15 to 35 ms.
3. 60%, then 65%, then 75% of the sample decided. Now 56.7%, with every winner checked in Lean. A search guided by Stockfish is being tuned for the rest. The first target of 75% by mates was too high: Stockfish reports mates in about 65%.
4. A first draw certificate for a position that is not dead. **Done.**
5. A library of boxes that covers 1% of all legal positions. Now 0.57%.
6. A count of reachable positions with a known winner. 5.4e33 from the set V0, then **7.8e36** from the set V1 of track E1. Next: above 1e38, with more configurations of V1 and more mate patterns.
7. The small board. Started: solver, tables and an independent checker; four of the seven replies to 1.a3 are settled for White, three of the seven first moves for Black. Programs and data in `mini/`.
8. Either half of the initial position. Open, no known route.

The targets are goals, not forecasts.

## Prior work
- Sampling random positions to estimate the share of wins and draws was discussed in a TalkChess thread of April 2025, where Osterlund pointed to the same 112754 positions. No results were given in the page we read. Search not exhaustive.
- Verified endgame tables: Hurd (HOL4), Marzion (Coq). A capture and quiet move decomposition for checking tables: arXiv:2604.07907.
- Seven-piece tables are complete, eight-piece tables are partial (Lichess, 2026).
