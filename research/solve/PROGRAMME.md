# Research programme: solving chess

Written 29 December 2026. Deadline set by Victor: 4 January 2027. The plan with all tracks is in `PLAN.md`; this file says what leads towards the goal, what is missing, and what is done by the deadline.

## Goal
The proved value of the initial position of chess: White wins, Black wins, or draw.

## What is needed
| Part | Needed for | State |
|---|---|---|
| A. The game and its values, defined in Lean | every claim | done |
| B. A checker, proved correct, that is fast enough for large certificates | trust in a large search | done for wins, for every position: about 0.5 ms per random position. Missing: draws, and shared subtrees |
| C. A search that finds certificates for wins | positions with a decisive advantage | 56.7% of random legal positions proved. Guided search for the rest is being tuned |
| D. A search that finds certificates for not losing | the initial position, if it is a draw | works on 5x5 boards: closed sets of up to 2.6 million positions. Not yet used on 8x8 |
| E. Certificates that cover many positions at once | the size of the initial position | boxes for short mates: 11716 in Lean. Nothing comparable for draws |
| F. A way to cut the search for the initial position to a feasible size | the goal itself | **missing. No known method** |

## The gap in F
If chess behaves like Othello, about 1e29 positions have to be searched (see `PLAN.md`). One machine at 1e6 positions per second handles about 5e11 in a week. The gap is a factor of about 1e17. Faster programs win a factor of 10 to 1000. More machines win perhaps 1e5. The rest, 1e9 or more, can only come from E: certificates that each cover very many positions. So E for draws is the main open question of this programme, not speed.

This means that the initial position will not be proved by 4 January.

## Does 5x5 lead there?
Yes for B, C and D: it is the test of the method on a complete game with the same pieces. It showed what works: positions of the certificate as goals of the search, advice from a strong engine, easy replies first with growing budgets, more candidate moves when the options run out. The same ideas now drive the 8x8 search.
No for F: a complete 5x5 proof lists its positions one by one, and that does not scale to 8x8.
So 5x5 is finished because it is close, and it gets one of the two processor cores.

## By 4 January
| Target | Measure | Now |
|---|---|---|
| T1. 5x5 chess proved a draw | both closed sets accepted by the checker | 7 of 14 opening branches complete; 3 positions open below 1.a3 bxa3 |
| T2. Share of random legal 8x8 positions with a proved winner | share of the 10000 sample accepted by `solve` | 56.7%, target 65% or more |
| T3. Draws on 8x8 | a proved checker for closed sets, and random positions with a proved draw | one position by hand |
| T4. Certificates that cover many positions, for draws | a first theorem that decides a large class, for example locked pawn structures or material that cannot win | a side cannot lose to a bare king |
| T5. The paper | updated after every result | draft, public since 29 December 2026 in `paper/values/` |

## After 4 January
1. Measure how the size of a certificate for not losing grows with the board and the number of men (5x5, 5x6, 6x6). This gives a better estimate for F than the comparison with Othello.
2. Boxes for closed sets: one move that is right on a whole box of positions, with a proof that all replies stay in the family. The first test is on 5x5, where the lists are known and can be compressed.
3. Openings that lose or draw quickly on 8x8, to see how far D reaches from the initial position.
