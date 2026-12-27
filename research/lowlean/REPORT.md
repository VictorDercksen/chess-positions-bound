# Track "lowlean": a lower bound proved in Lean
Labels: PROVED IN LEAN, COMPUTED (program, not Lean), ESTIMATE (guess).

## 0. Result
PROVED IN LEAN, branch `lowlean`, commit 47de6fd, file ChessBound/LowMain.lean:

    theorem Chess.reachable_card_lower :
      ∃ g : Fin 4386584449571368072548872 → {p : Position // Reachable p}, Function.Injective g

So at least 4386584449571368072548872 (4.386e24) positions are reachable. `Rules.lean` is unchanged.
`#print axioms`: propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
`leanchecker` accepts all Low modules. The lead reports that nanoda accepts the theorem (3620 declarations).

## 1. Families compared
| family | size | proof effort |
|---|---|---|
| white and black pawn on each file, no captures, files independent | 15^8 = 2.6e9 if every pair (white below black) is taken | small, but a dead end |
| product of cells: each man or group has its own region | about 1e15 (ESTIMATE) with one man per region | explicit list per region, large certificates |
| **decision graph**: squares are decided one after the other, men come from a common stock | **4.4e24 proved**, 4.0e25 computed with another order | one induction, certificate of 1097 paths |
| V0 of tracks/lower (connected component, reversal) | 1.5e36 | see section 7 |

The third one was chosen: the cost of the proof is the number of (square, man, kind) triples, not the number of positions.

## 2. The family in words
**Material.** All positions have 28 men. Four pawns were captured by pawns (dxc, hxg by White; exf, axb by Black). Two more pawns, the white a pawn and the black h pawn, have become queens in the opening.

**Fixed men.** White: king h1, bishops g1 and g2, knight h2. Black: king a8, bishops a7 and b7, knight b8.

**Tempo rooks.** A white rook on a2 or a3 and a black rook on h5 or h6.

**Stock** (18 men with their first squares). White pawns c7, g7, e7, c6, g6 and black pawns d2, b2, f2, b3, f3; white queens g5, h4, rook e5, knight e1; black queens g3, e3, rook g4, knight h3.
The men of one chain are taken in a fixed order (white pawns: c7, c6, g7, g6, e7; black pawns: d2, b2, b3, f2, f3; queens g5 then h4, and g3 then e3).

**Choices.** The other 52 squares are decided in this order:
d5 a6 a5 a4 c5 b6 h7 b5 b4 d1 a1 c4 c8 d8 c6 h8 c7 d7 d6 b1 b3 b2 g8 g6 c1 c2 e6 g7 e8 e7 f8 f7 f6 f5 d4 c3 e5 g3 e1 d3 e4 d2 e3 e2 f1 f4 g5 f2 h3 g4 h4 f3.
At square t:
- if a man of the stock starts on t and was not taken before, it stays there for ever (no choice);
- otherwise t stays empty, or it receives a knight, bishop, rook or queen of either colour. That man is the next one of a chain: an original man of that kind, or the next pawn, which first promotes to that kind.
  A content is allowed only if the certificate has a path for that man: quiet moves over squares that are not yet decided and hold no man of the stock (men of the same chain taken earlier are gone). Bishops therefore need a promotion square of the right colour.
  White knights never stand on c7, b6 and black knights never on f2, g3.
  For each content one fixed rule (original men first, or pawns first) says which chain is tried first.

A sequence of allowed choices is a *code*. There are 4386584449571368072548872 / 4 codes.

**Rest of the position.** No castling right, no en passant target.
Each code gives exactly four positions of the family: from one reachable position with White to move, the rook moves W, B, W lead to the next three.
So each code has two positions with White to move and two with Black to move, and all four placements of the two rooks occur once.
The family therefore contains 4 of the 8 combinations (rook squares, side to move) for each code; which parity class it is depends on the code. The Lean proof only uses that it exists; it does not name it.

Not in the family: any position with a man on a decided square that is a pawn away from its waiting square, with other men next to the kings, or with fewer than 28 men.

## 3. Proof (for the paper)
**Encoding.** The state q of the decision process is the number of men already taken from each chain: two pawn chains with 0 to 5, two queen chains with 0 to 2, four single men. That is 6·6·3·2·2·3·2·2 = 5184 states, written as one mixed radix number. A code is a path in the graph with nodes (number of decided squares, q).

**Kings.** h1 is surrounded by the board edge and three white men, so no line piece, pawn or king can attack it; only a knight on f2 or g3 could, and black knights never stop there. The same holds for a8. Hence no king is ever attacked in the family or on the way, and a move is legal as soon as it is pseudo-legal (`Safe.both`).

**Tempo.** Let R(b) say: the board b, together with the two rooks on some of their squares and with some side to move, is reachable. If the wrong side is to move, its rook goes to its other square. So a man may make several quiet moves in a row: R(b) implies R(b') when b' comes from b by one quiet move of any man that is not a rook of the tempo pair or a king (`R.move`), and by induction for a path (`walk_R`).

**Reachability.** Invariant after some decisions, state q (`Inv`): R(b) holds, the kings are safe, the rook squares are free in b, and every undecided square holds its stock man if that man is not taken, and is empty otherwise. So the undecided part of the board is a function of q alone. "Leave the square as it is" keeps the invariant. "Bring the next man of a chain" keeps it because the path crosses only squares that are empty in every board with this invariant; this is a finite check that does not depend on earlier choices (`deliver`). This is the point that makes the certificate small: decided squares are treated as unknown.
The invariant holds at the start because of an explicit game of 277 plies.

**Injectivity.** The square t is never touched after its decision. So the final board shows on t exactly the content chosen there. Two different codes first differ at some square t, in the same state q, and then have different contents on t. For equal codes the four positions differ in the rook squares. Formally, `Many n P` says that there is an injective list of n positions with property P. If P and Q exclude each other, `Many n P` and `Many m Q` give `Many (n+m) (P or Q)` (`Many.add`).
The induction over the squares, from the last to the first, proves: every board with the invariant at (l, q) has at least N_l(q) reachable continuations that agree with it on the decided squares (`main_count`).

**The number.** N_0(q) = 4. If the stock man of t is still there, N_(t,l)(q) = N_l(q). Otherwise N_(t,l)(q) = N_l(q) + sum over the allowed contents a of N_l(q + w(a)), where w(a) is the weight of the chain that supplies a.
The 5184 values of one level are packed into one integer with 96 bits per value. Then "q + w" is a shift, "this chain is next" is a mask, and a level costs about a hundred big-integer operations. Additions are checked against overflow by a mask of the top bits (`vadd`, `rd_vadd`). The answer is the field q = 0 after 52 levels.

**Kernel computation.** (1) the 1097 paths with 4420 steps are valid; (2) the count; (3) the 277 plies are legal under `Rules.lean`, in 14 segments of at most 20 plies. Everything is `decide +kernel`.

## 4. Files
| file | lines | content |
|---|---|---|
| ChessBound/LowStep.lean | 411 | safe kings, quiet moves, tempo rooks |
| ChessBound/LowVec.lean | 213 | packed vectors, digit masks, overflow check |
| ChessBound/LowCert.lean | 669 | stock, certificate checker, count, induction |
| ChessBound/LowGame.lean | 151 | replay of a game, start of the family, `lower_bound` |
| ChessBound/LowData.lean | 1186 | generated: stock, order, paths |
| ChessBound/LowOpening.lean | 161 | generated: opening game |
| ChessBound/LowMain.lean | 30 | generated: checks and theorem |

General theory 1444 lines, generated 1377 lines. `import ChessBound.LowMain` was added to ChessBound.lean. The modules were compiled one by one with `lean`; I did not run a full `lake build` with the new import.
Programs in research/lowlean: opt.cpp, opt2.cpp (search for the order, simulated annealing), gen.py (exact paths and count), prol.py (search for the opening), mk.py (writes the three generated files), testfam.py; config.txt is the proved configuration, config_next.txt the larger one.

## 5. Times
Measured with leanchecker on a machine with other jobs (CPU / wall): LowOpening 17 s / 52 s, LowMain 11 s / 32 s, the rest under 1 s CPU each. Memory below the 2 GB limit given to Lean (`-M 2000`).

## 6. Tests
COMPUTED, testfam.py: 200 random members (uniform over the codes) as complete games from the initial position, 362 to 437 plies, replayed with the move generator tracks/lower/rules.py, which was written separately from these programs. All moves legal, all boards as decided, no rights and no target left, 200 different positions.
The count of gen.py and the count evaluated in Lean are the same number.

## 7. Larger numbers
1. **Another order and stock squares: 4.0338e25.** COMPUTED by gen.py (40337650400882988124724228, 5299 path steps), found after the theorem. No new Lean theory: `python3 mk.py 40 config_next.txt`, then compile three files. Not built yet; the opening search has not been tried for it. Minutes.
   The search had not converged: different runs of 9 to 20 minutes gave 2e25 to 4e25. ESTIMATE: longer runs give at most a further small factor.
2. **Both parities: factor 2.** A queen or rook that goes round a triangle of three free squares changes the parity. Needs one more lemma and free squares at the end of the order. ESTIMATE: under a day.
3. **Several first positions: ESTIMATE a factor 10 to 100.** Other men next to the kings, other kinds for the two early promotions. Families with different men on a fixed square are disjoint, and `Many.add` adds them. Each needs its own opening and count (about 1 minute of kernel time). `start` must become a parameter. If only the material differs, disjointness needs a new argument.
4. **More information in the state: size not known.** Decided squares count as blocked now. Keeping "empty" for a few corridor squares in the state opens more paths at the end of the order. The state grows by a factor 2 for each square; the packed count can take this, the path certificate grows too.

**V0 of tracks/lower (1.53e36).** Not feasible as it stands, in my judgement.
- Done here already and reusable: enclosed kings (L4 without exchange), quiet moves and tempo rooks (one direction of L2), opening replay, large counts by packed vectors.
- Easy but missing: reversal of a quiet move (L1), the parity triangle.
- Obstacle 1, the main one: the region lemma L3. It rests on searches over all placements of up to 6 men in 3x4 windows (226 masks, up to 12!/6! = 665280 placements per content). That is out of reach for direct kernel evaluation. It needs a real proof of connectivity, or a certificate for a much smaller family.
- Obstacle 2: the exchange of the men next to the kings (L4) with its shields and case tables.
- Obstacle 3: the count of V0 has to be matched with a decidable description of the set. Work, but no visible difficulty.
A middle way is to combine both: use reversal to bring any placement in a set with a simple description to a fixed parking, with explicit paths as here instead of window searches. I have no size for this yet.
