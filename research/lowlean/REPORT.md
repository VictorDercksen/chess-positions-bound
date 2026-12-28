# Track "lowlean": a lower bound proved in Lean
Labels: PROVED IN LEAN, COMPUTED (program, not Lean), ESTIMATE (guess).

## 0. Result
PROVED IN LEAN, branch `lowlean`, commit 642ccd4, file ChessBound/LowMain.lean:

    theorem Chess.reachable_card_lower :
      ∃ g : Fin 1692096019191359544948018317024 → {p : Position // Reachable p}, Function.Injective g

So at least 1692096019191359544948018317024 (1.692e30) positions are reachable. `Rules.lean` is unchanged.
`#print axioms`: propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`. `leanchecker` accepts all Low modules. nanoda was not run on this version.

| commit | number | change |
|---|---|---|
| 47de6fd | 4386584449571368072548872 (4.387e24) | first theorem |
| e58cebb | 40337650400882988124724228 (4.034e25) | better order and stock squares |
| 6b5a252 | 80675300801765976249448456 (8.068e25) | both parities of tempo |
| 512c188 | 156273636681477050099270312024 (1.563e29) | new graph: state = set of waiting men, men next to the kings from the stock, waiting men that move |
| 642ccd4 | 1692096019191359544948018317024 (1.692e30) | four images of the family, better configuration |

## 1. Comparison of the ideas
COMPUTED counts (8 positions per code). Orders were found by simulated annealing. The runs differ in length, so the factors are indications, not clean measurements.

| idea | result | used |
|---|---|---|
| old family (commit 6b5a252) | 8.07e25 | |
| (c) paths that depend on which waiting men are gone, same order | 1.62e26 | yes |
| (g) men next to the kings chosen from the stock; all originals but the tempo rook and the king in the stock | upper estimate without any blocking: 4.6e29 becomes 1.6e33 | yes |
| (c) and (g), kings tested for safety, after 100 s of search | 2.0e28 | |
| the same after about 30 min | 1.1e29 (search count, one pawn order) | |
| (a) a waiting man moves to a second square when his square is decided, after 50 min of search | 3.7e29 (search count), 7.2e29 (certificate count, all states) | yes |
| (a) with up to three squares for each man | no better configuration in 45 min (1.9e29, search count) | no |
| (f) other places of the kings: reflection, and exchange of colours with reversal of the ranks | factor 4; in one test the condition that makes the families disjoint cost 10 percent | yes |
| (d) a pawn may stop on an undecided square of its file | allowed; occurs on c2 and b2 only; gain not measured | yes |
| (b) reversal, table for the last squares | not computed | no |
| (e) 27 or 26 men | not computed | no |

The certificate keeps at most 4095 nodes for each level. This keeps 4.230e29 of the 7.204e29 of the chosen configuration (59 percent).

## 2. The proved family in words
**Four images.** Let F be the family described below. Let m be the reflection of the files (a to h, b to g, ...) and c the reversal of the ranks together with the exchange of the colours. The proved set is F, m(F), c(F), cm(F). These are pairwise disjoint and have the same size, 423024004797839886237004579256 = 4.230e29. The rest of this section describes F.

**Material.** 28 men. In the opening of F four pawns are captured by pawns (exf, hxg by White; axb, dxc by Black), and the white a pawn and the black h pawn become queens.

**Kings.** White king h1, black king a8, in every position.

**Tempo rooks.** One white rook on f1 or f2, one black rook on a2 or a3.

**First position.** The squares g1, g2, h2 and b8, b7, a7 next to the kings are empty. The other 24 men wait:
- White: pawns d7, f7, f6, g7, g6; queens b1, e8; rook c4; knights b5, g8; bishops d6, e6.
- Black: pawns e2, c2, c3, b2, b3; queens f8, h8; rook c8; knights b4, f3; bishops h6, e4.

**Order of the 58 squares.**
g1 h2 g2 b8 b7 a7 h4 a5 h6 f3 h5 g5 a4 h3 a6 b6 b4 b5 g3 c5 e1 g4 c7 f4 f5 d1 e3 e2 d2 c8 e4 a1 d8 c1 d3 c2 b1 b2 b3 c3 c4 d4 d5 c6 d6 e5 d7 e6 e7 e8 f8 f6 h7 f7 h8 g8 g6 g7

**Choices.** The *state* is the set of men that still wait. At square t:
1. *t is one of the first six squares.* A man of the side of the king there is brought to t (knight, bishop, rook or queen). The square is never left empty.
2. *Nobody waits on t.* The square stays empty, or a waiting man of either colour is brought to it. A pawn promotes on the way to a knight, bishop, rook or queen, or (on c2 and b2) stays a black pawn.
3. *A man waits on t.* For 14 men there is a second square: when t is decided, the man first moves there, if a listed path is free. Then case 2 applies; the content of t can again be this man. If he has no second square or no free path, he stays on t for ever, and there is no choice.

Second squares, in the order of the decisions: black bishop h6 to d2, black knight f3 to h7, black knight b4 to c6, white knight b5 to d3, black rook c8 to g6, black bishop e4 to e8, white queen b1 to e7, white rook c4 to f7, white bishop d6 to h8, white bishop e6 to f7, white queen e8 to f7, black queen f8 to h7, black queen h8 to g7, white knight g8 to g7. A second square is used only if nobody stands there.

**Restrictions.**
- White knights never stand on c7, b6 and black knights never on f2, g3 (only there could they attack the enclosed kings).
- No white rook is put on h6 or h7. This makes F and cm(F) disjoint.
- A content is allowed only if the certificate lists a path for it in this state. Each path is a sequence of quiet moves over undecided squares on which nobody stands.
- At most 4095 states are kept for each square; transitions to other states are not allowed.
So the exact set is the set of paths in the finite graph in the files LowData.lean and LowG0.lean to LowG13.lean (128339 nodes, 2681 paths of men with 12924 moves).

**Rest of the position.** No castling right, no en passant target. For each code all 8 combinations of the places of the two tempo rooks and the side to move are in F.
So F has 423024004797839886237004579256 / 8 = 52878000599729985779625572407 codes.

## 3. Proof (for the paper)
**Encoding.** A node is a pair (l, U): l is the list of squares not yet decided, U the set of men that still wait, written as a number of 24 bits. An edge is a choice for the first square of l. A code is a path from the first node to the end of the list.

**Tempo.** R(b) says: the board b together with the tempo rooks on any of their squares and with either side to move is reachable; these are 8 positions. If b' comes from b by one quiet move of another man and no king is attacked in the 8 positions of b', then R(b) implies R(b') (`R.move`): the four positions with this man's side to move give four positions of b'; from these the other tempo rook makes a move and gives the other four. So one man may make several moves in a row (`walk_R`). Parity matters only at the start: the opening reaches one position of each parity class.

**Kings.** After the first six squares each king is surrounded by the edge and three own men. Then only a knight could attack it, and the knights avoid these squares (`Safe`). During the first six levels a king is open. There the check uses, for each square, what may stand on it: empty, a known man, a man that may be gone, or an unknown man of a known colour. It tests that no such board attacks a king (`calmK`), for each stop of a man on a path.

**Reachability.** Invariant (`Inv`) at a node (l, U): R(b) holds, and each undecided square holds its waiting man if he is in U and is empty otherwise. Decided squares are treated as unknown; they are never entered. A path is checked once for its level: every square on it is undecided, and the men that could wait there are listed as gone. For a node one only tests that these men are not in U, which is one operation on numbers. So the certificate has 2681 paths for 128339 nodes.

**Injectivity.** A square is not touched after its decision, so the final board shows the choice made on each square. Two different codes separate at some node, and then have different contents on the square of this node. The edges of one node have different contents; this is checked. Formally, `Many n P` says that there is an injective list of n positions with the property P; families that exclude each other are added with `Many.add`. For one code the 8 positions differ in the rooks or the side to move.

**The number.** Each node carries a number v. The kernel checks that v is at most the sum of the numbers of the successors over the edges (`nodeOK`). The end node has the number 8. By induction from the last square, every board with the invariant at (l, U) has at least v reachable continuations that agree with it on the decided squares (`level`). The number of the first node is |F|. Nodes, numbers and edges of a level are packed in two long integers.

**Four images.** If a quiet move is legal on a board without castling rights, its image under the reflection of the files, and under the reversal of the ranks with exchange of the colours, is legal on the image of the board (LowSym.lean). In R(b) "reachable" therefore means "all four images are reachable" (`Rch`). This needs the first position and its three images with both parities, so four openings; each step then carries all four images.
Disjointness: in F and cm(F) the white king is on h1, in m(F) and c(F) on a1. In cm(F) the image of the black tempo rook is a white rook on h6 or h7, and F has none there. Applying m gives the same for m(F) and c(F).

**Openings.** Four games from the initial position with 358, 329, 332 and 271 plies, checked move by move under `Rules.lean`. The last 6 plies of each are a loop that changes the parity.

## 4. Files
| file (ChessBound/) | lines | content |
|---|---|---|
| LowStep.lean | 273 | enclosed kings, quiet moves |
| LowSym.lean | 276 | the four images |
| LowTempo.lean | 199 | tempo rooks |
| LowGraph.lean | 730 | families, tables in long numbers, check of a level, end of the graph |
| LowHop.lean | 265 | paths, bringing a waiting man |
| LowBox.lean | 442 | first six squares, open kings |
| LowFast.lean | 567 | fast path test with tables, moving a waiting man |
| LowLit.lean | 30 | base 64 numerals, only a notation |
| LowGame.lean | 264 | replay of games, first position, `lower_bound` |
| LowData.lean, LowG0 to LowG13.lean | 477 + 3549 | generated: men, order, paths, tables (6.5 MB of text) |
| LowOpenA to D, LowOpening, LowMain.lean | 834 | generated: openings, theorem |

Theory 3046 lines. LowVec.lean and LowCert.lean of the first version are removed. `import ChessBound.LowMain` is in ChessBound.lean. The modules were compiled one by one with `lean`; a full `lake build` was not run.
**Programs** (research/lowlean): opt8.cpp (search; includes cert.cpp, exact.cpp, opt2.cpp), cert3.cpp (certificate), prol3.py (openings), mk3.py (writes the generated files), chain.sh and all.sh (generate and compile), testfam.py (test), describe.py (data for section 2), config.txt (the proved configuration).

## 5. Times
Compilation of the generated files, one process: 292 s CPU, 743 s wall clock with another job running; peak memory 2.2 GB. `leanchecker` for all but the openings: 339 s wall clock.

## 6. Tests
COMPUTED, testfam.py, which reads the generated Lean files: 340 random members (uniform over the codes, random image and end state) as complete games from the initial position, 400 to 552 plies, replayed with tracks/lower/rules.py, which was written separately. All moves legal, all boards as decided, 28 men, no rights and no target, all positions different.

## 7. Larger numbers
1. **More nodes: at most a factor 1.7** for this configuration (7.2e29 of all states against 4.2e29). Kernel time grows with the number of edges (750646 now, about 0.27 ms CPU each).
2. **Longer search.** The value was still rising when the search was stopped. ESTIMATE: a factor 1.5 to 3 for some hours.
3. **A better region for the last squares.** The upper estimate without blocking for this stock is about 1.6e33 for one image, so blocking costs a factor of about 2000. Late squares have few possible contents. Reversal, with explicit paths for the local arrangements of the last 10 to 15 squares, attacks this directly. New theory is needed; gain not computed.
4. **Faster check of a node.** Nodes with the same hops can share one test. ESTIMATE: 2 to 3 times faster, which allows more nodes.
5. **Other captures and men.** Not computed.

**V0 of tracks/lower (1.53e36)** is still out of reach by this method: it exceeds the upper estimate in point 3. Its main obstacle is unchanged: the window lemma L3 rests on searches over up to 665280 placements for each content. Reversal of quiet moves and the open kings are now easier, because LowSym and LowBox contain most of what is needed.
