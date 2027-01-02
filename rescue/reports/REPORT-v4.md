# Track "v4": kings anywhere, built for pawns
Labels: PROVED, COMPUTED, ESTIMATE, CONJECTURED. Work in progress, nothing refereed.
## 0. State
28 December, 00:20: part (1) of phase 2 finished: parking lemma in regions with masked cells holds (section 10, lem/PROOF.md). The theorem on positions is NOT proved yet.
## 1. Where is the loss (ESTIMATE, q1/loss.cpp, 3e6 draws; F = 1.39e42 in this sample; first condition of V2q that fails)
| first failing condition | share of F |
|---|---|
| kings closer than 4 | 30.2 % |
| closed state (all neighbours filled) has no room in the region | 27.8 % |
| stage 2: unknown neighbours cannot be made own | 25.8 % |
| stage 2 fine, class not taken (walk) | 1.8 % |
| material (7 QRN, at most 6 N) | 0.6 % |
| no region / no room at the start | 0.5 / 4.4 % |
| closing fails / own men / window content | 1.0 / 0.1 / 1.2 % |
| member | 6.6 % |
With the king pair ignored as long as possible: closer than 4 30.2, material 3.6, no region at start 14.2, no room at start 35.1, closing 3.8, own men 0.9, window 2.2, stage 2 2.9, walk 0.7, member 6.6 %.
**Truth**: q1/solve.cpp (annealing on quiet moves without check, alternating): 40000 of 40000 random members of F reach a state with kings in two corners of one side and all neighbours filled (solve.txt), all distances and all king places. So nothing is lost by the facts, only by the argument.
## 2. Typed windows (win/)
Cells at knight's distance of a king stay in the window; hostile knights may not stop there. King neighbours are never region squares, therefore a window has at most 2 such cells per king: 41 masks up to symmetry (masks.py).
ttab.cpp: tables with at most 5 men, strictly alternating: every mask tested so far has a main component with at least 64 percent of the placements for all contents but 10 of 974 (the same 10 as the free window).
## 3. New engine (eng5.hpp): knowledge states
Every square outside the region R carries the SET of men that may stand there (identity = colour and kind, 8 bits) and "perhaps empty". Operations: a man goes from R to a square; a man on a square leaves for R; king step; pawn step back. Each plan may depend on the man that is really there (one plan per identity, results are united).
New against v2/v3: (1) typed regions, also for the target square of a king step; (2) sets of identities per square, removal kind by kind; (3) doors for hidden men (purge); (4) neighbours need not be own men: nodes = all neighbours filled by neutral men of unknown kind; only men that are wrong for the next step are exchanged; (5) at the target square a line may be closed by an own man or be empty up to its end; (6) kings at distance 2 and 3.
graph.cpp, no pawns: ordered king pairs from which the closed state leads to (a1,a8): both on the edge 32 of 72 (distance 2), 64 of 80 (3), 540 of 540 (4+); one inside 44 of 280, 192 of 376, 1048 of 1224; both inside 16 of 320, 24 of 324, 220 of 396. V2q used 436 pairs, all on the edge. (COMPUTED under the assumption that the lemmas for typed windows hold.)
First samples (samp5.cpp, small): share of F with closed state, start region, allowed window, closing: 0.67 (k=0), 0.63 (k=1), 0.45 (k=2); with a path 0.54, 0.23, 0.12 (the search for k > 0 is often stopped early); with a rough test of the men needed 0.35, 0.13, 0.10: about 4.6e41, 0.9e42, 1.3e42.
## 4. Sampled size of the planned class (samp5.cpp, seed 7, samples/*.txt; ESTIMATE; units 1e41, both sides to move, before the condition "good placement"; k pawns, at most one per file pair)
| k | class F | closed state | start region | window | closing | men for closing | path | men for path (rough) | number of members in the sample |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 14.8 | 14.3 | 12.6 | 11.4 | 9.65 | 9.51 | 8.83 | 6.4 | 188 |
| 1 | 56 | 52 | 42 | 36 | 31 | 30 | 25 | 18 | 42 |
| 2 | 115 | 96 | 75 | 63 | 50 | 49 | 33 | 19 | 16 |
| 3 | 93 | 68 | 54 | 44 | 34 | 33 | 10.8 | 6.3 | 10 |
| 4 | 21.5 | 13.7 | 11 | 9.2 | 5.9 | 5.3 | 1.2 | 1.0 | 11 |
Path = kings to (a1,a8) or (h1,h8) and all pawns home, search stopped after 150 nodes.
## 5. Finite checks for typed windows (win/)
Tables for all 41 masks, at most 5 men, three games (strict, White may pass, Black may pass): a main component exists for every content with a base pair of the kinds used. tw1.cpp (travel, W1) with at most 5 men in the window: 11 percent of the cases fail, mostly for counting reasons (two bishops of one colour cannot be left on a strip with one square of that colour): 6 men are needed, as in v2.
## 6. Positions in check (sampc.cpp, ESTIMATE)
Exactly one checking man, other king not attacked; the man is taken back by one quiet move to a square from which no king is attacked, and the position before is in the class (lemma U; the position before has the other side to move, which the class contains). k=0: quiet members 5.2e41 (seed 3), check positions 6.7e41 (105 in the sample). k=1: 1.8e42 and 2.7e42 (21). So a factor of about 2.3 on the quiet class. For a count a rule for the retreat square is needed (loss not measured).
## 7. Masks during a king step
While a king prepares the step k -> t, hostile knights stay off the knight squares of k AND of t. masks2.py: 191 more masks (25 percent of the occurrences), up to 5 cells for one colour. Tables for them are not computed yet.

## 8. Hand-back: chosen argument and expected size
**Chosen**: candidate (c), a planner on knowledge states, with (a) in a weak form: windows with AT MOST ONE masked cell per colour (hostile knights do not stop there). With this bound the 191 extra masks of section 7 do not occur (each has 2 or more cells of one colour), also not while a step is prepared.
Graph of king pairs (no pawns) that lead to (a1,a8), windows with no masked cell / at most one / any: edge-edge distance 4+: 204 / 540 / 540 of 540; one inside, distance 4+: 224 / 920 / 1048 of 1224; both inside, 4+: 32 / 204 / 220 of 396; distance 2 and 3: 136 / 336 / 372 of 1452. (section 3 has the figures for "any")
**Expected size** (samp5, MC=1, seed 21, samples2/; ESTIMATE; units 1e41, side to move counted, before "good placement", error = 1 standard deviation from the number of members):
| k pawns | class F | closing works | path home | also men for the path | members |
|---|---|---|---|---|---|
| 0 | 12.8 | 7.6 | 6.7 | 5.2 +- 0.4 | 202 |
| 1 | 66.8 | 37.9 | 30.4 | 20.3 +- 1.6 | 158 |
| 2 | 127 | 57.2 | 33.5 | 22.9 +- 2.5 | 87 |
| 3 | 91.7 | 33.5 | 10.3 | 6.3 +- 1.2 | 30 |
| 4 (seed 8) | 28 | 9.6 | 1.9 | 1.3 +- 0.5 | 7 |
| sum | | | | **56 +- 3** | |
About 70 percent of it has both kings on the edge (k = 1: 13, k = 2: 18).
With the stricter room condition n <= |R| - 8 - (masked cells of R), which needs no new argument for knights: k = 1 20.2, k = 2 21.4. So this stricter condition should be used (MXF=1).
Positions in check (section 6, lemma U): factor about 2.3, not in the table.
Not contained in the estimate: schedules for 2 to 4 home pawns (v3: 31 of 33 pairs, 22 of 24 triples, some with exchange of colours), own neighbours at the corner node with home pawns, good placement (about 0.9), losses of the count.
**State of the lemmas**
| lemma | state |
|---|---|
| main component for masked windows, at most 5 men | COMPUTED for 41 masks, 3 games; no failure for contents with a base pair of the kinds used (10 of 974 contents without a main component, not analysed one by one) |
| W1 for masked windows, 6 men, base pair free | fam7.cpp, COMPUTED on 14 of the 20 masks needed (1468 of 1684 window pairs; runtab.sh finishes the rest): greatest closed family contains all contents with at most 3 men, 99 / 98 / 94 percent of those with 4 / 5 / 6. With a FIXED base pair the family is empty: the pair has to change on the way |
| W2 to W5, B+, kept men for masked windows | NOT CHECKED |
| engine eng5.hpp (union of plans per identity, doors, counting) | own argument only, no second implementation |
**Weakest point**: (B) and B+ (parking) in regions with masked cells, because the base pair must change during travel and the contents outside the closed family have to be avoided.
**Count**: closing test 0.35 ms per skeleton. One test per skeleton and block of pawn squares (all squares of the block kept out of the region, unknown) serves about 10 (k=1) to 100 (k=2) pawn sets. Edge-edge pairs first. Not tried.
## 9. Phase 2, part (1): parking lemma in regions with masked cells (lem/, in progress)
Admissible window: no king, no neighbour of a king, at most one masked cell per colour, and not masked for both colours on inner cells (l = 1, 2) of its two different long sides (with these two rare masks the travel family is empty). 18 masks, 210 windows types, 1668 linked pairs of windows (king steps included, base.hpp).
COMPUTED (l3.cpp, no distinguished man, l3_none.txt): greatest closed family F+ for travel: all contents with at most 3 men, 98.8 / 97.6 / 94.0 percent with 4 / 5 / 6. "A spare man that fits a dark (light) cell besides a valid pair" can be kept on every step: all contents. ENTER (a fitting man on the new strip: enter with a spare man) 8.99e8 cases, 0 failures. PARK (one more man on the unmasked cells of T_k) 8.55e8 cases, 0 failures.
Attempts that fail: a FIXED base pair, and carrying a marked man of kind Q, R, B as base man through full strips (families empty).
## 10. Verdict on part (1): the parking lemma HOLDS (lem/PROOF.md; frozen copy frozen_lemma/)
PROVED on paper with finite checks COMPUTED (all exhaustive, 0 failures where 0 is needed; table at the end of PROOF.md); one implementation, not refereed. No fallback to free windows is needed, except for sending men out before there is room (then lemma (D) of v2 on windows without masked cells).
Rules that the engine must obey (eng6.hpp): room n + 1 <= |U| - 8 for a man that enters or leaves (U = cells masked for no colour), n <= |U'| - 8 for a shrink, nothing is left behind; both reserve queens or rooks on R; region of at least 2 windows; new masks one cell after the other.
Graph under these rules (g6_.txt): edge-edge distance 4+ 508 of 540, distance 2 and 3: 96 of 152; one inside 872 of 1880; both inside 112 of 1040.
Sampled size (samp6, seed 21, samples6/*b.txt; start window with at most 5 men; before good placement; rough test of the men needed), units 1e41: k=0 4.7 (137 members), k=1 18.5 (108), k=2 17.4 (55). Of these with both kings on the edge: k=1 13, k=2 15.5.
## 11. (older plan, replaced by section 13) Phase 2, parts (2) to (4): plan and state (28 December)
Architecture: position p -> closing (cnt/close8.hpp: only the empty neighbour squares of the kings are filled; first men stay) -> node (a,b,P) (all neighbours neutral unknown men, everything else unknown) -> path of king steps along the edge and pawn steps back (cnt/node8.cpp, path8.cpp) -> node (a1,a8,H) or (h1,h8,H), pawns at home -> canonical position -> schedule (sched/run2.py).
Pawns only on squares that no king sees (no pawn is a first man); this keeps skeletons and pawns independent. Skeletons of edge-edge king pairs: 7.7e7 up to symmetry, 50 / 70 / 80 percent of the mass in 0.66 / 2.5 / 4.9 million (mass.cpp).
Closing test 0.09 ms, passes for 0.88 of the mass (heaviest 2.5 million); in most cases all men that are no first men are at hand from the first closing on.
Nodes with one pawn: 10676 of 14963 lead to a corner; mean share of material that satisfies the demand 0.91 (own bishops are put on neighbour squares before a step, several ways per step).
The V3a count was stopped with stopcount (allowed by the lead).

## 12. Corrections of the referee (tracks/check_v4), line by line in the engine (28 December)
Engine now cnt/eng13.hpp (eng6 to eng11 are superseded). PROOF.md in frozen_lemma/ is unchanged; the sentences below are to be added to the next frozen text.
- C1 (start content usable): the count only accepts a start window without masked cells whose content is valid with at most 5 men, or has 6 men with a queen or rook of each colour (cnt/gf8.hpp, gfinit: "n>5&&!(c[0]&&c[4])"). Obeyed before.
- C2 (every content of F lies in F_M): fact computed by the referee, only the text changes.
- C3 (i): prep() removes the new cells one by one with clear(); regrow() applies lemma E only if n <= |U'| - 8 with |U'| under the masks added so far, else the squares given up count as possibly occupied and the cell is not accepted as empty. Obeyed before.
- C3 (ii): NOT obeyed before. New: St.tm = all knight squares of the target, set before the first new mask; admis() uses all masks of both squares, so only windows that are admissible with all masks are in R while masks are added.
- C3 (iii): safe() after the step asks that no square of R is on an open line of the new king square (its empty neighbours included). Obeyed before.
- C3 (v): NOT enforced before. New in regrow(): a square outside R that is masked and may hold a knight for which it is masked cannot be taken into R.
- C4: rem() recomputes both kings' lines without the man and calls safe(); absorb() only takes men that no king sees. Obeyed before. New: a man that is already counted enters only if n <= |U| - 8 (room(S,0)), before this was not tested again when |U| had shrunk.
- C5 (without room): replaced by lemma D0, which needs no shuttle square. lem2/l13.cpp (COMPUTED): in windows without masked cells FETCH works for all contents of F_M with up to 6 men (1.1e8 cases, five kinds of M; at most 3 rounds p -> q -> p, 0 failures). So x and a queen or rook u of his colour can be brought to a window w of Rf (stages as in B, no condition on n); then W34 (all d with 5 men, checked by the referee) sends x out, and at most 5 men stay, a usable content.
- Own finding on the same rule: the man must stand on Rf (the linked windows without masked cells), not only on R. The old engine did not ask this. New: in the node graph a man leaves without room only if Rf = R; in the closing, moved cells are tracked (St.mv).
- C6: stops() excludes masked cells for knights and squares that attack the hostile king, also for the first square. u is a different man: counted (one queen or rook more than the men in use). Obeyed before.
- C7: text only.
Also corrected: bishops and knights that stay on neighbour squares at the end of a step are not at hand for the next step (St.bk at arrival, Use.o, o8, o3); before, consecutive steps were combined without this. All node files computed before (nodes/, also the two pawn run) are therefore withdrawn. Repeated with eng12 (C3, C4 only): 24 pawn sets, the edges change by less than 1 percent (example set 0: 3166 -> 3159 lines), not identical.
Further corrections found while writing the proof (all in frozen_def/, all runs repeated): (a) the demand of the preparation (hidden men that leave through doors) was not counted; (b) men of class N or O asked for by a put may be locked on hidden squares, now added to n8, n3; (c) lemma T needs one free knight besides the free O, so n8 >= 1 always; (d) in the final position of a schedule three own men stand on slots and are not free (pathF.cpp); (e) king pairs with a symmetry are counted with all 16 images and weight 1 / symmetries.; (f) an O of each colour must stand on the start region before men are brought in.
## 13. Frozen class V4(k), theorem, count (28 December)
Folder frozen_def/: PROOF2.md (definition in 9 points, rules, lemmas, proof, why the count is a lower bound), programs, tables, SHA. Data in cnt/: nodesF/, good1.txt, cover8.txt, skel13.bin, sk14.bin, count14_<k>.txt (one line per finished chunk: k, groups from, to, variant, value, weight, tests, records, seconds; the sum of column 5 is a valid lower bound at any time).
Sampled size of V4(1) (mc14, ESTIMATE): 1.6e41, of 1.87e42 quiet positions with both kings on the edge and an unseen pawn. Losses: no way for the node 19 %, no plan 40 %, window 10 %, men at hand 50 %, letters 21 %, men for the way 48 % (each of the rest before).
Labels: 500000 positions of bench/public.txt: 7 members with one pawn, all L, none with another label.
Schedules: check5.py, 1016 + 736 + 65 schedules, each also with colours exchanged: 3634 games legal with the stated final position, 0 others.
Validation of the count: first 683 skeletons (earlier version of the class) count 3.1e39, direct sampling 3.95e39 +- 0.13e39 with the same restrictions: the count is below, as it must be (union bounds).
Long jobs: frozen_def/queue.sh (one process at a time, nice 15, restartable).
## 14. Loss analysis and rule changes (28 December, folder tune/). Nothing frozen, no long count
Count of the frozen version stopped: 22 chunks, 1.4501e40 (cnt/count14_1.txt, one pawn, groups 0 to 223); valid only under the theorem of frozen_def/PROOF2.md, which is not refereed.
All numbers here are ESTIMATE (own sampler, statistical error 0.004 to 0.008 in the share). Share = part of the quiet positions with both kings on the edge and unseen pawns: 5.4e41 (k=0), 1.87e42 (1), 2.25e42 (2), 1.07e42 (3). "Good placement" of the start window is included, the material table (cover8) is not (k=1: 0.999 of the material, k=2: 0.67 before run3.py).
**Frozen rules.** V4(0) 0.98e41 (0.18), V4(1) 1.6e41 (0.085). V4(2), V4(3): section 15.
**What one condition costs** (frozen rules, k=1, share when only this condition is dropped; start 0.083): men at hand 0.119, letters 0.099, men for the way 0.159, start window 0.095; all three conditions on men 0.437; these and the window 0.504.
**Cumulative rule changes, k=1** (tune/t9.cpp; rows 2 to 10 with one seed, 3e6 draws)
| rule | share |
|---|---|
| 1 frozen | 0.083 |
| 2 puts: exact assignment of the men that are really there (a bishop may take a put of class "any"), letters exact | 0.111 |
| 3 absorption keeps room for one more man (ABM) | 0.114 |
| 4 a put may use every identity for which the way was checked, also hostile men | 0.150 |
| 5 demand table q(i, j) as it is, not the pattern b + h | 0.210 |
| 6 every put has its own set at hand | 0.221 |
| 7 spare man of lemma T: any free Q R N, not a knight | 0.228 |
| 8 four ways per node, one of them has to fit | 0.252 |
| 9 a second family of ways where hostile men may fill slots during the walk (eng17.hpp) | 0.258 |
| 10 six plans per skeleton (different sizes of T), union | 0.272 |
Same rules (row 8, three plans) for k=0: 2.33e41, share 0.43.
Rows 2, 5, 6, 8, 10 need no new lemma; 3, 4 only the same lemmas in another order or for more identities; 7 needs the last step of the proof of lemma T rewritten (not written). Row 9 uses hostile men in "put": lemma D for the other colour (not written). Row 4 to 10 cannot be counted by the present program: the count has to be grouped by material.
**Reasons of failure with row 9 (k=1, 3e6 draws; 12 700 draws are quiet positions, 3286 pass)**
- No way for the node: 18 %. Kings at distance 2: 48 % of the positions have no way, distance 3: 15 %, 4 to 7: 8 to 16 %. A longer search (200 states instead of 24) on one pawn set: 545 instead of 538 of 672 nodes, so it is not the search limit.
- No start region: 12 % of the rest. Of 630: 312 have one admissible window but no linked second one, 225 only 3x3 blocks, 75 not even that, 18 only windows with two masked cells.
- Closing: with the frozen rules 966 of 5200 plans failed, nearly all "a way exists, but no room", because the absorption had used up the room; after row 3: 277. More than t men on T: 5 to 10 %.
- Men (of 6721 with a window; first reason found): number of men for the way 26 %, puts 10 %, free knight for the way 8 %, no O of a colour on the start region 7 %.
**Tried without gain**: bounds t smaller by 2 to 5, beam width 8, first men next to the hostile king counted; hostile men also in the fixed arrangement of transitive nodes: no result, the walks start with no arrangement because the exact set of kinds is not reproduced (stopped).
**Model, not a rule**: if up to two slots of each king could always be filled by hostile knights or bishops, row 6 with ABM would give 0.32 instead of 0.24. The engine (row 9) realises only a small part of it.
**What limits the share.** Geometry alone (node, plan, window) leaves about 0.5. The rest is the demand of the fixed arrangement: all slots of both kings (up to five each) filled by own men, one O that stays, a spare man, sometimes a shield; so each side needs 7 to 8 own Q R N less its free bishops at the same time, against 9 on average. It is needed at the same time, not in total: the book-keeping already returns men that leave.
## 15. Two and three pawns
UPPER ESTIMATES: the way is taken from the node with only one of the pawns (tune/up, tune/t9u.cpp), everything else with all pawns. Before the material table (k=2: 0.67 of the material; k=3: no schedules yet).
| k | quiet edge-edge | frozen rules | row 10 rules |
|---|---|---|---|
| 0 | 5.4e41 | 0.98e41 (0.18, real) | 2.3e41 (0.43, real, three plans) |
| 1 | 1.87e42 | 1.6e41 (0.09, real) | 5.0e41 (0.27, real) |
| 2 | 2.2e42 | at most 1.1e41 (0.05) | at most 3.7e41 (0.17) |
| 3 | 1.05e42 | at most 0.23e41 (0.02) | at most 0.84e41 (0.08) |
| sum | 5.7e42 | at most 3.9e41 | at most 1.2e42 |
The real values for k = 2, 3 are being computed on random subsets of the pawn sets: tune/runsub.sh 2, then 3 (restartable; 12 sets with 168 ancestors, 6 sets with 203). Loss of the count against the class so far about 23 % (union bounds) and the skeletons and images left out.
