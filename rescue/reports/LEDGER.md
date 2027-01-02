# Ledger (only verified facts; maintained by the lead)

## Proved in Lean
- L1 `reachable_inv`: every reachable position satisfies `Inv` (ChessBound/Inv.lean).
- L2 `inv_card_safe`, `reachable_card_safe`: at most 1460868971982229059776892288107090760808024762 (1.461e45) positions. Merged to main (92a32ba). Accepted by the Lean kernel and by nanoda (6263 declarations, only the three standard axioms).

## Computed, not proved
- C1 The set `Inv` has at most 1.21842e45 elements (exact plain part 1.19767e45). No bound based on `Inv` alone can go lower.
- C2 Legal positions: (4.824 +- 0.004)e44 (Osterlund, texel doc/numlegal.md).
- C3 Of Tromp's samples that pass his simple tests (8.1e44 worth), Texel rejects 1.81e44 worth for having no proof kernel
  and 1.10e44 worth for having no possible last move; 0.34e44 worth for other reasons.
- C4 17 of 100000 positions passing ALL automatic Texel tests are illegal, each for its own reason (texel doc/17_illegal.txt),
  mostly bishops, rooks or kings that are trapped at a critical moment.

## Facts about symmetry
- S1 Reachability is not invariant under colour flip or left-right mirror (example: initial placement with Black to move).

## Dead ends
- D1 Burnside or symmetry reduction: gives at most a factor 4 and needs the total as an input.

## Where the gap is (computed on bench/public.txt, estimates in units of 1e44, sampling error about 0.08 on the total)
Survivors of `Inv` = 12.02. By number of pieces checking the king of the side to move (0, 1, 2, 3 or more):
- rejected by Tromp's simple tests: 0.0009, 0.0017, 2.418, 1.535 (total 3.96)
- pass the simple tests, rejected by Texel: 0.983, 1.928, 0.377, 0 (total 3.29)
- legal: 2.041, 2.577, 0.157, 0 (total 4.78)
So multiple checks alone explain 3.95 of the 7.24 that separate `Inv` from the legal positions.

## From track "exact" (tracks/exact/REPORT.md; paper proofs, not Lean)
- E1 "Reachable macrostate implies all its positions reachable" is FALSE: exact on some small boards, but large errors on others, mostly with bishops.
- E2 Home cage lemma (T6): white pawns on b2 and d2 mean the original c1 bishop never moved. Same for e2,g2/f1 and Black. Gain not measured.
- E3 On 8x8 with 32 men and all pawns at home, 25452174 positions are reachable; the board fixes the side to move.
- E4 About 5.6e20 macrostates satisfy the material rules (without rights and en passant). Deciding them one at a time is not feasible.
- E5 One-step last-move tests capture nearly everything that deeper ones do, on all small boards tried.

## Scores on the hidden set (0 of 106447 legal positions rejected by every rule; units 1e44, error about 0.07; estimates, not bounds)
Inv 12.04 | K 9.56 | T 9.06 | TB 8.81 | L1 at most 2 checkers 10.50 | L2 double-check geometry 7.84 | L3 any un-move 7.50 | L4 un-move to BoardInv 6.98
K+L2 6.17 | K+L3 5.91 | TB+L2 5.67 | TB+L4 5.07 | truth 4.82

## Track R3 finished (tracks/kernel/REPORT.md)
- K1 Condition K (min captures from pawn columns): paper proof, local lemmas checked in 188712 cases. COMPUTED bound for Inv + K, all positions:
  1038317618575837935503409956604202313962230971 (1.0384e45). Expected in Lean with one weight point: 1.151e45, with king safety for castling/ep 1.074e45.
- K2 PROVED IN LEAN (branch r3, not merged): `Chess.reachable_kinv`, with `KInv.accepts5`, `KInv.accepts4`; standard axioms only (checked by the lead).

## Track R4 (tracks/lastmove/REPORT.md)
- M1 L1: at most one attacker of the king to move on its 8 neighbours and 8 knight squares. Short paper proof. Set 9.57e44.
- M2 C: at most one checker, or a double check of a possible form. Paper proof. Set 8.07e44.
- M3 COMPUTED in floating point, all positions: L1 1.226e45 (one weight term), 1.155e45 (two); C 1.081e45 (one term).
- M4 "At most one checker" is FALSE (1849 legal counterexamples in the public data).
- M5 COMPUTED in floating point: C with two weight terms 1.012e45, castling and en passant included.

## Countable combinations, hidden set, 0 legal rejected (e44)
K+L1 7.59 | K+C(2) 6.89 | K+C 6.39 | K capped at 4 + L1 7.65
- K3 MEASURED (LEAN_R3.md): kernel time for the count with K and the present letter table: about 39 min + 13 min of tables, 7 GB of build files.
  Value with K: 1.1657e45 for all positions (not proved). A tighter letter table would give about 1.151e45.
- M6 PROVED IN LEAN (branch r3, c07b795, not merged): `Chess.reachable_near` (condition L1), standard axioms only (checked by the lead).
- M7 PROVED IN LEAN (branch r3, 41268e3, not merged): `reachable_two` (at most two checkers) and `reachable_double DK` (condition C for every DK), standard axioms only (checked by the lead). LEAN_R4.md.
- J1 COMPUTED, floating point: K (cap 5) + L1, two weight terms per side: plain 8.7476e44, ALL positions 8.922e44 (tracks/joint). Checked against brute force on 14 small boards and against the earlier L1 run with K off.
- J2 COMPUTED, floating point: K + L1, two weight terms, K and L1 also used for castling and en passant: ALL positions 8.874e44 (tracks/joint/REPORT.md).
- J3 Lean candidate (e): uncoloured officers, one weight point, projected 0.6 to 2.6 h of kernel time. Plain value about 8.66e44 but NOT rigorous: its table c is only sampled.
- J4 Projected kernel time of the coloured variants: 6 h to 9 days. Not practical.

## Track table (tracks/table/REPORT.md)
- T1 Table A: rigorous constants for the uncoloured count (paper proofs of 4 short lemmas, table by full enumeration in exact integers).
- T2 COMPUTED in exact integers: Inv + K + L1, all positions: 967215017282990106235298582325976676788398144 (9.6722e44).
  Plain part 949787824777617963914785054775125970672695083. Castling and en passant 17427192505372142320513527550850706115703061 (Inv with king safety).
- T3 With the castling and en passant bound now in Lean (9.4229e43) the total would be 1.044e45, so king safety there is needed for a bound below 1e45.
- T4 The earlier value 8.66e44 of variant (e) was too low (sampled table).

## R5 part S (proved in Lean, 27 December)
- N3 `reachable_card_special`: at most 1400306986842889221938821583220425915361075558 (1.4003e45) reachable positions. `special_card`: at most
  33666715424013145530827453382133260889527616 of them have a castling right or an en passant target. nanoda accepts 6836 declarations.

## Lower bound (tracks/lower, paper proof with computer checks, NOT independently checked, NOT in Lean)
- V0: at least 1533754377168372960248069446605339072 (1.53e36) positions are reachable. 242 of 250 sampled members have an explicit, replayed proof game.
- V0 CHECKED (tracks/check_lower): an independent referee confirmed the theorem and the exact count 1533754377168372960248069446605339072 with his own programs
  (other counting method, own rules, 490 of 490 members reached by replayed games). Corrections to the written proof are listed there. Still not in Lean.

## R5 (PROVED IN LEAN, 27 December, main eeee9fa)
- N4 `reachable_card_joint`: at most 989628016790905109130406427680813272172134616 (9.8963e44) reachable positions. Axioms propext, Classical.choice, Quot.sound
  (checked by the lead); modules compiled one by one with the kernel. Open: complete lake build, nanoda on the export.
- Loss: the conditions used describe about 7.6e44 positions; the uncoloured officers cost about 30 percent.

## Lower bound V1 (tracks/lower section 6, 27 December; paper proof with computer checks, NOT refereed, NOT in Lean)
- V1: at least 1.0578e40 positions are reachable (28 men, no pawns, kings on the edge at distance 4 or more; 31 of 54 configurations summed).
  Sampled size of the whole set 1.305e40 +- 0.005e40. The count uses floating point with an error allowance. Earlier values 1.20e40 and 1.43e40 were wrong.

## E4 (tracks/cegar/REPORT.md; COMPUTED on small boards)
- H(k,B) = macrostate + frozen men D + games of k men + backward search of B positions. Sound for all k, B (paper proof). With k = 2, B = 1000 fixed in advance:
  exact on 12 of 13 development boards and on 2 of 4 unseen boards. It fails on the others, so milestone M4 is NOT reached.
- The form of the rules looks finite, the needed B grows with the board (up to 11090). CONJECTURE: no fixed (k, B) is exact on all boards.
- H cannot be counted on 8x8. Order of events matters: order-free cage rules leave 14 to 20 percent of the cage errors on two boards.
- 8x8 public data, 0 of 106307 legal rejected: cage rule P takes Inv from 1.2020e45 to 1.1671e45; T6 plus four corner prohibitions alone 1.1840e45.
  C 8.067 -> 7.882e44; TB + C 5.834 -> 5.731e44; with the backward tree 4.967e44 (no known count).
- V1 CHECKED (tracks/check_v1): confirmed with corrections. At least 10578061751927670000000000000000000000000 (1.0578e40) positions are reachable. The proof text had a gap
  (symmetry of the final corners), repaired by a computed walk. The count was recomputed exactly for 5 of 31 configurations; the rest is supported by sampling. Not in Lean.
  MILESTONE M1 (a proved lower bound above 1e40, on paper with computer checks) is reached.
- R5 CHECKS COMPLETE (27 December): full `lake build` from an empty clone (467 jobs, 5 h 38 min with other jobs running, exit 0), and nanoda 0.4.31 accepts
  `reachable_card_joint` in 101 parts (tracks/nanoda; closing.txt: CLOSED, only the three standard axioms left). No single nanoda run sees the whole proof; the joining rests on ledger.py.

## Lower bound V2 (tracks/v2, 27 December; paper proof with computer checks, NOT refereed, NOT in Lean)
- V2q: at least 7.4565e40 positions are reachable (28 men, no pawns, no check, 18 classes of king pairs on the edge). Sampled size 8.82e40. Count in double precision with an a priori error bound.
  353 members reached by explicit games, 8 of 8 members in the public sample labelled legal.
- MEASURED (public sample): legal positions with 28 men by number of pawns 0 to 8, units 1e42: 6.4, 28.2, 55.2, 66.8, 56.3, 37.1, 19.9, 7.6, 2.2. So the lower bound can grow only with pawns.
- V2q CHECKED (tracks/check_v2): confirmed with corrections; at least 7.4565e40 positions, side to move counted. Lemma (A) needed two more hypotheses, which V2q satisfies. Count confirmed by independent
  sampling (8.7354e40 +- 0.0033e40), not by a second exact count. Not in Lean.

## Lower bound V3a (tracks/v3, exactly one pawn; paper proof with computer checks, NOT refereed, count running)
- State 27 December 19:40: at least 4.23e40 from 667 of 4467 parts, sampled size 1.42e41. Disjoint from V2q, so the numbers add once it is confirmed.
- Sampled potential of two to four pawns with the kings near the edge: about 2e41 in all (CONJECTURED from ratios). In class F without pawns 62 percent of the quiet positions have a king off the edge.

## Lower bound L1 (PROVED IN LEAN, 27 December, branch lowlean 47de6fd, merged to main)
- `reachable_card_lower`: at least 4386584449571368072548872 (4.386e24) reachable positions, same definitions as the upper bound. Standard axioms only, checked by the lead; nanoda accepts it (3620 declarations);
  `lake build ChessBound.LowMain` from a fresh clone: 1 min 18 s. Method: decision graph, tracks/lowlean/REPORT.md. A configuration with 4.03e25 is computed, not proved.
- V3a CHECKED (tracks/check_v3, 27 December): reachability confirmed with corrections (closing test repeated on a sample of 83072 skeletons only), count confirmed as a lower bound by independent sampling.
  Size of the class 1.372e41 +- 0.003e41 (the older value 1.42e41 belongs to an earlier definition). Count so far, 884 of 4467 parts: at least 4.98e40.
- TOTAL V2q + V3a (disjoint: no pawns, one pawn): at least 1.243e41 reachable positions. Paper proofs with computer checks, not in Lean. The count of V3a goes on.
- L1 ENLARGED (27 and 28 December, branch lowlean fa4832d, merged): `reachable_card_lower` now gives at least 1692096019191359544948018317024 (1.692e30). Rules.lean unchanged, standard axioms, nanoda accepts 4668 declarations,
  `lake build ChessBound.LowMain` from a fresh clone 15 min 37 s with other jobs running. Family: four images of a decision graph with 128339 nodes (tracks/lowlean/REPORT.md).

## V4 (tracks/v4, in progress, nothing refereed)
- Planner on knowledge states; windows with at most one masked cell per colour. Parking lemma PROVED on paper with finite checks (frozen_lemma/), referee started (tracks/check_v4).
- ESTIMATE for one and two pawns with both kings on the edge: 2.85e42.
- Random members of class F, kings anywhere: 40000 of 40000 were brought to a normal form by quiet moves (solver, not a proof). So the loss is in the arguments, not in the positions.
- V4 parking lemma CHECKED (tracks/check_v4, 28 December): each part confirmed with corrections, nothing refuted. One correction changes a rule (windows while masks are added). The engine was corrected (tracks/v4, section 12), older node files withdrawn.
- V4 PAUSED (28 December, decision of the lead). The frozen class V4(1) has a sampled size of only 1.6e41 (V3a: 1.37e41); over all pawn numbers at most 3.9e41. With tuned rules at most 1.2e42 before further losses (ESTIMATES, tracks/v4 sections 13 to 15).
  Reason: the arrangement encloses both kings with own men, each side needs 7 to 8 own queens, rooks and knights at the same time, against 9 on average. Geometry alone would allow about half of the positions.
  The first estimate (1.3e42 for one pawn) was too high, because it tested the men needed only roughly.

## R6 design (tracks/r6, 28 December; COMPUTED in floating point, no Lean theorem)
- Chosen combination 8.86e44 for all positions (lines of the king to move to distance 3, exact double check patterns, castling with K, compressed pawn states). Set 6.38e44 (SAMPLED), 0 of 106307 legal positions rejected.
- New tool: compression of the pawn states, at most 179 functions instead of up to 4388 states, loss about 1 to 2 percent, certificate independent of the kings (paper proof).
- Kernel time PROJECTED 6.7 to 9.5 h. Not timed: a real pair of kings, the certificate.
- R6 STEP 1 PROVED IN LEAN (branch r6, 28 December): compression of the pawn states (`VF_le_HC`, one certificate before file 2, 359 states and 79 functions, 1.0 h of kernel time, 2.33 GB) and, as a test on the present design,
  `reachable_card_lump`: at most 1.0043e45 (weaker than R5 on purpose). All 64 squares take 3317 s instead of 10180 s, .olean files 5.4 MB each instead of 111. Compiled module by module; no complete lake build, no nanoda yet.
- EXACT DOUBLE CHECKS PROVED IN LEAN (branch dcheck, merged into r6, 28 December): `Chess.DC.reachable_rules DK`: every reachable position satisfies Inv, K and (at most one checker up to distance DK, or one of an explicit finite list of patterns),
  for every DK. 971 patterns for 32 king squares at DK = 3, 2170 at DK = 5 (the design programs had 19 and 34 degenerate ones too many). 0 of 106307 legal positions rejected.
- R6 TARGET FROZEN (tracks/r6/final, 28 December): A2 with lines to distance 4, COMPUTED 8.663e44 for all positions (8.602e44 with an own machine for en passant). Two machines by the square of the king to move, one table each, typed weights,
  exact double check patterns, castling with K. Kernel time PROJECTED 15 to 17 h (S2 alone 7.7 h). 7.7e44 was not reached by any computed combination; exact constants for 30 to 60 tuples would give about 8.2 to 8.3e44 for 8 to 25 more hours.
- V3a count stopped at 2533 of 4467 parts: 7.99e40. TOTAL on paper V2q + V3a: at least 1.54e41.
- R6 TABLE SIDE PROVED IN LEAN (branch r6t 678f57b, 28 December): `TableS1`, `TableS2` for the target A2, good and bad shapes, about 30 min of kernel time (peak 2.43 GB). Checked before in exact integers: 278 million (S1) and 199 to 237 million (S2) inequalities.
- R6 CONSTANTS (28 December): exact square colours for the binding tuples are affordable for the machine E (king to move in a corner or on the edge): projected total about 8.43e44, about 1.5 h more kernel time. Machine I keeps the frozen constants (27 GB of disk otherwise).
- R6 EVALUATION: S1 and S2 pairs run in the kernel (S1, king of the side that moved on d4: 168 s for all pairs, 3.4 GB); projected 16 h in all; theory (`reachable_card7`, `pairP`) committed on branch r6.
- R6 DATA FROZEN (r6final2, 28 December): exact constants for both machines (new formulation: recursion over the officers at the king of the side that moved, minutes of kernel time instead of hours), new weights, exact marks.
  S1 7.3466e44, S2 about 5.60e43 (floating point), so the total is projected at 8.05e44 to 8.12e44 (with or without an own machine for en passant). Shapes bad in one colour use the colour-free table (surplus at most 24 percent for them only).
- R6 LONG RUNS started 28 December 19:44 (branch r6 48434a0, runall.py): certificates, S1, S2, castling, assembly. PROJECTED about 37 h with one process, less with two. S1 in Lean about 0.6 percent above the floating point value (compression 0.37, surplus 0.25).
- R6 CERTIFICATES PROVED (branch r6 0cb2e24, 28 December 22:40): machines E, I, Es, Et, It. `Hy.ofTab` reduces the final theorem to the six table statements. S1 runs since 22:45, S2 and castling after it; projected end 29 December about midday.
  Table side: exact rows of all sets (S, A, Q) proved, colour-free certificates and castling tables running.
- R6 TABLES COMPLETE (branch r6t 51532c4, 29 December 00:40): tableS1E, tableS1I, tableS2E, tableS2I, tab3E, tab3I proved with all rows, standard axioms. Together with `Hy.ofTab` the new bound depends only on the evaluation that is running.
- DEADLINE of the project: everything proved before 4 January 2027 (Victor, 28 December).
- low2 (Lean lower bound, 29 December): region theorem with free 4x4 windows feasible (window lemma: all placements of up to 6 men connected, 0.2 s of kernel time per run on numbers of 2^20 bits). Class G: sampled size 6.8e36.
- LOWER BOUND BY WINDOWS PROVED IN LEAN (branch low2, tag low2-2e34, 29 December 02:51): `Chess.reachable_card_lower_region`: at least 21894940609163855688761132182836480 (2.189e34) reachable positions. Region theorem: boards that agree
  outside free 4x4 windows are connected by quiet moves. Standard axioms; compiled module by module, no build from an empty clone yet, no nanoda yet. Family with 8 king pairs and 12 to 16 men per side: 6.18e36 (COUNTED, not proved).
- PLAN FOR THE UPPER BOUND (29 December): stage A (present S1, S2) not completed, its S1 is kept. Stage B: S2 with own table and all lines of the king to move to distance 4, own run for en passant: about 7.93e44 (PROJECTED), theory PROVED, runs started.
  Stage C: positions with a checking pawn counted apart, new machines with black pawn types, home rank rule (PROVED): about 7.75e44 (PROJECTED), theory PROVED, machines and runs open. Cutoff for stage C 1 January 12:00.
- CORRECTION (29 December): commit 15036b2 on branch low2 did not build from source (one file overwritten by a generator); 9e811b0 repairs it.
