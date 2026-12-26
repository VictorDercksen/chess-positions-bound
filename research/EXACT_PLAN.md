# Plan towards an exact count (stage E)

## Principle: two-sided bounds
Find countable sets L and U with L inside the reachable set R and R inside U. Then |L| <= |R| <= |U|. The count is exact when L = U.
Progress is the gap |U| - |L|, a number that can be measured after every step. An upper bound alone can never show that it is exact.
We found no published rigorous lower bound for chess (searches of 26 December 2026, not exhaustive). For shogi, Shinoda (2008) and
Miyako, Kiya, Ono (2022) proved lower bounds by counting positions that match reachable patterns (cited in arXiv:2604.06189).

## Decomposition (from track X1, theorems T0, T1, T7)
Position = (class, placement). Class = pawn columns + material + side counts. Reachability fails for one of four reasons:
 F1 class: no sequence of captures and promotions produces the class (proof kernel);
 F2 last move: no legal predecessor;
 F3 order: the class is possible, but not together with these pawn squares, home-rank pawns or castling rights;
 F4 cage: a man (nearly always a bishop) stands where it could not get to or out of in time.
Samples: rules for F1 and F2 alone leave 5.07e44 against 4.82e44. Texel's full tests leave about 17 in 100000 (F4 with F3).

## Tracks
E1 Certified lower bound. A sufficient condition S: positions with enough slack are reachable, by a general construction instead of a
   search. Tools: hub positions (a home space in the sense of Petri nets, Jancar and Leroux, arXiv:2207.02697; the king-king set used for
   shogi, arXiv:2604.06189), time reversal of quiet moves (X1, T2), connectivity up to tempo (X1, T3).
E2 Exact class layer. Describe the reachable classes exactly. The captures act on eight pawn words with neighbour exchange, a vector addition
   system with a small word state per file. K, T and TB are relaxations. Goal: a finite automaton over files with Pareto sets of
   costs (min-plus transfer matrix) that is exact, with a proof in both directions. Related: exact counting of reachable markings through
   linear equations (Berthomieu, Le Botlan, Dal Zilio, arXiv:1807.02973).
E3 Exact last-move layer. Count positions with a legal predecessor, not only those with a possible check. Not countable with the present
   transfer matrix. Idea: inclusion and exclusion over the few men that could have moved last.
E4 Exceptions. Counterexample-guided refinement on small boards, where complete search gives the truth: guess a condition, list all errors,
   add the missing rule, repeat until no error is left on several boards; then transfer the rule to 8x8 and test it on the
   labelled samples. Same loop as for the Petri net state equation (Wimmel and Wolf, arXiv:1208.2159).
E5 Evaluation. Transfer matrices or decision diagrams for the joint count. Precedents: Go (Tromp, Farneback), Connect Four with decision diagrams
   (Edelkamp, Kissmann, 4531985219092 positions). Certified counting in Lean exists for formulas (arXiv:2610.36196), but it relies on compiled
   evaluation, which we do not use.

## Milestones (each can fail visibly)
 M1 any proved lower bound above 1e40; M2 above 1e44; M3 gap below 1e44; M4 a condition with no error on all small boards;
 M5 gap below 1e41 (the size of the hidden exceptions); M6 gap 0.
Honest expectation: M1 to M3 look possible with known tools. M4 is open. M5 and M6 need a classification of cages that nobody has.
