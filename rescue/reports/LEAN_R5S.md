# R5 part S: castling and en passant positions (branch r5s, worktree /home/claude/wt-r5s)

PROVED = checked by the Lean kernel. COMPUTED = program, no proof.

## Result: PROVED (axioms propext, Classical.choice, Quot.sound)
S = 33666715424013145530827453382133260889527616 (3.3667e43), before 9.4229e43.
ChessBound/R5Special.lean:
- `Chess.Count.special_card : CardLE (fun p => Inv p /\ Special p) S`, `Special p` = p.castling is not all false or p.ep is not none
- `Chess.Count.card_of_plain` : for P with P p -> Inv p, a bound N for the p with P p and not Special p gives N + S for P.
  THIS IS THE LEMMA TO USE with a new bound for plain positions (P may be Reachable).
- `Chess.reachable_special_card` (same as an injection into Fin S, for reachable positions)
- `Chess.inv_card_special`, `Chess.reachable_card_special` : N = 1400306986842889221938821583220425915361075558 (1.4003e45)

| Part | before | now |
|---|---|---|
| castling right for one side, no target | 5.616e43 | 1.757e43 |
| both sides, no target | 1.8e41 | 1.8e41 |
| en passant, no rights | 3.744e43 | 1.547e43 |
| en passant and rights | 4.5e41 | 4.5e41 |

## Method
1. Castling: the prescribed corner rook is counted in the promotion excess (no king safety). R5SpecialMat, Pat, Eval, Tab, Castle.
2. En passant: king of the mover safe; rays only on the king's file, otherwise only adjacent and knight squares; product over the
   files, one pass sums over the 14 patterns, reflection for files e to h. R5SpecialLocal, Mask, Ep, Pack, Sum, Num0..3.
3. Rest: old bound, R5SpecialRest.
Text for the paper: docs/counting.md, section "Castling and en passant positions".

## Cost
Num0..3: 64 theorems, about 13 to 17 s each, 15 min in all, peak 2.8 GB per module. Castle 65 s, Rest 110 s (2.2 GB), others seconds.
The big modules form an import chain. Values: research programs in /home/claude/r3/tracks/special (gen_num.py, epvals4.txt, pat.py, v3.cpp).

## Possible improvements (COMPUTED, not done)
- all rays for en passant: 1.547e43 -> about 1.1e43 (ray states in the pass, about 8 times the work or more)
- king safety for castling, and both rooks in the excess (the latter alone: -0.09e43); the C++ value of S is 1.7427e43
