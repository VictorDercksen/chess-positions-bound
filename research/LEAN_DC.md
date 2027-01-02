# LEAN_DC: exact double check patterns in Lean (step 4 of the plan in tracks/r6/REPORT.md)
Worktree /home/claude/wt-dc, branch dcheck (not pushed). 28 December 2026. PROVED = accepted by the Lean kernel, axioms propext, Classical.choice, Quot.sound.
Compile one module: `/home/claude/dc.sh ChessBound/X.lean`. All names are in the namespace `Chess.DC`. Rules.lean is unchanged.

## 1. Statements (PROVED)
    theorem reachable_exact (DK : Nat) (h : Reachable p) : ExactCheck DK p                 -- per king square, decidable
    theorem reachable_S1_or_S2 (DK : Nat) (h : Reachable p) : S1 DK p \/ S2 DK p           -- Rule 0
    theorem reachable_S1_or_S2_three / _five                                               -- DK = 3, 5
    theorem reachable_rules (DK : Nat) (h : Reachable p) : Inv p /\ KInv p /\ (S1 DK p \/ S2 DK p)
They hold for ALL reachable positions, also with a castling right or an en passant target: no hypothesis is needed.
- `S1 DK p`: `nearCheckers DK` (checkers of the king of the side to move, sliders at distance > DK dropped, knights and pawns kept) has length at most 1.
- `S2 DK p`: some q in the finite list `pats DK K` is on the board (`Pat.fits`) and `nearCheckers DK` is exactly its two men.
- K = `side c k`, c = attacker: ranks reversed for Black, so the attacker's pawns always move towards rank 7. Board square of a pattern square s: `side c s`.
- `Pat` = type, x, y. Empty squares `q.empty K = betw K x ++ betw K y`, kinds `q.kx`, `q.ky K`. The source square is not stored; see `pats_source`.

| type (jpat.cpp number) | x | y |
|---|---|---|
| kO 0, kD 1 | R/Q on a rank or file; B/Q on a diagonal | knight that came from s |
| bO 2 | R/Q | bishop, s and y on one diagonal |
| rD 3 | B/Q | rook, s and y on one rank or file |
| pO 4 | R/Q on the file below, distance >= 3, s two below the king | pawn |
| prO 5, prD 6 | R/Q; B/Q; s on index 6 | promoted man on the last rank, kind from its line |
| ep 7 | R/Q on the file | B/Q on a diagonal; both source and captured square on index 4 |

For the count (PROVED, CheckPatFacts.lean):
- `S1.unique`, `S2.pattern`: S1 and S2 without lists of checkers.
- `pats_squares`: king, x, y and all empty squares are pairwise different (`pats_distinct`: the same, unpacked). `kx_king`, `ky_king`: x and y are not kings, so also not the attacker's king.
- `pats_source`: a source square of the right form is one of the empty squares, on the line of x. `pats_facts` (`lineN`): x and y stand on the lines of the type.
- `pats_nodup`, `pats_mir` (mirror a-h), `Shows.swap` (colors), `allPats_eq` (all patterns as a table of numbers `patTab`, code 4096 * type + 64 * x + y).
- `pats_length_three, _four, _five, _seven`: number for each king square (tables `patNum3` ...), `patNum_sum`.

| DK | 3 | 4 | 5 | 7 |
|---|---|---|---|---|
| patterns, 64 king squares | 1942 | 3168 | 4340 | 5368 |
| 32 squares (files a to d) | 971 | 1584 | 2170 | 2684 |
| jpat.cpp, 32 squares | 990 | 1611 | 2204 | 2729 |
| largest number for one square | 66 | 91 | 108 | 110 |

## 2. Changes to the paper version
1. **990 patterns should be 971.** jpat.cpp lists promotions on the square of x itself (x = y, ONE man counted as two checkers): 19 patterns at DK = 3. All other patterns are the
   same (COMPUTED, DK = 2, 3, 4, 5, 7: Lean list = C++ list without these). They only make the computed S2 too large; removing them from jpat*.cpp lowers S2. patrule.cpp already ignores them.
2. No hypothesis on castling rights or the en passant target is needed. DK is arbitrary.
3. No false step was found in Lemma 4 or in Theorems A and B.
4. `checkers` in Lean includes an adjacent enemy king. This never happens in reachable positions (M's king is safe), but on positions outside `Inv` the test is stricter than patrule.cpp.
5. Not used, true and stronger, NOT stated in Lean: the squares between s and y are empty (bishop, rook); after a double check by en passant a pawn stands on the target square.

## 3. Tests (COMPUTED)
Lean program `proto/PatCompare.lean` against patrule.cpp on all positions that pass Inv and K (56049 public, 78372 legal): 0 differences for DK = 3 and DK = 5.
`DK=3 python3 /home/claude/r3/bench/score.py /home/claude/wt-dc/proto/pat_rule.sh` (Inv and K in C++, the checks by the Lean definition): 0 of 106307 legal positions rejected, set 6.378e44 +- 0.063e44, the value of rule3x.sh.

## 4. Files and times (one process, nice 10, load 2.5 to 3)
| File | Content | time |
|---|---|---|
| CheckPat.lean | definitions | 2 s |
| CheckExact.lean | board seen from one side, every case of the last move gives a pattern (`found_knight, _slider, _pawn, _promo, _ep`) | 12 s |
| CheckRule.lean | `moved_found`, `exact_step`, distance, the theorem | 1.3 s |
| CheckPatTab.lean | the table, checked | 32 s |
| CheckPatFin.lean | finite checks of the table | 130 s, peak 1.93 GB |
| CheckPatFacts.lean | facts for the count | 1.5 s |
ChessBound.lean imports CheckPatFacts. A complete `lake build` was NOT run.
