# Check conditions in Lean

Worktree `/home/claude/wt-r3`, branch `r3`, commits ec14516 and later (not pushed). Source of the hand proofs:
`tracks/lastmove/REPORT.md`, sections 1 and 6.

## 1. Result

Steps A, B and C are PROVED. C is proved for every DK, not only DK = 2. No false step was found in the hand proofs.

    theorem reachable_near   : Reachable p -> NearCheck p          -- L1
    theorem reachable_two    : Reachable p -> TwoCheck p           -- at most two checkers
    theorem reachable_double (DK : Nat) : Reachable p -> DoubleCheck DK p     -- C(DK)

`#print axioms` for these and for `reachable_pair` and `attacked_iff`: propext, Classical.choice, Quot.sound. No sorry, no
native_decide. `Rules.lean`, `Inv.lean` and all existing statements are unchanged. `lake build` succeeds.

## 2. Files

| File | Content |
|---|---|
| ChessBound/Check.lean | executable definitions: `atkFrom`, `checkers`, `nearSq`, `NearCheck`, `TwoCheck`, `Item`, `okXY`, `okEP`, `okDouble`, `DoubleCheck` |
| ChessBound/CheckNear.lean | Lemma 1 for all distances (`old_checker`), changed squares (`Delta`), step A |
| ChessBound/CheckTwo.lean | one emptied square discovers at most one checker (`Via.unique`), castling (`castle_checker`), step B |
| ChessBound/CheckDouble.lean | geometry of the double checks, step C (12 s) |
| ChessBound/CheckSpec.lean | `attacked_iff`, `atkFrom_iff`, forms without lists for the counting side |
| proto/CheckCompare.lean | evaluation on FENs |

Definitions in words: `atkFrom b c k x` says that a man of color c on x attacks k. `checkers b c k` is the list of such x.
`NearCheck p`: for the king of `p.turn` on k, at most one x in `checkers p.board p.turn.opp k` is one of the 8 neighbours or 8
knight squares. `TwoCheck p`: the list has length at most 2. `DoubleCheck DK p`: drop sliders at distance greater than DK; the
rest has length at most 1, or is a pair with `okDouble`, a transcription of `dray.h`. All three are decidable.

## 3. Comparison with the C++ programs

Evaluated in Lean before the proofs, on all 70494 positions of `bench/public.txt` that pass `Inv`:

| Lean | C++ | accepted | differences |
|---|---|---|---|
| NearCheck | `filt3 1` | 56169 | 0 |
| TwoCheck | `filt 1` | 61543 | 0 |
| DoubleCheck 1 | `filt3 1` | 56169 | 0 |
| DoubleCheck 2 | `filt3 2` | 51027 | 0 |
| DoubleCheck 3 | `filt3 3` | 48770 | 0 |
| DoubleCheck 7 | `filt3 7` | 47398 | 0 |

All 78372 positions of `legal_public.txt` satisfy all six.

## 4. Deviations from the hand proof

1. En passant. The proof needs the square of the captured pawn, which `Shape` does not give (`ep_beside`, already used for
   condition K), and the rank of the source square (`ep_rank`, from the en passant part of `Inv` before the move).
2. Castling. `Shape.castle` does not give the files of the rook squares. `castle_move` derives them from `isCastle`.
3. A checking man on the target square of castling is excluded because the kings would attack each other (`no_king_check`,
   from `Inv.safe` after the move). The same lemma excludes a king as checker in all cases.
4. Theorem B with exact source squares is not stated as a theorem. The proof goes through the exact squares, but the
   conclusion is the relaxed test of `dray.h` (distance of a far second checker relaxed to 2).
5. The one-move un-move condition U and its variants were not treated.

## 5. What the counting side can use

Let k be the square of the king of `p.turn` and c = `p.turn.opp`.

- `NearCheck.unique : NearCheck p -> p.board k = some (king) -> atkFrom .. k x -> atkFrom .. k y -> nearSq k x -> nearSq k y -> x = y`.
- `reachable_pair`: any two different checkers x, y of a reachable position satisfy `okPair p.board c k x y = true`.
- `atkFrom_iff`: `atkFrom b c k x` iff `b x = some (c, kd)` and `Hits b c k x kd`. `Hits` is a knight, king or pawn step, or `LineAt b k x d n`: x is
  n steps from k in direction d with empty squares between, and kd slides in direction d. This fits the ray states of the count.
- `attacked_iff`: `attacked b c k` iff some x has `atkFrom b c k x`.
- `firstMan_line` and `LineAt.first` translate between `firstMan b (ray k d)` and `LineAt`.
- Ranks in `okDouble` are counted from the side of the attacker (`rankOf c`). For black attackers the board is flipped.
- The conditions hold for all reachable positions, also with castling rights or an en passant target. They use only the board and
  the side to move, and they can be combined with `reachable_inv` and `reachable_kinv`.
- The three conditions are nested in practice (C(7) is the strongest), but implications between different DK are not proved.
  Take the needed DK directly from `reachable_double`.
