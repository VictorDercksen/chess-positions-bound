# Condition K in Lean

Worktree `/home/claude/wt-r3`, branch `r3`, commits 950b651 to 671f581 (not pushed).

Status words: PROVED = checked by the Lean kernel. MEASURED = computed by a program, no proof of what the number means.

## 1. Result

- PROVED: `theorem Chess.reachable_kinv : Reachable p -> KInv p`.
- PROVED: the automaton link for cap 4 and cap 5, and that the executable test `k1` decides `KInv`.
- The paper proof (REPORT.md 1.2) is correct. No step failed. One step needed a fact that the existing
  `Shape` classification does not give (section 4).
- MEASURED: one king square costs 47 to 111 s of kernel time (cap 5); all squares about 39 min, plus about 13 min for
  shared tables. Peak memory 2.4 to 4.2 GB in one process.
- The count itself is NOT proved. The timing prototype has no correctness proof.

## 2. Files

| File | Lines | Content |
|---|---|---|
| ChessBound/KInv.lean | 113 | definitions: `column`, `Edge`, `X`, `kcost`, `KCol`, `KInv`, `k1` |
| ChessBound/KInvLocal.lean | 66 | finite checks (14 s, 3 `decide +kernel`) |
| ChessBound/KInvariant.lean | 617 | the induction, `reachable_kinv` (2 s) |
| ChessBound/KAuto.lean | 267 | automata `kA4`, `kA5`, link to counting, `kinv_iff` (19 s) |
| ChessBound.lean | +2 | imports `KInvariant` and `KAuto` |
| proto/*.lean | | timing prototype, not part of the library, NOT PROVED |

No existing theorem or definition was changed. `Rules.lean` is unchanged. `lake build` succeeds (no CountRank or CountLet
module was rebuilt).

Main statements:

    def column (b : Board) (f : Fin 8) : List Color          -- pawns of a file, rank 1 upwards
    inductive Edge | none | one (c : Color) (right : Bool) | many
    def X (w : List Color) (l r : Edge) : Nat                 -- 0, 1, or 99 for "impossible"
    def kcost w l r := X w l r + r.cost
    def KCol (w : Fin 8 -> List Color) (n : Nat) : Prop :=
      exists e : Nat -> Edge, e 0 = .none and e 8 = .none and sum_i kcost (w i) (e i) (e (i+1)) <= n
    def KInv (p : Position) : Prop := exists n, men p.board + n = 32 and KCol (column p.board) n

    theorem reachable_kinv : Reachable p -> KInv p
    theorem kinv_iff p     : KInv p <-> men p.board + k1 p.board <= 32
    theorem kaut_le        : A.chk = true -> 0 < A.size.getD 0 0 -> KCol w n -> A.val w <= n
    theorem KInv.accepts5  : KInv p -> men p.board + kA5.val (column p.board) <= 32
    theorem KInv.accepts4  : KInv p -> men p.board + kA4.val (column p.board) <= 32

`#print axioms` for `reachable_kinv`, `KInv.accepts5`, `KInv.accepts4`, `kinv_iff`: propext, Classical.choice, Quot.sound.
There is no sorry and no native_decide.

## 3. Comparison with the C++ filter

Evaluated in Lean, on all 70494 positions of `bench/public.txt` that pass `Inv`:

| Lean | C++ | accepted (Lean) | differences |
|---|---|---|---|
| `men + k1 <= 32` (this is `KInv`) | `filtK 1 5` | 56048 | 1 |
| `men + k1 <= 32` | `filtK 1 6`, `1 7`, `1 9` | 56048 | 0 |
| `men + kA5.val <= 32` | `filtK 1 5` | 56049 | 0 |
| `men + kA4.val <= 32` | `filtK 1 4` | 56447 | 0 |

The one difference in the first line is the cap: that position has K1 >= 7 and at most 26 men. `KInv` has no cap.
All 78372 positions of `legal_public.txt` satisfy `KInv`.

## 4. Deviations from the paper proof

1. En passant. `Shape.enPassant` does not say where the captured pawn stands. Lemma `ep_beside` recovers it (file of the
   target, rank of the source) from `moveBoard` and the en passant part of `Inv`. So `kinv_step` uses `Inv` before and after
   the move.
2. Promotion. Only "last white pawn" and "first black pawn" of a column promote; this is what the rules give. The more
   general step P of the paper was not needed.
3. The table `X` is stored for 15 classes of columns. The proof uses only that it does not grow under the steps, not that it
   is minimal. The table was generated from the steps by `tracks/kernel/lean_gen.py`.
4. The bound "at most 6 pawns on a file" comes from `BoardInv.pawnRanks`, for the board before and after the move.
5. The sum charges an edge to the file on its left (`kcost`), so the total is a plain path cost.

## 5. Cost of the count with K (MEASURED)

### 5.1 What was evaluated

`proto/KSum.lean`, `KEval.lean`, `KMeasure.lean`: the packed file-by-file sum for one king square, with states (automaton
state, open rays, enemy king placed), cut into theorems proved by `decide +kernel`. Existing weights (3/4, 7/8) and the
existing letter table `ccT` are used. The naive way (present layout, 1.26 MB per polynomial, times the automaton states) was
not run: 1.9e5 products per square of this size are out of reach. Changes that make it feasible:

- **Cut at the king's file.** Both sides are summed from the edge of the board to the king, so the open rays disappear at the
  cut. The two parts are joined by at most 203 pairs of (state, set of states), 2 products each.
- **The number of men is not tracked.** An empty square or other man contributes Y = 1 + X. Only the deficit D of the
  power of Y is stored (8 to 21 digits for one part, 24 to 36 for the whole board). The binomials go into a table
  that does not depend on the square.
- **Ray states with nonnegative weights**: basis S = closed + 3 open, O = open; a pawn or king on the ray gives S := S + O.
- **Layout**: 9 x 9 x 9 x D digits of 120 bits; terms with too many pawns are masked before the shift. Joined polynomials
  need 17 values for the black pawns.

Test of the prototype: with K switched off, the sum over the 8 squares of rank 1 is
144307124368424037964262230477709427566947807901339615232, exactly the number in the proved theorem `rank0_black`.

### 5.2 Kernel time

Own king black, cap 5, one core, seconds of `theorem ... := by decide +kernel` (all theorems of the square added):

| King on | file a | file b | file c | file d |
|---|---|---|---|---|
| rank 1 | 69 | 56 | 52 | 47 |
| rank 2 | 71 | 58 | 53 | 53 |
| rank 3 | 92 | 80 | 73 | 68 |
| rank 4 | 111 | 106 | 87 | 85 |

Sum of these 16 squares: 1161 s. d5 took 76 s (d4: 85 s), so ranks 5 to 8 are assumed to cost the same as 4 to 1.
The C++ job of another track ran at the same time for part of the runs; repeated runs of d4 differed by up to 15 percent.
**Projection for the 32 squares of files a to d: 2 x 1161 s = 39 min** (16 measured, 1 checked, 15 inferred).

| Part of the time | d4 | a4 |
|---|---|---|
| files, left part | 17 s | 0 s |
| files, right part | 32 s | 105 s |
| joining and reading the digits | 36 s | 7 s |

Peak memory of the process: 2.4 to 2.6 GB on ranks 1 and 2, up to 4.2 GB for a4. This includes 1.45 GB for `import Lean`
and all stored literals of the square; one theorem adds a few hundred MB. Wall time is about 60 to 90 s per square
longer, for computing the literals (the prototype enumerates the file tables naively).

Shared tables:

| Table | Time | How often |
|---|---|---|
| transition plans of the automaton | 19 s | once |
| binomial and letter table (cap 5) | 21 s | once |
| pair tables for the join | about 6 s | once |
| file tables | 6.6 s each (5 measured) | 104 (rank, distance, last file or not): about 11 min projected |

The time for the 8 tables of the king's file was not measured. File tables can be made about 10 times cheaper, because white
and black pawns have the same weights except at distance 1.

### 5.3 Two costs that are easy to miss

- **The kernel keeps every intermediate number of a declaration in memory.** The work must be cut into many small theorems
  (98 to 240 per square) with the vectors after each file stored as literals. Set `MIMALLOC_PURGE_DELAY=0`; without it
  freed memory is not returned and the process grows past the limit.
- **Disk.** The literals of the 16 measured squares are 3.4 GB, so about 7 GB of .olean files for all 32. Possible
  reductions (not tried): digits of 64 to 80 bits in the first files, or only one theorem per part exported.

### 5.4 Size of the bound with the existing weights

Computed with the compiled prototype for all 32 squares, cap 5 (MEASURED, not proved):

| | plain positions, both sides | with castling and en passant bounds already in Lean |
|---|---|---|
| now, without K (PROVED) | 1.3666e45 | 1.4609e45 |
| with K, cap 5 | **1.0715e45** | **1.1657e45** |
| with K, cap 4 | about 1.081e45 (ratio from 2 squares) | about 1.175e45 |

REPORT.md section 4 promises 1.0568e45 (1.151e45). That is 1.4 percent too optimistic for the existing Lean tables. The C++
program without K gives 1.3457e45 where Lean has 1.3666e45, the same ratio: its table for the kinds of men is tighter than
`ccT`. To reach 1.0568e45 the letter bound in Lean must be improved too.

### 5.5 Cap 4 or cap 5

| Square | cap 5 | cap 4 | bound cap 4 / cap 5 |
|---|---|---|---|
| a4 | 111 s | 92 s | 1.0080 |
| d4 | 85 s | 74 s | 1.0091 |

**Recommendation: cap 5.** Cap 4 saves 13 to 17 percent of the time and costs 0.8 to 0.9 percent of the bound. After the
cut at the king's file few layers have more than 47 states, so the larger automaton matters little.

## 6. For the counting agent

- Use `KInv.accepts5`. `kA5.val w` runs `step d s (ccls (wcode w))` over the files a to h from state 0. The final state is the
  number of captures (0 to 6). States per layer: 1, 7, 19, 33, 47, 61, 63, 63, 7. Layers are numbered separately.
- `wcode` reads the column from rank 1 upwards with a leading 1, white = 1. Pawn symbols of a `Sh` column give the same word.
- `men` counts kings and pawns: with k other men the condition is k + a + b + 2 + value <= 32.
- Not proved, needed for the design of section 5:
  1. Reflection: X w l r = X w (flip r) (flip l), with flip exchanging left and right. A finite check. It is needed to
     read the right part from the edge, and for the symmetry of the files e to h.
  2. Join: for a left state s and a right state t, min over e of V s e + V t (flip e) - cost e is a lower bound for the
     captures, with the witness vectors `KAut.V`. Tested in Python for all pairs and all cuts: it equals min(K1, cap + 1).
  3. Color flip (reverse the ranks, exchange colors) if only one color of the king is to be evaluated. Otherwise the
     time doubles.
  4. The change of basis for rays and the variable D (identities on one cell each), and new layout lemmas. `land_mask`
     and `S_digit` should still apply. The digit sums of the joined polynomials have at most 118 bits.
- Castling and en passant positions still use `Inv` only.
- Do not change `XTab` or `clsTab` without regenerating the automata (`tracks/kernel/auto_gen.py`).

## 7. Reproduce

    cd /home/claude/wt-r3; lake build ChessBound.KInvariant ChessBound.KAuto
    . proto/env.sh        # compiled prototype modules go to /tmp/k2
    lean -o /tmp/k2/KSum.olean KSum.lean; lean -o /tmp/k2/KEval.olean KEval.lean
    MIMALLOC_PURGE_DELAY=0 KR=3 KF=3 KCAP=5 KN=4 KB=120 KP=20 python3 lim.py $PWD/KMeasure.lean 4200000
    lean --run KRun.lean 0 5 0123 nok     # total of rank 1 with and without K
    lean --run KCompare.lean < fens       # 1 or 0 per FEN, automaton with cap 5

Raw timing logs: `/home/claude/r3/tracks/kernel/lean_timing/`.
