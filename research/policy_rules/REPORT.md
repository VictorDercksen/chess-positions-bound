# S12: Checkable rules for the 5×5 defensive policy (`1.a3 Nc3`)

**Evidence grade:** `tool`. This report checks exact reproduction of the stored move choices in `research/solve/mini/data/a3-Nc3.txt.gz` only. It makes no new claim about who wins or draws Gardner 5×5 chess. A later item must prove legality and closure of whole regions, including 5-man table dependencies, without expanding every state.

## Command

Run from the root of a clean checkout:

```bash
python3 research/policy_rules/check.py
```

The command verifies the input file, encodes all three policies in temporary storage, decodes each policy in a fresh `python3 research/policy_rules/decode.py` subprocess given only the common sorted keys and that policy's binary payload (never the reference moves), verifies exact replay of all 164,792 move triples with `verify.py`, runs three negative controls, and checks two failed candidate rules with concrete counterexamples.

## Input checks (not chess results)

- File: `research/solve/mini/data/a3-Nc3.txt.gz`
- SHA-256: `c55aea626e14bf50a1c609ee12bb321ca8d0962f30b719fb2dc16a7d7b26d574`
- Distinct `(board, turn)` keys: `164,792` (all White to move, sorted lexicographically by `(fen, turn)`)
- Distinct `(from, to, promo)` move triples: `449` (including `(-1, 0, 0)` on 4 stalemate positions)

## Formats

All three policies share the exact same sorted key file (`keys.txt`, one `fen turn` line per state):

- Common sorted keys cost: `4,219,821` B raw, `837,373` B (`gzip -9`, `mtime=0`), `640,932` B (`lzma`, default preset).

Every policy's total cost below bundles its binary payload together with all of its lookup tables and code (`policy_baseline.py` for the baseline; `board5x5.py` plus the policy module for each rule policy) in a deterministic length-prefixed container compressed under identical `gzip -9` (`mtime=0`) and `lzma` settings. The shared CLI runner `decode.py` (`2,467` B raw) is identical for all three policies.

1. **`baseline_dict` (`policy_baseline.py`):**
   - Header: `<HI` (`n_unique_moves`, `n_states`).
   - Move dictionary: `n_unique_moves` triples packed as signed `int8` (`<3b` each).
   - State indices: `n_states` `uint16` (`<H`) indices in sorted key order.

2. **`local_rules` (`board5x5.py` + `policy_local.py`, single-board features only):**
   - Canonical legal move order on the 5×5 board (`board5x5.py`): piece type `N < B < R < Q < K < P`, then `from` square ascending, `to` square ascending, promotion descending (`Q, R, B, N`).
   - Four ordered single-board rules (no lookup of other keys):
     - `R1_stalemate`: no legal moves → `(-1, 0, 0)`.
     - `R2_forced`: unique legal move → that move.
     - `R3_terminal`: first legal move in canonical order that leaves Black with a bare king (`black_men == 2` and a capture) or zero legal replies (checkmate or stalemate).
     - `R4_local_tactical`: among remaining moves, pick the move maximizing `(men_after <= 5, captured_piece_value, is_queen_promo, gives_check)`, breaking ties by canonical order.
   - Exceptions: `<I` count, followed by delta-varint sorted state indices, followed by 1 byte per exception giving the index of the stored move inside the canonical legal move list (`0..39`).

3. **`closure_rules` (`board5x5.py` + `policy_closure.py`, board features + key-set closure):**
   - Uses only the fixed common key file already supplied to the decoder (canonicalized under left-right reflection, matching `research/solve/mini/check.cpp`). Never reads reference moves.
   - Six ordered rules:
     - `R1_stalemate`: no legal moves → `(-1, 0, 0)`.
     - `R2_forced`: unique legal move → that move.
     - `R3_terminal`: first immediate terminal move (bare enemy king or zero Black replies) in canonical order.
     - `R4_strict_closed`: among legal moves with `men_after > 5` whose every Black reply lands (up to left-right reflection) inside the common key set, pick the move maximizing `(captured_piece_value, is_queen_promo)`, breaking ties by canonical order.
     - `R5_table_closed`: first legal move in canonical order with `men_after <= 5` or every Black reply either in the common key set or `<= 5` men.
     - `R6_fallback`: first canonical legal move (fallback for unseen branches; matched 0 states here).
   - Exceptions: same delta-varint + canonical legal-move rank format as `local_rules`.

## Results

Measured from `python3 research/policy_rules/check.py` (Python 3.12, single core, 15 GiB RAM Linux VM):

| Policy | Rules | Matched by rules | Exceptions | Fresh decode time | Peak RSS | Payload raw / gzip-9 / lzma | Policy total (payload + code) raw / gzip-9 / lzma | Keys + policy gzip-9 / lzma |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `baseline_dict` | 0 | 0 (0.00%) | 164,792 (100.00%) | 0.2876 s | 127,180 KiB | 330,937 / 152,413 / 122,924 B | 332,498 / 153,213 / 123,640 B | 991,903 / 765,232 B |
| `local_rules` | 4 | 122,154 (74.13%) | 42,638 (25.87%) | 36.8981 s | 147,588 KiB | 85,282 / 45,847 / 40,748 B | 103,114 / 50,465 / 44,580 B | 889,534 / 685,948 B |
| `closure_rules` | 6 | 158,790 (96.36%) | 6,002 (3.64%) | 59.7064 s | 157,832 KiB | 12,168 / 8,711 / 8,008 B | 30,529 / 13,550 / 11,940 B | 852,327 / 653,180 B |

Rule breakdown (`local_rules`):

| Rule | Matched states | Share |
|---|---:|---:|
| `R1_stalemate` | 4 | 0.00% |
| `R2_forced` | 434 | 0.26% |
| `R3_terminal` | 94,479 | 57.33% |
| `R4_local_tactical` | 27,237 | 16.53% |
| Exceptions | 42,638 | 25.87% |

Rule breakdown (`closure_rules`):

| Rule | Matched states | Share |
|---|---:|---:|
| `R1_stalemate` | 4 | 0.00% |
| `R2_forced` | 434 | 0.26% |
| `R3_terminal` | 94,479 | 57.33% |
| `R4_strict_closed` | 62,346 | 37.83% |
| `R5_table_closed` | 1,527 | 0.93% |
| `R6_fallback` | 0 | 0.00% |
| Exceptions | 6,002 | 3.64% |

Key findings:

1. Pure single-board rules (`local_rules`) match **74.13%** of all 164,792 states and cut total policy bytes (including `board5x5.py` and `policy_local.py`) by **3.04×** under `gzip -9` (`153,213` B → `50,465` B) and **2.77×** under `lzma` (`123,640` B → `44,580` B). Over half of the entire branch (`94,479` states, 57.33%) is governed by a single terminal-move rule (`R3_terminal`) using the canonical piece order `N < B < R < Q < K < P`.
2. Adding key-set closure (`closure_rules`) matches **96.36%** of all states, leaving only `6,002` exceptions (3.64%), and cuts total policy bytes (including `board5x5.py` and `policy_closure.py`) by **11.31×** under `gzip -9` (`153,213` B → `13,550` B) and **10.36×** under `lzma` (`123,640` B → `11,940` B).
3. With `closure_rules`, the policy choices account for only `13,550` B compared to `837,373` B (`gzip -9`) for the explicit state list itself. Further large compression of 5×5 certificates therefore requires replacing the explicit key list by symbolic region descriptions rather than further shrinking per-state moves.

## Negative controls

All three mutations of a valid decoded output are rejected by `verify.py` with specific error categories:

- `changed_move`: `1B1r1/R3p/2k2/2P1P/2B1K w` mutated from `(15, 17, 0)` to `(15, 18, 0)` → rejected (`changed_move`).
- `missing_key`: first key `1B1r1/R3p/2k2/2P1P/2B1K w` dropped → rejected (`missing_key`).
- `duplicate_key`: first key `1B1r1/R3p/2k2/2P1P/2B1K w` duplicated → rejected (`duplicate_key`).

## Failed candidate rules and concrete counterexamples

Two natural candidate rules fail on `a3-Nc3.txt.gz`:

1. **`always_queen_promo`** ("whenever a pawn promotion to Queen is legal, choose a Queen promotion"):
   - Triggered on `37,133` states; matched `9,641`; missed `27,492`.
   - Counterexample: `1N1Q1/k1PP1/p4/P4/KQB1R w` — predicted `(17, 22, 4)` (c4–c5=Q), stored `(21, 10, 0)` (Nb5–a3, which is a Knight terminal move and precedes Pawn moves in canonical order).
2. **`lex_first_mate1`** ("whenever checkmate-in-1 is legal, choose the lexicographically smallest `(from, to, promo)` checkmate-in-1"):
   - Triggered on `78,467` states; matched `55,225`; missed `23,242`.
   - Counterexample: `1N1Q1/5/4p/1k1BP/R3K w` — predicted `(23, 5, 0)` (Qd5–a2#), stored `(8, 14, 0)` (Bd2–e3#, a Bishop mate that precedes Queen moves under `N < B < R < Q < K < P`).

## Proposed test on a second branch

Freeze the rule modules (`board5x5.py`, `policy_local.py`, `policy_closure.py`) without changing any code or piece ordering, and test them on two held-out branches listed in `research/solve/mini/README.md`:

1. **Same colour (White to move): `1.a3 Nxa3`** (`635,978` states, SHA-256 `6a779181c1d07a44a6eb19b5ce293352a4addfa0299eadf0cb5796b901480f9f`) — tests whether the `N < B < R < Q < K < P` terminal rule and strict/table closure rules keep >90% match rate and >10× policy compression on a 3.9× larger branch where Black has already captured a pawn.
2. **Opposite colour (Black to move): `1.Na3`** (`765,772` states, SHA-256 `44ad6352e4d20f6535daf75dddb5e6e4f3ffe5ce4e2982c12ed8f659dbb39955`), with `board5x5.py` generalized symmetrically to `turn == 'b'` — tests whether the same canonical piece order and closure hierarchy hold for Black's defensive policy.

Both tests should require exact 100% replay in a fresh decoder process and measure whether the ~3.6% exception rate on `1.a3 Nc3` comes predominantly from 5-man table boundary moves (where a legal move enters a losing ≤5-man position without table lookup).
