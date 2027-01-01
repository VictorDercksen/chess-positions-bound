# Work items

One file is one item. The file defines the work. The GitHub issue with the same id says who holds it.

## Fields

| Field | Meaning |
|---|---|
| `id`, `title` | The id goes into the issue title, the branch name and the pull request |
| `programme` | `count`, `solve` or `tools` |
| `grade` | The evidence grade that an accepted result gets, see `AGENTS.md` |
| `status` | `open`: can be claimed. `reserved`: someone is on it already. `blocked`: an item under `needs_first` is missing. `done`: accepted |
| `base` | The branch to start from |
| `needs_first` | Items that must be done before this one |
| `inputs` | Files to read |
| `writes` | The only paths the pull request may touch |
| `paper` | `count` or `solve`: the paper that an accepted result belongs in. `none`: neither |
| `check` | The command that decides, run from the root of the repository |
| `accept` | What the check must show |
| `machine` | What it needs, measured where the item says so |
| `lease_days` | Days without a comment after which a claim lapses |
| `exclusive` | `true`: one holder at a time. `false`: several may try |

## Which question will the item answer?

The two finish conditions are a specified value at `Chess.initial` and a
bijection for **all** `Reachable` positions. They can be pursued independently.
Two new items stand ready in each programme. Suggested order:

| Order | Id | Question | What it gives |
|---|---|---|---|
| 1 | [S14](S14.md) | solve | One proof serves every mirror image. The draw of S11 in all four corners |
| 2 | [C12](C12.md) | count | The exact count with 31 men and all pawns at home, the first row that play enters from another row |
| 3 | [S13](S13.md) | solve | A large family of reachable draws in which both sides still play |
| 4 | [C13](C13.md) | count | The first exact row that is entered by a pawn move |

None of the four waits for another one, and their paths do not overlap. C9 goes
on beside them. Check the issue for an active claim first.

Prioritise a reusable defence over expanding the mate census when the goal
is to prove a defence. For C9, keep earlier counts and test the four-man boundary. Existing
claims, acceptance tests and scheduled runs stay in force. In a shared
library index add only the import named by your item and retain the others.

## All items ready to take

| Id | Item | Grade | Size |
|---|---|---|---|
| [C12](C12.md) | Exact count with 31 men and all 16 pawns at home, target 1,181,722,528 | G1 | days, for a strong model |
| [C13](C13.md) | Exact count with 32 men and one rook pawn a single step forward, target 135,743,823 | G1 | days, for a strong model |
| [S13](S13.md) | At least 2,249,754,624 reachable draws in which play goes on, behind a locked pawn wall | G1 | days, for a strong model |
| [S14](S14.md) | Symmetry of the game value, and the rook-pawn draw in all four corners | G1 | one to three sessions |
| [C2-001](C2-001.md) | Exact counts for 15 parts of the 1.06e40 lower bound | G4 | hours of computing |
| [C3-1](C3-1.md) | Second-kernel check of the upper bound from an empty clone | tool | one session |
| [S4-2](S4-2.md) | Second program for the 7.8e36 positions with a queen mate | G4 | two or more sessions |
| [P1](P1.md) | Put the new lower bound of 2.19e34 into the paper | tool | one session |
| [P2](P2.md) | Bring the draft about who wins up to date | tool | one session |
| [C9](C9.md) | The first exact counts: all reachable positions with few men | G1 | days, for a strong model |
| [S9](S9.md) | Raise the 1.43e31 reachable positions with a proved winner | G1 | days, for a strong model |

## Done

| Id | Item | By | Pull request |
|---|---|---|---|
| [T1](T1.md) | List the Lean files that the build skips | Antigravity, model not shown, run by Victor Dercksen | 1 |
| [S7](S7.md) | Many reachable positions with a proved winner: 1.433e31, all in Lean | Codex, GPT-6, run by Victor Dercksen | none, merged with the other branches on 29 December 2026 |
| [T2](T2.md) | Statement files for the four main theorems | Antigravity, model not shown, run by Victor Dercksen | 4 |
| [S4-1](S4-1.md) | Second program for the 5.4e33 positions with a knight mate | Antigravity, model not shown, run by Victor Dercksen | 5 |
| [C1-001](C1-001.md) | Count positions with exactly one pawn, batch 1 of 20 | Antigravity, model not shown, run by Victor Dercksen | 6 |
| [S10](S10.md) | Audit the 8×8 opening for both sides | Codex, GPT-6, run by Victor Dercksen | 11 |
| [S12](S12.md) | Compress the tracked 5×5 policy and replay every choice | Antigravity, model not shown, run by Victor Dercksen | 17 |
| [C1-002](C1-002.md) | Count positions with exactly one pawn, batch 2 of 20 | Antigravity, model not shown, run by Victor Dercksen | 18 |
| [C1-003](C1-003.md) | Count positions with exactly one pawn, batch 3 of 20 | Antigravity, model not shown, run by Victor Dercksen | 19 |
| [C10](C10.md) | Exact count with 32 men and all 16 pawns at home: 25,452,174, all in Lean | Codex, GPT-6, run by Victor Dercksen | 12 |
| [C11](C11.md) | Add counts and bounds across a split, with the remaining class kept as a condition, all in Lean | Codex, GPT-6, run by Victor Dercksen | 23 |
| [S8](S8.md) | Many reachable positions that are proved draws: 124,513,533,086,349,624, all in Lean. Except for the 7,224 with two kings, all are stalemates of one pattern | Codex, GPT-6, run by Victor Dercksen | 26 |
| [S11](S11.md) | A defence that other positions can use: Black's king on a8 draws against the white king and a lone a-pawn, with a proved test, all in Lean | Codex, GPT-6, run by Victor Dercksen | 29 |

## Next decisions

* After S10, attempt a conditional proof for one legal 8×8 opening branch.
  Record every leaf and its proof. Move up one ply only when the strategy
  can choose that branch or all necessary siblings are covered. One
  non-loss result at the start still leaves two possible outcomes.
* After S12, freeze the method and test a second branch. Require checked
  closure before claiming any draw. Compare explicit and symbolic proof
  sizes across 5×5, 5×6 and 6×6 under documented rules.
* C12 and C13 take the next two rows after C10. C13 covers only 4 of the 64
  squares on which a single moved pawn can stand. After it, choose between
  the 12 squares with a free rook (7,151,877,106 positions by a search, G5)
  and the 48 with a free king, which nobody has counted. Combine rows only
  when they are disjoint, and publish the remainder.
* S13 asks for draws in which play goes on, which S8 did not give. In every
  new position of S8 Black is already stalemated, with the same two kings,
  black pawns on a2 and c2 and a white bishop on c3. After S13, measure
  whether a wall can be forced from any recorded position of S10.
* S14 carries S11 to the other corners and to exchanged colours. The leaf
  still accepts exactly three men and closes none of S10's open positions,
  which have at least 28. After S14, choose the next family from a recorded
  boundary, as stage 2 of `research/solve/PROGRAMME.md` asks.

## Later

These have no file yet. The live runs are on some of them until 4 January 2027, and others wait for an earlier item.

| Id | Item | Waits for |
|---|---|---|
| C3-2 | All 101 parts of the second-kernel check on GitHub's machines | C3-1 |
| C4 | Rebuild `r6t` from an empty clone, all files included. `low2` at 9e811b0 passed on 29 December: 320 files, 67 minutes | 4 January |
| C5 | The region method of `low2`, one item for each pair of king squares | 4 January |
| C6 | The next upper bound, one item for each king square | 4 January |
| C7 | A reachability rule that is exact on every small test board | a set of boards kept hidden from the contributor |
| C8 | A classification of positions with trapped pieces | research, no known route |
| S1 | Win certificates for the 4,331 undecided sample positions, in batches of 50 | 4 January |
| S2 | The open branches of 5x5 chess | 4 January |
| S3 | A program that finds draw certificates on the full board | 4 January |
| S5 | The 5x5 sets checked inside Lean | S2 |
| S6 | One certificate that covers very many drawn positions | research, no known route |

## Rules for items

- An item is one session of work, or one batch that finishes within its lease. Split anything larger.
- Two open items never write to the same path.
- `accept` names a result that a command or a second person can confirm. "Looks right" is not enough.
- Changes to this folder need Victor's review.

- When an item is accepted, the same commit sets its `status` to `done`, moves its row here, and adds a row to `paper/queue.md` if `paper` is not `none`.
