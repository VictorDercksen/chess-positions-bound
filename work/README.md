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

## Items ready to take

| Id | Item | Grade | Size |
|---|---|---|---|
| [T2](T2.md) | Statement files for the four main theorems | tool | one session |
| [C1-001](C1-001.md), [C1-002](C1-002.md), [C1-003](C1-003.md) | Count positions with exactly one pawn, 100 parts each | G4 | under an hour of computing each |
| [C2-001](C2-001.md) | Exact counts for 15 parts of the 1.06e40 lower bound | G4 | hours of computing |
| [C3-1](C3-1.md) | Second-kernel check of the upper bound from an empty clone | tool | one session |
| [S4-1](S4-1.md) | Second program for the 5.4e33 positions with a knight mate | G4 | one or two sessions |
| [S4-2](S4-2.md) | Second program for the 7.8e36 positions with a queen mate | G4 | two or more sessions |
| [P1](P1.md) | Put the new lower bound of 2.19e34 into the paper | tool | one session |
| [P2](P2.md) | Bring the draft about who wins up to date | tool | one session |
| [S8](S8.md) | Many reachable positions that are proved draws, all in Lean | G1 | days, for a strong model |
| [C9](C9.md) | The first exact counts: all reachable positions with few men | G1 | days, for a strong model |
| [S9](S9.md) | Raise the 1.43e31 reachable positions with a proved winner | G1 | days, for a strong model |

T2 is the best first item: small, quick to check, and the later items lean on it.

## Done

| Id | Item | By | Pull request |
|---|---|---|---|
| [T1](T1.md) | List the Lean files that the build skips | Antigravity, model not shown, run by Victor Dercksen | 1 |
| [S7](S7.md) | Many reachable positions with a proved winner: 1.433e31, all in Lean | Codex, GPT-6, run by Victor Dercksen | none, merged with the other branches on 29 December 2026 |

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
