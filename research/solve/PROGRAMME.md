# Solve from the initial position

29 December 2026 · [Project roadmap](../ROADMAP.md) · [Evidence and experiments](REPORT.md)

## What counts as a solution

Fix the game in [ChessSolve/Game.lean](../../ChessSolve/Game.lean). A win
means forced checkmate. Infinite play is drawn. For the final G1 challenge,
import `ChessSolve.Game`, open namespace `Chess` and prove **one particular**
conclusion below. The final comparison must say which one.

| Result | Type of the theorem |
|---|---|
| White wins | `Wins .white initial` |
| Black wins | `Wins .black initial` |
| Draw | `¬ Wins .white initial ∧ ¬ Wins .black initial` |

A disjunction that leaves the outcome unspecified does not solve the game.
Keep both win searches available. The first proof of non-loss eliminates one
outcome. It leaves two possibilities. By `WinsD.wins`, extra automatic draws
cannot create a forced win. A base-game draw thus survives such rules. A
base-game win would require a separate check against the proposed draw rules.

## Two different obligations at the root

For each colour c, try to prove `¬ Wins c.opp initial`. The two strategies
can disagree about which positions to enter.

* **White holds.** White may choose one legal first move. For that choice
  account for every Black reply. On later White turns supply a legal defence
  whenever a move exists.
* **Black holds.** Cover every legal White first move. Black may choose a
  different defence against each. A proof after a single White opening
  cannot settle this half.
* **A forced win.** Choose a winning move on the winner's turns. On the
  opponent's turns cover every legal reply, with at least one reply or an
  actual checkmate. Give a well-founded descent to mate. A cycle or stalemate
  cannot close a winning branch.

For non-loss, a position with no legal move needs a terminal check. The
protected side may be stalemated but may never be mated. Cycles are valid
only inside a verified safe set. A repeated position on one search line
does not discharge other exits.

## Milestones in proof order

| Stage | Deliverable | Decision |
|---|---|---|
| 1. Opening audit (S10) | Two partial strategy graphs from `initial`. Regenerate legal moves at every expanded node and record each missing continuation. | Reject dropped replies, illegal choices, fake terminal claims and conflated state keys. Keep the unresolved set explicit. |
| 2. Reusable defence (S11, S8) | Prove a rule for a whole family on 8×8. Supply a membership test with a soundness proof and use it from another position. | Measure how many actual boundary positions the rule closes. If none, keep the theorem and choose the next family from the boundary. |
| 3. Compress and generalise (S12) | Replace explicit choices on a fixed checked 5×5 branch by rules. Recheck all members. Freeze the method before a second branch. | Count predicate, move, exception and dependency costs. If a rule needs a large lookup table, charge for it. Test against ordinary shared subtrees. |
| 4. Closed branch on 8×8 | Starting from a legal opening prefix, prove non-loss for one side with no unproved leaves. Replay the prefix and the certificate. | Record the exact conditional claim. To move it one ply nearer the start, choose a move or cover all siblings according to whose turn it is. |
| 5. One half | Prove non-loss at `initial` for a named colour in Lean. | A win by that colour or non-loss for the other colour would settle the game. Keep searching both. |
| 6. Value | Obtain comparator acceptance for one of the three fixed types above. | Publish the root, proof dependencies and replay instructions. A direct win may finish before stage 5. |

Stages 1–3 can run concurrently. No particular small game or endgame is a
logical prerequisite. There is no demonstrated way to make stage 4 scale to
the initial position.

## What to build on

[Closed.lean](../../ChessSolve/Closed.lean) already proves `closed_safe` and
`closed_sound` for a list of choices and a certified `Leaf`. Start there.
The open problem is to discover strategies and check many choices together.
A symbolic region needs a defence legal for every member to which it applies.
Check every legal opponent reply against the union of regions or previously
proved leaves. Split on a counterexample. For a cycle of regions, prove
closure of their union together. Do not assume each region safe in turn.
The two non-loss proofs may use different unions.

Use [the 5×5 branch data](mini/README.md) as a replay benchmark. For 5×5,
5×6 and 6×6, first publish the starting array, promotion rules, special moves,
draw convention and independently checked move counts. Match side, task,
material and budget where possible. Report explicit states, edges, distinct
choices, encoded bytes, peak memory and checking time. Record table rebuild
cost and unfinished cases. The rule changes between variants make a single
extrapolation to 8×8 unreliable.

The [sample report](REPORT.md) measures tactical coverage. It gives no
distribution of positions forced by an opening strategy. Use the census
to find useful leaves and failures. Measure progress towards the start
by which named obligations have been discharged under a recorded policy.

## Existing commitments through 4 January 2027

Keep the live runs on their own branches. The previous short-term targets
are reproduced below for comparison. They are goals from the original
schedule, not acceptance criteria for solving 8×8. In particular the
draw-checker baseline predates `Closed.lean`.

| Target | Measure | Now |
|---|---|---|
| T1. 5x5 chess proved a draw | both closed sets accepted by the checker | 7 of 14 opening branches complete; 3 positions open below 1.a3 bxa3 |
| T2. Share of random legal 8x8 positions with a proved winner | share of the 10000 sample accepted by `solve` | 56.7%, target 65% or more |
| T3. Draws on 8x8 | a proved checker for closed sets, and random positions with a proved draw | one position by hand |
| T4. Certificates that cover many positions, for draws | a first theorem that decides a large class, for example locked pawn structures or material that cannot win | a side cannot lose to a bare king |
| T5. The paper | updated after every result | draft, public since 29 December 2026 in `paper/values/` |
