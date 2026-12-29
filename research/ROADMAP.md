# Two results that would finish the project

Research priorities from 29 December 2026. The [solve programme](solve/PROGRAMME.md)
and [count plan](EXACT_PLAN.md) give the experiments. Use [the work index](../work/README.md)
on main for assignments. Existing claims and acceptance tests stand.

| Question | Decisive evidence under the repository rules | Next experiment |
|---|---|---|
| What is the value of the initial position? | One specified win, or a proof of non-loss for **both** colours from `initial` | Replay a strategy from the root, keeping every unanswered reply visible |
| How many positions are reachable? | One explicit integer and a bijection between its indices and all reachable positions | Prove a dense opening class exactly and combine disjoint counts without losing the remainder |

These goals share legal moves and representations. Neither depends on completing
the other. A strategy may omit alternative moves by the side it controls. A
reachability count must include every position accessible by any legal play.
Do not use a strategy graph to bound reachability from above.

## Decide what to work on

When both programmes have capacity, run the first experiment on each side in
parallel. Within a programme, give the next free run to the earliest unresolved
question in this table. Keep independent checks and existing commitments.

| Priority | Solve | Count |
|---|---|---|
| First | S10, audit both opening obligations. S11, prove a reusable defensive rule. | C10, attack the full home-pawn class. C9, extend the sparse class through four men. |
| Next | S12, compress a checked 5×5 policy. Test the same method on unseen branches and larger boards. | C11, combine exact classes with bounds on the remainder. Test the first pawn move and first capture separately. |
| Scale | Close an entire 8×8 branch against all required replies. Repeat at its parent. | Split the largest unresolved class by a proved obstruction or construction. Repeat until the certified gap is zero. |

S8 is a source of candidate safe regions. Test whether a strategy can enter them.
S9 and the census remain useful for developing winning leaves. Prefer a result
which removes a recorded open obligation to a larger count of unrelated mates.
A stronger global bound remains valuable even when it comes from a different
partition. Never add overlapping families.

## What each run should report

Keep the record with the experiment. Name the commit, rule set, exact input or
digest, evidence grade, commands, resource limits, elapsed time, peak memory
when available, and the strongest attempted counterexample. Include failed
runs and interrupted runs. Reproduce a baseline on the same inputs before
claiming an improvement.

* **Solve.** Give the root position, protected colour, policy, depth or budget,
  every unresolved boundary state and its incoming edges, certificate bytes
  and independent replay cost. A change of policy changes the obligations.
  Compare like with like. A zero boundary matters only after closure is checked.
* **Count.** Give each class predicate and its parent, the proof of disjoint
  coverage, lower and upper integers with grades, and the residual gap.
  Descendants replace their parent. Count only once at a common cut of the tree.

At review, retain a method if it discharges an obligation, reduces a certified
gap, or improves replay cost on a fixed test without losing coverage. Otherwise
publish the smallest failure and change the hypothesis before a larger run.
Sample percentages, raw search volume and the number of agents are diagnostics.
There is no defensible percentage complete for either final proof.

## Final checks

Use the trusted definitions from [Rules](../ChessBound/Rules.lean) and
[Game](../ChessSolve/Game.lean). For each final claim, export its fixed
statement from clean main, compare the solution from a clean checkout,
and report the permitted axioms and the deciding run as in [AGENTS](../AGENTS.md).
For the count, independently reconstruct the integer from the partition.
For the game, independently replay the choices and all required responses.
Keep the result tied to the exact rules checked. No deadline implies a proof.
