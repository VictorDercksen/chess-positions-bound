# Count all reachable positions

29 December 2026 · [Project roadmap](ROADMAP.md) · [Experiments](exact/REPORT.md)

## Final statement

Choose an explicit decimal natural number N. The G1 target in namespace
`Chess`, importing only [ChessBound.Rules](../ChessBound/Rules.lean) in the
challenge, is

    theorem reachable_card_exact :
        ∃ g : Fin N → {p : Position // Reachable p},
          Function.Injective g ∧ Function.Surjective g

Count the placement, side to move, four castling flags and the en passant
field exactly as recorded by the rules. Paths, move clocks and repetition
histories are absent. Preserve the target even when a pin prevents the
geometrically available capture. Never discard a position because an
optimal player would avoid it. A canonical symmetry representative needs
a proved multiplicity, including fixed points, rights and the opening.

## A partition with a remainder

Start with three disjoint predicates on positions.

* **Sparse.** At most three occupied squares. C9 in [PR #3](https://github.com/VictorDercksen/chess-positions-bound/pull/3)
  reports a G1 comparison for 3,895,474 positions at commit `80b6b15`.
  Reproduce with `research/few/check.sh` at that revision. Use the result
  in subsequent proofs only when its dependencies are available on main.
* **Dense.** Exactly 32 occupied squares, with a white pawn on every square
  of rank two and a black pawn on every square of rank seven. C10 targets
  this predicate with **all** surviving rights and both turns.
* **Rest.** The negation of their union. Keep this row even when its lower
  bound is zero. An exact subtotal for the first two rows leaves this open.

For each row A record `L(A) ≤ |Reachable ∩ A| ≤ U(A)` as integers and give
the proof grade and reproduction command for each side. A lower witness
constructs distinct reachable positions. An upper witness encodes every
reachable member injectively. The evidence for a combined claim cannot
exceed that of its weakest premise.

Split a parent only with a proof that its children cover it exactly once.
For example, split the rest by men count, then by the number and locations
of home pawns, material, rights and en passant. Split by **current state**.
Two games reaching the same state can have different first captures.
When a four-man count replaces the sparse row, remove those positions from
the rest. Never add the cumulative K = 3 and K = 4 counts.

For child bounds, retain `max(L(parent), sum L(child))` and
`min(U(parent), sum U(child))`. Use the global theorems in
[RegOne](../ChessBound/RegOne.lean) and [R5Final](../ChessBound/R5Final.lean)
at the root. Their constructions may overlap any new row. If a subtotal
is exact, subtract it from both global bounds (truncate the lower end at
zero) before using those bounds for the complement. An exact row alone
can leave the global gap unchanged.

## Milestones

| Stage | Acceptance test | Next decision |
|---|---|---|
| 1. Sparse and dense controls | Reproduce C9. For C10 prove that play cannot leave the dense class and return, then prove a bijection. Compare the count by rights as well as in total. | If methods disagree, publish the first state or bucket of disagreement. |
| 2. Composition (C11) | Give a reusable Lean proof for splitting a position predicate, combining bounds and assembling exact enumerations. Exercise it with an explicit complement. | Reject overlap, holes and reversed inequalities. Keep non-exact rows visible. |
| 3. Cross a boundary | Test exactly four men, including en passant and double checks. At the dense end separately test 32 men with one missing home pawn, and 31 with all pawns at home. | Account for every possible entry from outside a class. Report which entries remain undecided. |
| 4. Generalise | Freeze the proposed rule, test on unseen variants and on both 8×8 controls, then certify a new class using the same proof. | Repeated exceptions call for a stronger rule or a different partition. Success on samples cannot discharge a row. |
| 5. Close the remainder | Choose the unresolved row with the largest proved gap. Prove another exclusion or construction and recompute the total interval. | If the total gap stays fixed, identify which upper or lower witness must improve before scaling the run. |
| 6. Exact total | A complete disjoint cover has zero certified gap or a direct bijection covers all positions. Assemble the final theorem and independently reproduce N. | Compare the unrestricted statement above against clean main. |

## How to prove one row

An entry is the initial position if present, or the result of a legal
edge from a reachable position outside the row. Cut a game at its last
entry. The reachable part of the row is the forward closure of the true
entries under moves that stay inside. This is the entry argument in
[the exact experiments, T1](exact/REPORT.md). A quiet-move graph may
contain one-way paths. Do not assume a connected component can be entered
or traversed backwards.

For a proposed exact set, prove it covers every entry and is closed
under every internal legal move from its members. For the reverse inclusion,
give each member a legal path from a proved entry, or a predecessor with
strictly smaller natural rank until an entry is reached. A cycle of
predecessors proves no reachability. If classes depend on one another,
prove the inter-class order well-founded or certify the union together.
Rejecting candidates by material, last move, ordering or cages remains a
source of necessary tests. Their completeness is an open question.

## Baselines and failure cases

The existing dense search reports **25,452,174** states (G5 target) and
40,227 parity-compatible candidates without a last move. Rerun from the
repository root with

    g++ -O3 -std=c++17 research/exact/m0.cpp -o /tmp/chess-m0
    /tmp/chess-m0
    python3 research/exact/naive_m0.py

The Python run checks the first nine plies only. It cannot confirm the
full count. [The small-board tests](exact/REPORT.md) found unreachable
components even inside feasible material classes. [The frozen-rule tests](cegar/REPORT.md)
failed on held-out boards x4 and x5. Keep these as regressions and use
fresh boards for the next blind test. Identify false inclusions and false
exclusions separately. A bound used to stop a search is never evidence of
reachability.

## Earlier tracks and sources

The following notes preserve the original leads, including the citations
for constructions and counting algorithms. The former numerical milestones
remain useful records for bounds. The milestones above govern exactness.

We found no published rigorous lower bound for chess (searches of 26 December 2026, not exhaustive). For shogi, Shinoda (2008) and
Miyako, Kiya, Ono (2022) proved lower bounds by counting positions that match reachable patterns (cited in arXiv:2604.06189).

### Candidate methods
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
