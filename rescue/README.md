# Rescue of the count project, state of 29 December 2026, 08:05; saved 2 January 2027

All runs stopped on 29 December at about 08:05 (usage limit of the account, later a restart of the machine). Nothing ran between then and 2 January.
Nothing in this folder is a finished new bound. The proved bounds are still those on `main`: upper bound 9.896e44 (`reachable_card_joint`), lower bound 1.692e30 (`reachable_card_lower`),
and the lower bound 2.189e34 (`reachable_card_lower_region`), which is on `main` too.

## Branches merged here
| Line of work | Last commit | Content |
|---|---|---|
| r6 | adc2819 | evaluation of the first sum (S1) and of castling, certificates of five machines |
| r6e | 02bb5ca | stage B (new second sum, en passant), stage C (checking pawns apart): theory and generated modules |
| r6j | a71c3c5 | joining module, script for a complete build |
| r6t, r7t | 51532c4, b2281b5 | table theorems: r6t finished (also on GitHub as a branch), r7t for stages B and C |
| low2 | 7aae704 | lower bound by windows, extension to 40 families, start of the theory with pawns |
| r5 | 4f13b3c | one prototype file |
The merged tree has not been compiled as a whole. At the tip of low2 `RegOne` and the old family files do not build; use 9e811b0 for the theorem 2.189e34.

## Complete (accepted by the Lean kernel)
- r6: theory, all five certificates (R7C*), castling pairs (349), first sum for 1212 of 1806 king pairs (sum times 4: 4.626e44), old second sum for 199 of 1806 pairs (no longer needed for stage B).
- r6t: the six table theorems of the present machines. r6j: `Chess.R7.hy`.
- r6e: the theory of stages B and C (home rank lemma `reachable_home`, certificate theory for 13 types, assembly) relative to the open tables and certificates below.
- r7t: table theorem of stage C (`tablePE`, `tablePI`; axioms propext, Classical.choice, Quot.sound).
- low2: openings as programs, 40 families, frames, sums; region theorem with pawns as walls up to `WalSum`, `WalCont`.

## Open
| Part | State |
|---|---|
| First sum | 37 modules of row 5 to 7 (R7S55I to R7S77I). **R7S55I stops at the driver's memory limit**: it needs about 4.1 GB, the limit is 4.0. Start with `LIM=5`, one process, or split the module |
| Stage B, table | 60 modules open in `logs/tableT8` (order.txt minus done.txt), last module `R8Tab` |
| Stage B, en passant and second sum | 827 modules open for R8All, E7All, R8Final: certificate P up to block 33 of 36 of its first part, Pt, F2, J2, then all pairs. PROJECTED about 35 CPU hours |
| Stage C, machines | machine I generated but withdrawn (rounding makes single pairs 7 to 11 percent too large), machine E not finished. Constants h, hB are final. Generator: `tracks/r6/s2` (runC.sh, runE.sh) |
| Stage C, runs | nothing started (certificates 12 h, main runs 6 h, pawn runs 3 h, PROJECTED) |
| Lower bound 6.18e36 | counted by program, not proved. Missing: RegC7* (windows with 7 men), tables RegQ15*, values RegV13n13*, RegV15n11 to n13, sums RegS* |
| Lower bound with pawns | 37 modules WalC* generated, not compiled |
Projected bounds: stage B about 7.93e44, stage C about 7.75e44. Not proved.

## How to resume
1. Lean 4.37.1 in /home/claude/toolchain. The scripts contain fixed paths under /home/claude: make one worktree for each line of work (the list of links and the archives `base-*` also expect wt-r3 at branch r5 and wt-dc at 08c31db), for example
   `git worktree add /home/claude/wt-r6 adc2819`, `wt-r6e 02bb5ca`, `wt-r6j a71c3c5`, `wt-r6t 51532c4`, `wt-r7t b2281b5`, `wt-low2 7aae704`.
2. `rescue/restore.sh /home/claude` unpacks compiled results into these worktrees and the research data into /home/claude/r3 and /home/claude/work. Single parts: `rescue/restore.sh /home/claude r6-S1-row3 links`.
   Copy `rescue/logs/r6/*` (after `xz -d r7.steps.xz`) to wt-r6/.lake/build and `rescue/logs/r6e/*` to wt-r6e/.lake/build: r7.json and e7.json hold the checksums with which the drivers decide what is done.
   Copy rescue/reports/*.md, rescue/data/* to /home/claude/r3.
3. Programs: compile again from the sources beside them (list in `archives/not-included-programs.txt`). Third-party sources are not included: nanoda_lib (commit 3a3b9bb), lean4export, and the repositories in /home/claude/ref.
   **Not included: the compiled files of wt-r6t** (6.0 GB, finished table theorems; the sources are on main). 463 links of wt-r7t and 448 of wt-r6j point to them, so build r6t first (driver in research/r6t, several CPU hours) before the stage B table or the final assembly.
4. Tables: `tracks/tableT8/restart.sh`. First sum: `LIM=5 research/r6/start.sh` in wt-r6. Stages B and C: `research/r6/super9.sh` in wt-r6e (also handles wt-r6).
   Use one process for the first sum; two Lean jobs of this size do not fit into 8 GB.
5. Look at progress with `python3 research/r6/prog.py` (wt-r6) and `python3 research/r6/runep.py -n R8All E7All` (lists open modules, starts nothing).

## Folders
`reports` notes and reports of every part, draft of the new paper section (`paper7/section.tex`, numbers open); `logs` run logs; `data` frozen data of the machines and tables;
`olean` compiled evaluation results; `archives` research tracks with generators, intermediate data and logs; `SHA256SUMS` for all parts.
The test positions in `bench` come from J. Tromp's ChessPositionRanking (MIT license).
