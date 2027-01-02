# Track "low2": a larger lower bound in Lean
Started 2026-12-29 00:05. Working tree /home/claude/wt-low2, branch low2.
## Plan (hour 1)
Tempo men on squares next to the kings (as V0), region of 4x4 windows, at most 6 men in a window, at most 3 bishops per square colour,
all placements connected by quiet moves (kernel check with one bit per labelled placement). See below for measurements.

## Decision (29 Dec): the region theorem is feasible
Labels: COMPUTED (C++ or Python, exhaustive), KERNEL (Lean test file, not yet connected to chess), SAMPLED, OPEN.
### Class G (for one ordered king pair on one side of the board, for example a1, a8; 8 such pairs)
28 men, no pawns. White king a1, black king a8. b1, a2, b2 and b8, a7, b7 hold men that do not attack the king next to them.
No black knight on c2, b3, no white knight on c7, b6. White queen or rook on b1 with c1 empty, or on a2 with a3 empty; same for Black (b8/c8 or a7/a6).
Material: each side Q, 2R, 2N, both bishops, at least 8 of Q, R, N; at most 4 bishops of each square colour in all. One of the windows e1-h4, e5-h8 holds at most c = 7 men.
### Proof plan
1. Tempo as in LowTempo (two fixed tempo men), so colours of the other men do not matter and quiet moves can be reversed.
2. Region R = files d to h and c3 to c6, 44 squares, union of 4x4 windows; each new window adds a full strip of 4 squares (2 dark, 2 light) or nothing.
3. Window lemma: at most 7 men in a 4x4 window, at most 4 bishops of a colour: ALL placements connected, no exceptions.
4. Travel to the next window with a chosen man; leaf strips are filled square by square (bishop of the colour, else another man), then induction on the windows.
5. Men on the other 12 squares go to R directly; exchange of the neighbours behind a shield (as L4 of V0); change of the tempo man.
6. Openings with pawns about to promote; the promoted kinds are parameters.
### Checks
- COMPUTED win4.cpp: up to 6 men, 124 contents, up to 4 bishops of a colour, all placements: always one component. 7 men: 33 contents finished (run stopped), all one component.
- COMPUTED win52.cpp: the 7-men case split into runs with 2 fixed and 5 free men: 59 of 60 contents pass in 13803 runs; the remaining content (4 + 3 bishops only) fails with two dark bishops as fixed men; other choice of the fixed men not run yet.
- COMPUTED travel.py: step 4 always possible for (c 7, bishops 4) and (c 6, bishops 3); fails for (c 6, bishops 4).
- KERNEL t/K2.lean, K6.lean: one run = numbers of 2^20 bits, 8 sweeps: about 0.2 s CPU, peak 545 MB with -M 1500, one thread, Elab.async false. The first file with 18 theorems in parallel elaboration exceeded 1500 MB.
- SAMPLED mc.py, mc2.py: sizes, see hand back. Statistical error 1 to 3 percent.
### OPEN
Exchange of neighbours and openings are not programmed; opening games to the far corners have not been searched; counting formula in Lean not written.

## Log
- 01:09 PROVED IN LEAN (branch low2): region theorem `Chess.Reg.region` (RegMain.lean): all boards with the same men on a region of 4x4 windows are connected, if one window has at most c men and there are at most m = c - 3 bishops of each square colour. Hypothesis HW c m (contents of one window). Independent of the squares of the kings and of the number of men.
- 01:15 `Cont` for 1132 checks (c = 6, m = 3), about 0.15 s CPU for each check. chain.sh compiles modules, restartable.

## First complete theorem (29 Dec, 02:51), commit 15036b2 on branch low2
PROVED IN LEAN: `Chess.reachable_card_lower_region` (ChessBound/RegOne.lean): an injection from Fin 21894940609163855688761132182836480 (2.189e34) into the reachable positions.
Axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide, Rules.lean unchanged. leanchecker: see lcheck.log.
### The family
White king a1, black king a8, 14 white and 14 black men, no pawns, no rights, either side to move (factor 2). Hostile men next to the kings are allowed (b1, a2: knight, bishop; b2: knight, rook; the same for Black).
Tempo man: own queen or rook on b1 with c1 empty, or on a2 with a3 empty; the same for Black. White has at least 3 queens, 2 rooks, 2 knights, Black at least 2, 2, 2
(the opening promotes the pawns of the files a and b to queens). One or two bishops of each side on each square colour, at most 3 of a colour in all.
On c2, b3 only white queens, rooks, knights or nothing; on c7, b6 the same for Black. At most 13 men in the windows e1-h4 and e5-h8 together.
Exact size (count1.py, count2.py, gencount.py agree for the variant with all contents of c2, b3, c7, b6): variant "x" = 10947470304581927844380566091418240 boards.
### Files (ChessBound/), 7746 lines of theory, generated files not counted
RegBase, RegBits, RegWin, RegReg, RegTree, RegMain (region theorem) | RegCont, RegC6* (window contents) | RegTidy, RegFull, RegExch, RegCanon, RegFast (boards of a frame; nothing depends on the kings' squares) |
RegProm, RegFam (promotions with free kinds, opening) | RegMny, RegCount, RegGen, RegGen2, RegH, RegTab, RegEnd, RegSum (count) | per frame RegA, RegAk | per family RegG, RegO, RegI, RegV*, RegY, RegZ | tables RegQ13*.
### Times (wall clock, other jobs running)
Window contents 1132 checks: 11 min. Frame: under 2 min. Opening of 812 plies: 131 s. Value: 3 parts, 7.6 min. Everything else: seconds.
### Next, sizes computed with est.py (not proved, positions for one king pair, all contents of the four squares, windows up to 7 men, bishops up to 4)
| white men | 12 or 16 | 13 or 15 | 14 | sum of all five |
|---|---|---|---|---|
| positions | 1.34e35 | 1.98e35 | 2.24e35 | 8.9e35 |
8 king pairs: 7.1e36. The numbers for 15 and 16 follow from 13 and 12 by exchange of the colours.

## Correction (29 Dec, 04:01)
Commit 15036b2 does not build from source: genframe.py overwrote ChessBound/RegH.lean (value theory) with the generated frame H. The compiled theorem came from the correct source.
Fixed in 9e811b0 (tag low2-2e34): RegH.lean restored, frames renamed RegFB to RegFH; RegMny and RegH recompiled, RegH.olean byte-identical to the old one. No full clean build done. Use 9e811b0 as the safe version.
Process rule: before 03:20 I ran python estimates and searches beside a Lean chain several times. Since then every job goes through one.sh (lock, nice 19, waits for 3 GB available).

## Extension, new parts (29 Dec, 03:20 to 04:30)
- RegProg.lean, PROVED: openings as programs. After a short game (15 to 20 plies, all captures) every man moves on its own; king walks, pawn moves, change of the tempo men, promotions with all four kinds at once, walks of men of unknown kind.
  All 12 promotions now have free kinds, so one opening per family is enough and no early kinds are fixed. An opening compiles in 8 s wall (before: 131 s).
- RegEnd.lean, PROVED: class of boards given by numbers only (`Cls.In`), `Cls.reach`, `Cls.size`, `Cls.fin`. RegImg.lean, PROVED: images of a class under symmetries of the board and exchange of the colours (`Cls.image`).
  So 3 values (12, 13, 14 white men for the kings a1, a8) serve for all 40 families. RegSum.lean, PROVED: `sum_fam` for any list of families with different kings or numbers of men.
- Needs for all families: each side at least 1 queen, 2 rooks, 2 knights, 4 queens and rooks together, 1 to 2 (later 3) bishops on each square colour.

## Ranking of further families (29 Dec, 05:05), nothing of this is started
Unit: one ordered king pair with all five numbers of men (8.0e35 positions with windows of 7, basic needs). ROUGH: factors from density 0.44, not sampled.
| family | extra units (now 8) | factor | new theory | machine | per hour of work |
|---|---|---|---|---|---|
| 1. kings on edge squares, own men on all 5 neighbours (corner and edge, edge and edge) | about 55 | about 7 | frame with a list of neighbours instead of 3 (RegCanon, RegExch use fixed squares); one new kind of value | 600 frames up to symmetry less than 100, each some minutes; openings 8 s | best |
| 2. one pawn left, on any of 48 squares, both colours (28 men) | about 40 to 50 | about 5 | pawn as a wall: windows avoid it, squares beside it become extra squares; openings leave one pawn | about 200 frames, 3 to 5 values for each type of square | second, multiplies with 1 |
| 3. kings in opposite corners (a1 h8 and images) | 4 | 1.5 | none, only a region, tables and values | hours | cheap, small |
| 4. 27 men | about 2.5 | 1.3 | none (five captures in the game) | 3 more values, 48 more openings | cheap, small |
| 5. empty squares beside the kings, line pieces stopped further away | unknown, perhaps 3 to 10 | | count with conditions on lines, new normal form | | high risk |
| 6. two or more pawns, 29 to 32 men | largest in principle | more than 10 | as 2, but the number of frames grows with the square | | after 2 |
