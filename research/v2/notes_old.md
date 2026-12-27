# Track "v2": lower bound above 1e42 by a simpler main lemma
State: IN PROGRESS, 27 December 2026. No class above V1 is proved yet. (Labels: PROVED, COMPUTED, CONJECTURED, ESTIMATE.)
## Working notes
- ESTIMATE (mc1.cpp, mc2.cpp): class F (28 men, no pawns, no check, at most 4 bishops per square colour) has 1.37e42 members (both sides to move counted);
  both kings on the edge 5.2e41, one 6.7e41, none 1.8e41. With at most 5 / 6 bishops per colour 2.0e42 / 2.3e42.
- Idea (a), typed windows with a freely chosen region: works badly when strips are adversarial.
- Idea chosen: *skeleton* S = kings + first man on each of the 16 king lines (frozen). Open squares = squares between a king and the first man. Free windows = 3x4 windows without
  king, first man, open square, knight square. R = linked union of free windows. In samples R exists with a sparse window for 85/61/40 percent (0/1/2 interior kings).
- COMPUTED (wl2.cpp, wt.txt, clo4.cpp): Window lemma. In a free 3x4 window with at most 6 men and STRICTLY ALTERNATING moves; families Fam(pair) are closed under moving the window
  by one strip of 3 squares, whatever stands on the new strip, while one white and one black man (the pair) stay in the window. Holds for all pairs except two bishops of the same square colour.
  This replaces tempo men (L2) and region lemma (L3) together.
- ESTIMATE (e5.cpp): after moving other free men into R, all king lines whose first man is at distance >= 3 can be closed by own men of ANY kind in 64/37/21 percent of F.
- COMPUTED (pk2.cpp, pk2.txt): with at most 3 free bishops per square colour, the travelling window can park men one by one; together with an induction over a tree of windows this gives the
  Capacity lemma: linked region R of free windows with |R| squares (>=15), n <= |R|-7 men, base pair, one reserved man: every window of R can be reached with the pair, the reserved man and at most 2 more men in it.
- Plan of the proof: stage A (close every king line at distance <= 2, per skeleton), stage B (fill all neighbours of both kings, per pattern), stage C (walk of enclosed kings to a1, a8 = V0).
- COMPUTED (rt_bf.cpp, rt_pk.cpp; 0 failures): Region theorem. R = union of linked free windows (linked = 9 common squares), n <= |R|-7 men, d <= 4 dark and l <= 4 light bishops, a base pair (one white, one black man,
  not two bishops of one square colour, not two knights) in a sparse window in good position, t = max(0,d-2)+max(0,l-2) end windows that can be cut off one by one, each with a strip of 3 own squares.
  Then every remaining window can be reached with the base pair, a reserved man that was not parked in the t strips, and at most 2 more men in it. All moves strictly alternate, all states good for both sides to move.
  (With 3 bishops of a colour in 15 squares a reserved man cannot always be taken off a strip; this is why the t strips take the surplus bishops first.)
- COMPUTED (wlx.cpp, wtx.txt, clx2.cpp, rt_ext.txt): if a white man that has just left R can shuttle between two squares outside R (outside tempo), the window can travel with one black man alone and pick up a new
  white partner (0 failures except pairs of two bishops of one colour and cases with 4 bishops of one colour in 15 squares). So a man can leave R without any reserve in the window and without a capacity condition.
- COMPUTED (clx4.cpp, rt_pk2.cpp): if the window never holds more than 2 bishops of one colour besides the base pair, all families are closed, the parking checks have 0 failures and a new pair is formed at once,
  for ANY number of bishops in R. So no cap on bishops is needed in the region lemma.
- COMPUTED (walk.cpp 4): stages B2 and C (exchange of all neighbours for own men, walk of the enclosed kings to a1, a8) are verified for 18 classes of king pairs, both kings on the edge:
  a1e1 a1f1 a1g1 a1h1 a1h2 a1h3 a1h4 b1f1 b1g1 b1h2 b1h3 b1h4 b1a6 b1b8 b1c8 c1h3 c1a5 c1c8 (about 2.1e41 of the 1.37e42 positions of F, ESTIMATE). Main obstacle for the others: the knight squares of the kings
  are not allowed in free windows and cut the board, the capacity condition n <= |R|-8 fails.
- ESTIMATE (e7.cpp): with all conditions of the final definition the quiet class on the 17 verified king classes has about 1.07e41 members.
- FINDING: the walk to "a1, a8 up to symmetry" is not enough. The initial position is not symmetric, so mirror images of V0 (kings h1, h8 and so on) are not covered by Theorem V0. The kings must reach a1 and a8 themselves.
  The proof of V1 (tracks/lower section 6.2, phase E3 and F: "that is (a1, a8) up to symmetry") has the same gap. With the 18 classes above only 2 of 16 images of each pair are connected with (a1, a8).
- (27 Dec, 11:40) e1chk2.cpp: entering a window with at most 4 men, at most 3 bishops of one colour afterwards: 41688 cases, 0 failures (the earlier run had skipped some contents). Count of the 16 classes running (countB.log).
- Review: king steps of a king off the edge need more than 7 own Q, R, N; the walk is now restricted to kings on the edge. The exchange stage must also start from every subset of neighbours that are own men from the start (subs.cpp is being extended).
