# builds ChessBound/WalEnd.lean from RegEnd.lean (classes with pawns as walls)
import sys; sys.path.insert(0,'/home/claude/r3/tracks/low2')
from wal import *
s=open('ChessBound/RegEnd.lean').read()
opg=conv(seg(s,"/-- An opening for a frame: a position","def pW (ps"))
i=opg.index("  have hsp : ∃ o"); j=opg.index("  have hA9 :=")
opg=opg[:i]+'''  have hsp : ∃ o, o ∈ wins f.G.ns ∧ men F9 (cw (wlG f.G) o) ≤ cap (wlG f.G) c o := by
    have := O.sp
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at this
    obtain ⟨o, ho, h1, h2⟩ := this
    refine ⟨o, ho, Nat.le_trans ?_ h1⟩
    refine List.countP_mono_left fun s hs h3 => ?_
    cases h4 : Nat.beq (fldN N9 s.val) 1 with
    | false => rfl
    | true =>
      have : b9 s = none := h9.mem.none (Nat.eq_of_beq_eq_true h4)
      rw [hoff s (h2 s hs), this] at h3; cases h3
'''+opg[j:]
opg=rep(opg,[("structure Opg (P","structure Opn (P"),("theorem Opg.reach {f","theorem Opn.reach {f"),("(O : Opg P f","(O : Opn P f"),("(hf : f.Ok t)","(hf : FOk f t)"),
("  nop : (allSq.all fun s => !(f.G.A0 s).testBit 1 && !(f.G.A0 s).testBit 7) = true\n","  pch : pch f.G.A0 = true\n"),
("decide (cntN N9 o ≤ c) &&\n    (cw wl o).all","decide (cntW (wlG f.G) N9 o ≤ cap (wlG f.G) c o) &&\n    (cw (wlG f.G) o).all"),
("  simp only [Frame.ckT, Bool.and_eq_true] at hT","  simp only [ckT, Bool.and_eq_true] at hT"),
("refine tot_of (nop_of h.mem O.nop) (nop_of hmem O.nop) fun g h0 h1 h7 => ?_","refine tot_ofW h.mem hmem O.pch fun g h0 h1 h7 => ?_"),
])
rc=conv(seg(s,"/-- The members of the class occur. -/","/-- Kings and the number of white men"))
PW=("    simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, false_or] at this\n    have h3","""    simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, false_or] at this
    have h26 : ∀ x ∈ [6, 12], (2 : Nat).testBit x = false ∧ (128 : Nat).testBit x = false := by decide
    rcases this with (this | this) | this
    rotate_left
    · rw [this]; exact (h26 x hx).1
    · rw [this]; exact (h26 x hx).2
    have h3""")
rc=rep(rc,[("theorem Cls.reach {C","theorem reach {C"),("(hF : C.Ok c m o1 o2)","(hF : COk C c m o1 o2)"),("(hf : C.f.Ok t)","(hf : FOk C.f t)"),("(O : Opg P","(O : Opn P"),("simp only [Frame.ck, Bool","simp only [ck, Bool"),
("∀ x ∈ [1, 6, 7, 12], (C.f.G.A0 s).testBit x = false := by","∀ x ∈ [6, 12], (C.f.G.A0 s).testBit x = false := by"),PW,
("∀ x ∈ [1, 6, 7, 12], (4290","∀ x ∈ [6, 12], (4290"),
])
i=rc.index("  -- no pawns\n"); j=rc.index("    have dis : ∀ x, gWn x")
rc=rc[:i]+'''  have pc := pawn_ccod hm hF.pch
  have npc : cg b (fun x => x == 1 || x == 7) allSq = npw C.f.G.A0 := by
    apply List.countP_congr
    intro s _
    have := pc s
    simp only [Bool.or_eq_true, beq_iff_eq, this.1, this.2]
  have hmen : men b allSq = C.pm.NW + C.pm.NB + 2 + npw C.f.G.A0 := by
    have e : men b allSq = cg b (fun x => ((gWn x || gBn x) || (x == 6 || x == 12)) || (x == 1 || x == 7)) allSq := by
      rw [men_cg]
      apply List.countP_congr
      intro s _
      have h2 := ccod_V (b s) s
      generalize ccod (b s) s = x at h2
      have : ∀ x ∈ V12, gMan x = true ∧ ((gWn x || gBn x) || (x == 6 || x == 12)) = true := by decide
      rcases h2 with h2 | rfl | rfl | rfl
      · simp [(this x h2).1, (this x h2).2]
      all_goals decide
'''+rc[j:]
rc=rep(rc,[("    rw [e, cg_add (fun x => rfl) (fun x h1 h2 => by\n","    rw [e, cg_add (g1 := fun x => (gWn x || gBn x) || (x == 6 || x == 12)) (g2 := fun x => x == 1 || x == 7) (fun x => rfl)\n      (fun x h1 h2 => by simp only [gWn, gBn, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega), npc, cg_add (fun x => rfl) (fun x h1 h2 => by\n"),
])
i=rc.index("  -- a window with few men"); j=rc.index("  have hAdm :")
rc=rc[:i]+'''  -- a window with few men
  have hsp : ∃ o, o ∈ wins C.f.G.ns ∧ men b (cw (wlG C.f.G) o) ≤ cap (wlG C.f.G) c o := by
    obtain ⟨h1, h2, h3, h4⟩ := hF.win
    have h5 : men b (cw (wlG C.f.G) o1) + men b (cw (wlG C.f.G) o2) = men b C.W := by
      have := h3.countP_eq fun s => (b s).isSome
      rwa [List.countP_append] at this
    by_cases h6 : men b (cw (wlG C.f.G) o1) ≤ cap (wlG C.f.G) c o1
    · exact ⟨o1, h1, h6⟩
    · exact ⟨o2, h2, by omega⟩
'''+rc[j:]
sz=seg(s,"/-- The data for the count. -/","/-- The kings of a member. -/")
sz=rep(sz,[("structure Cls.Cnt (C : Cls)","structure CntK (z : Sz) (C : Cls)"),("gs : g.Ok C.f.G.A0 (allD [] its)","gs : GOk z g C.f.G.A0 (allD [] its)"),("theorem Cls.size {C","theorem sizeK {z : Sz} {C"),("(hF : C.Cnt its g)","(hF : CntK z C its g)"),("Vs (Hh C.pm)","Vs (Hh z C.pm)"),("fun c st hI => stage1 hI","fun c st hI => RegW.stage1 hI")])
tg=seg(s,"/-- The kings of a member. -/","\nend Chess.Reg")
tg=rep(tg,[("theorem Cls.tag {C","theorem tag {C"),("(hF : C.Ok c m o1 o2)","(hF : COk C c m o1 o2)",2),("(hf : C.f.Ok t)","(hf : FOk C.f t)",2),("simp only [Frame.ck, Bool","simp only [ck, Bool"),PW,
("theorem Cls.fin {C","theorem fin {C"),("(O : Opg P","(O : Opn P"),("C.reach hF S","reach hF S"),("C.tag hF hf","tag hF hf")])
o=open('research/low2/walend_head.txt').read()+opg+'''structure COk (C : Cls) (c m : Nat) (o1 o2 : Nat) : Prop where
  prm : (C.pm.prs.all fun p => Nat.ble (p.1 + p.2) m && Nat.ble 1 p.1 && Nat.ble 1 p.2) = true
  num : C.pm.NW + C.pm.NB + 2 + npw C.f.G.A0 + 17 ≤ (reg C.f.G.ns).length + c
  win : o1 ∈ wins C.f.G.ns ∧ o2 ∈ wins C.f.G.ns ∧ (cw (wlG C.f.G) o1 ++ cw (wlG C.f.G) o2).Perm C.W ∧
    C.pm.U ≤ cap (wlG C.f.G) c o1 + cap (wlG C.f.G) c o2 + 1
  kin : (allSq.all fun s => s == C.f.wk || s == C.f.bk || Nat.beq (Nat.land (C.f.G.A0 s) 4290) 0 ||
    C.f.G.A0 s == 2 || C.f.G.A0 s == 128) = true
  pch : pch C.f.G.A0 = true
  kne : C.f.wk ≠ C.f.bk
  mat : 4 ≤ C.pm.d.tw ∧ 2 ≤ C.pm.d.rw ∧ 4 ≤ C.pm.d.tb ∧ 2 ≤ C.pm.d.rb

'''+rc+sz+tg+open('research/low2/walend_tail.txt').read()
open('ChessBound/WalEnd.lean','w').write(o)
