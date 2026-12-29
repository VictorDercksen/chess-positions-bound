import sys; sys.path.insert(0,'/home/claude/r3/tracks/low2')
from wal import *
s=open('ChessBound/RegCont.lean').read()
sc=seg(s,"/-- A placement of all men, put together","theorem cat_upd"); co=seg(s,"theorem cont_of","theorem fa_nil")
sc=rep(sc,[("theorem sat_cat {sl fr ps : List Nat} (hp : satB sl ps = true)","theorem sat_catW {zs sl fr ps : List Nat} (hp : satW zs sl ps = true)"),
("(h : Sat (masks fr (avo ps)) p) : Sat (masks (sl ++ fr) 0xffff) (cat ps p)","(h : Sat (masks fr (avo (zs ++ ps))) p) : Sat (masks (sl ++ fr) (avo zs)) (cat ps p)"),
("  obtain ⟨hl, hp⟩ := satB_iff.mp hp\n","  obtain ⟨⟨hl, hp⟩, hz⟩ := satW_iff.mp hp\n"),
("    refine ⟨h2.2.1, ffff_bit h2.1, fun j hj => ?_⟩","    refine ⟨h2.2.1, by\n      have h7 : ps.getD i 0 ∈ ps := by rw [getD_eq h1']; exact List.getElem_mem h1'\n      rw [avo_bit h2.1, List.contains_eq_mem, decide_eq_false (hz _ h7)]; rfl, fun j hj => ?_⟩"),
("    refine ⟨by rw [← hl]; exact h2.1, ffff_bit h16, fun j hj => ?_⟩","    refine ⟨by rw [← hl]; exact h2.1, ?_, fun j hj => ?_⟩\n    · have h3 := h2.2.1\n      rw [avo_bit h16] at h3 ⊢\n      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at h3 ⊢\n      exact h3.1"),
("      rw [List.contains_eq_mem, decide_eq_false_iff_not] at h3\n      exact h3 this","      rw [List.contains_eq_mem, decide_eq_false_iff_not] at h3\n      exact h3 (List.mem_append.mpr (.inr this))"),
])
co=co.replace("theorem cont_of {sl fr","theorem cont_ofW {zs sl fr").replace("ordB sl fr","ordW zs sl fr").replace("chkE fr k","chkW zs fr k").replace("covB sl [] ","covW zs sl [] ").replace("covB.go (es","covW.go zs (es").replace("covB.go","covW.go").replace("Cont (sl ++ fr)","ContW zs (sl ++ fr)")
co=co.replace("0xffff","(avo zs)").replace("satB_iff","satW_iff").replace("satB ","satW zs ").replace("seedL fr","seedW zs fr").replace("seedL","seedW").replace("ordB","ordW").replace("sat_cat ","sat_catW ")
co=co.replace("(avo e.1)","(avo (zs ++ e.1))").replace("(avo e2.1)","(avo (zs ++ e2.1))")
co=rep(co,[("obtain ⟨g1, g2⟩ := satW_iff.mp h2\n        rw [List.length_append, List.length_append] at g1","obtain ⟨⟨g1, g2⟩, g3⟩ := satW_iff.mp h2\n        rw [List.length_append, List.length_append] at g1"),
("          rw [satW_iff]\n          refine ⟨h3, fun i hi => ?_⟩","          rw [satW_iff]\n          refine ⟨⟨h3, fun i hi => ?_⟩, fun x hx => g3 x (List.mem_append.mpr (.inl hx))⟩"),
("(satW_iff.mp he).1","(satW_iff.mp he).1.1"),("(satW_iff.mp h3).1","(satW_iff.mp h3).1.1"),("(satW_iff.mp g3).1","(satW_iff.mp g3).1.1"),
("  obtain ⟨g1, g2⟩ := satW_iff.mp h0\n","  obtain ⟨⟨g1, g2⟩, g5⟩ := satW_iff.mp h0\n"),
("    exact ⟨this.2.1, ffff_bit this.1, this.2.2⟩","    refine ⟨this.2.1, ?_, this.2.2⟩\n    rw [avo_bit this.1]\n    have h6 : i < (e0.1 ++ e0.2.2).length := by rw [g1]; exact hi\n    have h7 : (e0.1 ++ e0.2.2).getD i 0 ∈ e0.1 ++ e0.2.2 := by rw [getD_eq h6]; exact List.getElem_mem h6\n    rw [List.contains_eq_mem, decide_eq_false (g5 _ h7)]; rfl"),
("              simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,\n                List.mem_cons, not_or] at b1 ⊢\n              intro hm\n              rcases List.mem_or_eq_of_mem_set hm with hm | hm\n              · exact b1.2 hm\n              · exact b1.1 hm",
"              simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,\n                List.mem_cons, List.mem_append, not_or] at b1 ⊢\n              refine ⟨b1.1, fun hm => ?_⟩\n              rcases List.mem_or_eq_of_mem_set hm with hm | hm\n              · exact b1.2.2 hm\n              · exact b1.2.1 hm"),
("            rintro (h | h)\n            · rw [h7.1] at h; cases h\n            · exact hn h))","            rintro ((h | h) | h)\n            · rw [h7.1] at h; cases h\n            · exact hn h\n            · have h10 := h7.2.1\n              rw [avo_bit h16, h] at h10; cases h10))"),
("    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map,\n      List.mem_range, not_exists, not_and]\n    intro j hj\n    exact this.2.2 j (by omega)","    have h11 := this.2.1\n    rw [avo_bit h16] at h11\n    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or, List.mem_map,\n      List.mem_range, not_exists, not_and] at h11 ⊢\n    exact ⟨h11, fun j hj => this.2.2 j (by omega)⟩"),
])
o='''import ChessBound.WalWin

/-! # From the checks to contents of a window with a wall -/

namespace Chess.RegW
open Chess.Reg

def seedW (zs fr : List Nat) (e : Entry) : List (List Nat) :=
  if e.2.1.isEmpty then [e.2.2.map (2 ^ ·)]
  else e.2.1.map fun q => masks fr (avo (zs ++ (q.2 :: e.1)))

noncomputable def chkW (zs fr : List Nat) (k : Nat) (e : Entry) : Bool := chk fr (avo (zs ++ e.1)) (seedW zs fr e) k

/-- The cells are different, fit the types and are no walls. -/
def satW (zs ts ps : List Nat) : Bool := satB ts ps && ps.all fun x => !zs.contains x

theorem satW_iff {zs ts ps : List Nat} : satW zs ts ps = true ↔ (ps.length = ts.length ∧
    ∀ i, i < ts.length → ps.getD i 0 < 16 ∧ (dom (ts.getD i 0)).testBit (ps.getD i 0) = true ∧
      ∀ j, j < i → ps.getD j 0 ≠ ps.getD i 0) ∧ ∀ x, x ∈ ps → x ∉ zs := by
  rw [satW, Bool.and_eq_true, satB_iff, List.all_eq_true]
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]

def ordW (zs sl fr : List Nat) : List Entry → Bool
  | [] => false
  | [e] => e.2.1.isEmpty && satW zs (sl ++ fr) (e.1 ++ e.2.2) && e.1.length == sl.length
  | e :: es => !e.2.1.isEmpty && ordW zs sl fr es && satW zs sl e.1 && e.2.1.all fun q =>
      decide (q.1 < sl.length) && (es.map (·.1)).contains (e.1.set q.1 q.2) &&
      decide (q.2 < 16) && stp (sl.getD q.1 0) q.2 (e.1.getD q.1 0)

def covW.go (zs : List Nat) (D : List (List Nat)) : List Nat → List Nat → Bool
  | [], ps => D.contains ps
  | t :: ts, ps => (List.range 16).all fun a =>
      !(dom t).testBit a || ps.contains a || zs.contains a || covW.go zs D ts (ps ++ [a])

/-- All choices of the fixed cells occur. -/
def covW (zs ts ps : List Nat) (D : List (List Nat)) : Bool := covW.go zs D ts ps

'''+sc+co+'''theorem fw_nil {zs fr : List Nat} : ∀ e, e ∈ ([] : List Entry) → ∃ k, chkW zs fr k e = true :=
  fun _ h => by cases h

theorem fw_cons {zs fr : List Nat} {e0 : Entry} {es : List Entry} (k : Nat)
    (h : chkW zs fr k e0 = true) (h' : ∀ e, e ∈ es → ∃ k, chkW zs fr k e = true) :
    ∀ e, e ∈ e0 :: es → ∃ k, chkW zs fr k e = true := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨k, h⟩
  · exact h' e he

/-- Contents without walls. -/
theorem contW_nil {ts : List Nat} (h : Cont ts) : ContW [] ts := by
  have : avo [] = 0xffff := by decide
  unfold ContW; rw [this]; exact h

end Chess.RegW
'''
open('ChessBound/WalCont.lean','w').write(o)
