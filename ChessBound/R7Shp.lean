import ChessBound.R7Path
import ChessBound.R7Geo
/-!
# The path of a shape through the files with lines of `D`'s king
-/

namespace Chess.R7
open Count R5 R6

/-! ## Terms and cells -/

/-- The cell of `R5` with all kinds of contents. -/
def rc (p : Km) (e o w : Nat) (pw : Bool) : Cell :=
  match p with | .fr => .fr e o pw | .rr t => .rr t e o w pw | .ll t => .ll t e o w pw

theorem tp_em (p : Km) (e j : Nat) (A P Q : Nat → Nat) (i : Nat) : tpart p (.em e j) .e A P Q i = e * A i := by
  simp only [tpart, Tm.pw, Tm.c, Bool.false_eq_true, ite_false, cst]

theorem rc_em (p : Km) (e o w : Nat) (pw : Bool) (A P Q : Nat → Nat) (i : Nat) : cst (rc p e o w pw) .e A P Q i = e * A i := by
  cases p <;> rfl

theorem tp_of (p : Km) (e o w j : Nat) (pw : Bool) (A P Q : Nat → Nat) (i : Nat) :
    tpart p (.of o w j) .m A P Q i = cst (rc p e o w pw) .m A P Q i := by
  simp only [tpart, Tm.pw, Tm.c, Bool.false_eq_true, ite_false]
  cases p <;> rfl

theorem tp_pn (p : Km) (e o w j : Nat) (y : Sh) (hy : y = .w ∨ y = .b) (A P Q : Nat → Nat) (i : Nat) :
    tpart p (.pn e j) y A P Q i = cst (rc p e o w true) y A P Q i := by
  simp only [tpart, Tm.pw, Tm.sp, Tm.c, ite_true, Bool.false_eq_true, ite_false]
  rcases hy with rfl | rfl <;> cases p <;> rfl

theorem tp_wp (p : Km) (e o w j : Nat) (A P Q : Nat → Nat) (i : Nat) :
    tpart p (.wp e j) .w A P Q i = cst (rc p e o w true) .w A P Q i := by
  simp only [tpart, Tm.pw, Tm.sp, Tm.c, ite_true]
  cases p <;> rfl

/-- The first man on a line. -/
def lnC : Fl → Bool | .o => true | .g => true | _ => false

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat}

theorem passed_same {t i r : Nat} (h : rk R t i ≠ some r) : passed R t i r = passed R t i (r + 1) := by
  unfold passed
  cases hk : rk R t i with
  | none => rfl
  | some y =>
    have : y ≠ r := fun e => h (by rw [hk, e])
    simp only [decide_eq_decide]; omega

/-- Class at a king of the square `(f, r)` outside of its file. -/
theorem mcls_line {f r t : Nat} (hF : f ≠ F) (hl : lineOf F R f r = some t) :
    lnC (mcls u F R f r) = opn u F R (decide (F < f)) t (absd f F - 1) ∧ mcls u F R f r ≠ .h := by
  unfold mcls
  rw [ite_eq_right hF, hl]
  dsimp only
  cases opn u F R (decide (F < f)) t (absd f F - 1) with
  | false => simp [lnC]
  | true => by_cases h : t = 1 <;> simp [h, lnC]

theorem mcls_off {f r : Nat} (hF : f ≠ F) (hl : lineOf F R f r = none) :
    mcls u F R f r = if absd f F * absd r R = 2 then .h else .n := by
  unfold mcls; rw [ite_eq_right hF, hl]

/-- A square that is not a king's, seen from `M`'s king. -/
theorem km_trans (h : Shp u F R df dr) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8) (e o w : Nat) (h1 : u f r ≠ .o) (h2 : u f r ≠ .x) :
    Trans (rc (kmP F R f r) e o w (pawnRk r)) (u f r) (8 * n + enc (bet u F R f r)) (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (gy (u f r) e o w (lnC (mcls u F R f r))) := by
  have hk := h.king f hf r hr
  have hp := h.pawn f hf r hr
  by_cases hF : f = F
  · subst hF
    have off : R5.Off 0 (bet u f R f r) (bet u f R f (r + 1)) := by
      intro s _ hs; simp only [bet, ite_true, hs, ite_false]
    have hrR : r ≠ R := fun e => h1 (hk.2 ⟨rfl, e⟩)
    by_cases h3 : R < r
    · have b1 : bet u f R f r 0 = vert u f (R + 1) r := by simp only [bet, ite_true]; rw [ite_eq_right (by omega)]
      have b2 : bet u f R f (r + 1) 0 = vert u f (R + 1) (r + 1) := by simp only [bet, ite_true]; rw [ite_eq_right (by omega)]
      have := T_right (by decide : 0 < 3) n e o w (pawnRk r) (u f r) _ _ off (by rw [b1, b2]; exact vert_up u f R hr h3) ⟨h1, h2⟩ hp
      have e1 : lnC (mcls u f R f r) = bet u f R f r 0 := by
        rw [b1]; unfold mcls; rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ r < R)]; cases vert u f (R + 1) r <;> rfl
      rw [e1]
      unfold kmP; rw [ite_eq_left rfl, ite_eq_left h3]; exact this
    · have b1 : bet u f R f r 0 = vert u f r R := by simp only [bet, ite_true]; rw [ite_eq_left (by omega)]
      have b2 : bet u f R f (r + 1) 0 = vert u f (r + 1) R := by simp only [bet, ite_true]; rw [ite_eq_left (by omega)]
      have := T_left (by decide : 0 < 3) n e o w (pawnRk r) (u f r) _ _ off (by rw [b1, b2]; exact vert_down u f R h.hR (by omega)) ⟨h1, h2⟩ hp
      have e1 : lnC (mcls u f R f r) = bet u f R f (r + 1) 0 := by
        rw [b2]; unfold mcls; rw [ite_eq_left rfl, ite_eq_left (by omega : r < R)]; cases vert u f (r + 1) R <;> rfl
      rw [e1]
      unfold kmP; rw [ite_eq_left rfl, ite_eq_right h3]; exact this
  · unfold kmP
    rw [ite_eq_right hF]
    cases hl : lineOf F R f r with
    | none =>
      have := T_fr n e o w (pawnRk r) (u f r) _ _ (fun s hs => bet_same u F R hF (lineOf_none F R hs hl)) ⟨h1, h2⟩ hp
      have e1 : lnC (mcls u F R f r) = false := by rw [mcls_off hF hl]; split <;> rfl
      rw [e1]; exact this
    | some t =>
      obtain ⟨ht, h3, h4⟩ := lineOf_rk F R hF hr hl
      have off : R5.Off t (bet u F R f r) (bet u F R f (r + 1)) := fun s hs hst => bet_same u F R hF (h4 s hs hst)
      rw [(mcls_line hF hl).1]
      by_cases h5 : F < f
      · have hb := bet_right u F R h5 h3
        have := T_right ht n e o w (pawnRk r) (u f r) _ _ off (by rw [hb.1, hb.2]) ⟨h1, h2⟩ hp
        rw [hb.1] at this
        simp only [h5, ite_true, decide_true]; exact this
      · have hb := bet_left u F R (by omega) h3
        have := T_left ht n e o w (pawnRk r) (u f r) _ _ off (by rw [hb.1, hb.2]) ⟨h1, h2⟩ hp
        rw [hb.1] at this
        simp only [h5, ite_false, decide_false]; exact this

/-- The other king, seen from `M`'s king. -/
theorem kd_trans (h : Shp u F R df dr) (n : Nat) {r : Nat} (hf : df < 8) (hr : r < 8) (hu : u df r = .x) :
    Trans (cK (kmP F R df r)) .x (8 * n + enc (bet u F R df r)) (8 * n + enc (bet u F R df (r + 1))) 1 := by
  have hne : ¬(df = F ∧ r = R) := fun h1 => by have := (h.king df hf r hr).2 h1; rw [hu] at this; cases this
  unfold kmP
  by_cases hF : df = F
  · subst hF
    rw [ite_eq_left rfl]
    have hrR : r ≠ R := fun e => hne ⟨rfl, e⟩
    have off : R5.Off 0 (bet u df R df r) (bet u df R df (r + 1)) := by
      intro s _ hs; simp only [bet, ite_true, hs, ite_false]
    by_cases h1 : R < r
    · rw [ite_eq_left h1]
      apply T_dr (by decide) _ _ _ off
      simp only [bet, ite_true]
      rw [ite_eq_right (by omega), vert_up u df R hr h1, hu]; simp
    · rw [ite_eq_right h1]
      apply T_dl (by decide) _ _ _ off
      simp only [bet, ite_true]
      rw [ite_eq_left (by omega), vert_down u df R h.hR (by omega), hu]; simp
  · rw [ite_eq_right hF]
    cases hl : lineOf F R df r with
    | none => exact T_dk _ _ _ fun s hs => bet_same u F R hF (lineOf_none F R hs hl)
    | some t =>
      obtain ⟨ht, h1, h2⟩ := lineOf_rk F R hF hr hl
      have off : R5.Off t (bet u F R df r) (bet u F R df (r + 1)) := fun s hs hst => bet_same u F R hF (h2 s hs hst)
      dsimp only
      by_cases h3 : F < df
      · rw [ite_eq_left h3]
        apply T_dr ht _ _ _ off
        rw [(bet_right u F R h3 h1).2, hu]; simp
      · rw [ite_eq_right h3]
        apply T_dl ht _ _ _ off
        rw [(bet_left u F R (by omega) h1).2, hu]; simp

/-- `M`'s king. -/
theorem km_own (n : Nat) (_ : u F R = .o) :
    Trans .mk .o (8 * n + enc (bet u F R F R)) (8 * n + enc (bet u F R F (R + 1))) 1 := by
  have b0 : bet u F R F R 0 = true := by simp only [bet, ite_true, Nat.le_refl]; exact vert_nil u F R
  have b0' : bet u F R F (R + 1) 0 = true := by
    simp only [bet, ite_true]; rw [ite_eq_right (by omega)]; exact vert_nil u F (R + 1)
  apply T_mk
  · exact b0
  · simp [bet]
  · simp [bet]
  · intro s hs
    by_cases h0 : s = 0
    · subst h0; rw [b0, b0']
    · simp only [bet, ite_true, h0, ite_false]

/-- Weight at `M`'s king in the two forms. -/
theorem w_cls {W : Fl → Nat} (hW : W .g = W .o) (f r : Nat) :
    W (mcls u F R f r) = if lnC (mcls u F R f r) then W .o else W (if kmN F R f r then .h else .n) := by
  by_cases hF : f = F
  · have h0 : kmN F R f r = false := by unfold kmN; rw [hF]; simp [absd]
    rw [h0]
    unfold mcls; rw [ite_eq_left hF]
    cases (if r < R then vert u F (r + 1) R else vert u F (R + 1) r) <;> rfl
  · cases hl : lineOf F R f r with
    | none =>
      rw [mcls_off hF hl]
      unfold kmN
      by_cases h2 : absd f F * absd r R = 2 <;> simp [h2, lnC]
    | some t =>
      have h0 : kmN F R f r = false := by
        unfold kmN
        simp only [beq_eq_false_iff_ne]
        intro h2
        have := mul_two h2
        unfold lineOf at hl
        unfold absd at *
        split at hl
        · omega
        · split at hl
          · omega
          · split at hl
            · omega
            · cases hl
      rw [h0]
      have h1 := mcls_line (u := u) hF hl
      cases hm : mcls u F R f r with
      | h => exact (h1.2 hm).elim
      | n => rfl
      | o => rfl
      | g => exact hW
end

/-! ## Steps of a cell -/

/-- Terms for a man with factor `e` and weights `W` at `M`'s king; next state `j`. -/
def mnT (F R df dr e f r : Nat) (W : Fl → Nat) (j : Nat) : List Tm :=
  if f = F ∧ r = R then [.km j]
  else if f = df ∧ r = dr then [.kd j]
  else .of (W (if kmN F R f r then .h else .n)) (W .o) j :: (if pawnRk r then [if absd f F = 1 ∧ r = R + 1 then .wp e j else .pn e j] else [])

/-- Weight of the contents. -/
def gwt (u : Nat → Nat → Sh) (F R f r e : Nat) (W : Fl → Nat) : Nat :=
  match u f r with | .m => W (mcls u F R f r) | .o => 1 | .x => 1 | _ => e

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat} (h : Shp u F R df dr) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8)
include h hf hr

theorem step_em {t : List (List Tm)} {j j' e : Nat} (W : Fl → Nat) (hu : u f r = .e) (ht : Tm.em e j' ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStep ⟨kmP F R f r, t⟩ (u f r) j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1))) (gwt u F R f r e W) := by
  refine ⟨_, ht, rfl, fun A P Q => ?_⟩
  have := km_trans h n hf hr e 0 0 (by rw [hu]; decide) (by rw [hu]; decide) A P Q
  rw [hu] at this ⊢
  rw [rc_em] at this
  rw [tp_em]
  simpa [gwt, hu, gy] using this

theorem step_man {t : List (List Tm)} {j j' e : Nat} {W : Fl → Nat} (hW : W .g = W .o) (hu : u f r ≠ .e)
    (ht : ∀ tm ∈ mnT F R df dr e f r W j', tm ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStep ⟨kmP F R f r, t⟩ (u f r) j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1))) (gwt u F R f r e W) := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  by_cases h1 : f = F ∧ r = R
  · have hu1 := hk.2 h1
    refine ⟨.km j', ht _ (by unfold mnT; rw [ite_eq_left h1]; exact List.mem_singleton.2 rfl), rfl, fun A P Q => ?_⟩
    obtain ⟨rfl, rfl⟩ := h1
    have := km_own (u := u) n hu1 A (fun _ => 0) (fun _ => 0)
    simp only [gwt, hu1, tpart, Tm.pw, Tm.c, Bool.false_eq_true, ite_false, R5.mm, show ((Sh.o = Sh.m) = False) by simp, Nat.add_zero]
    exact this
  · by_cases h2 : f = df ∧ r = dr
    · have hu1 := hx.2 h2
      refine ⟨.kd j', ht _ (by unfold mnT; rw [ite_eq_right h1, ite_eq_left h2]; exact List.mem_singleton.2 rfl), rfl, fun A P Q => ?_⟩
      obtain ⟨rfl, rfl⟩ := h2
      have := kd_trans h n hf hr hu1 A (fun _ => 0) (fun _ => 0)
      simp only [gwt, hu1, tpart, Tm.pw, Tm.c, Bool.false_eq_true, ite_false, R5.mm, show ((Sh.x = Sh.m) = False) by simp, Nat.add_zero]
      exact this
    · have ho : u f r ≠ .o := fun e => h1 (hk.1 e)
      have hx' : u f r ≠ .x := fun e => h2 (hx.1 e)
      have hm : ∀ tm, tm ∈ (.of (W (if kmN F R f r then .h else .n)) (W .o) j' ::
          (if pawnRk r then [if absd f F = 1 ∧ r = R + 1 then Tm.wp e j' else .pn e j'] else [])) → tm ∈ (Cl.mk (kmP F R f r) t).tm j := by
        intro tm htm
        apply ht
        unfold mnT; rw [ite_eq_right h1, ite_eq_right h2]; exact htm
      have key := km_trans h n hf hr e (W (if kmN F R f r then .h else .n)) (W .o) ho hx'
      cases hy : u f r with
      | e => exact (hu hy).elim
      | o => exact (ho hy).elim
      | x => exact (hx' hy).elim
      | m =>
        refine ⟨_, hm _ List.mem_cons_self, rfl, fun A P Q => ?_⟩
        have := key A P Q
        rw [hy] at this
        rw [tp_of _ e _ _ _ (pawnRk r)]
        refine Nat.le_trans (Nat.le_of_eq ?_) this
        simp only [gwt, hy, gy]
        rw [w_cls hW]
      | w =>
        have hp := h.pawn f hf r hr (.inl hy)
        rw [hp] at hm key
        by_cases hs : absd f F = 1 ∧ r = R + 1
        · refine ⟨.wp e j', hm _ (by rw [ite_eq_left rfl, ite_eq_left hs]; simp), rfl, fun A P Q => ?_⟩
          have := key A P Q
          rw [hy] at this
          rw [tp_wp _ e (W (if kmN F R f r then .h else .n)) (W .o)]
          simpa only [gwt, hy, gy] using this
        · refine ⟨.pn e j', hm _ (by rw [ite_eq_left rfl, ite_eq_right hs]; simp), rfl, fun A P Q => ?_⟩
          have := key A P Q
          rw [hy] at this
          rw [tp_pn _ e (W (if kmN F R f r then .h else .n)) (W .o) _ _ (.inl rfl)]
          simpa only [gwt, hy, gy] using this
      | b =>
        have hp := h.pawn f hf r hr (.inr hy)
        rw [hp] at hm key
        have hs : ¬(absd f F = 1 ∧ r = R + 1) := fun hs => h.safe f hf r hr hs.1 hs.2 hy
        refine ⟨.pn e j', hm _ (by rw [ite_eq_left rfl, ite_eq_right hs]; simp), rfl, fun A P Q => ?_⟩
        have := key A P Q
        rw [hy] at this
        rw [tp_pn _ e (W (if kmN F R f r then .h else .n)) (W .o) _ _ (.inr rfl)]
        simpa only [gwt, hy, gy] using this
end

/-! ## Cells to files -/

theorem cells_pth (T : Nat → Cl) (ys : Nat → Sh) (J B G : Nat → Nat) (h : ∀ r < 8, TStep (T r) (ys r) (J r) (B r) (J (r + 1)) (B (r + 1)) (G r)) :
    Pth7 ((List.range 8).map T) ((List.range 8).map ys) (J 0) (B 0) (J 8) (B 8) ((List.range 8).map G).prod := by
  have key : ∀ k r, r + k = 8 → Pth7 ((List.range' r k).map T) ((List.range' r k).map ys) (J r) (B r) (J 8) (B 8) ((List.range' r k).map G).prod := by
    intro k
    induction k with
    | zero => intro r hr; obtain rfl : r = 8 := by omega
              exact Pth7.nil _ _
    | succ k ih =>
      intro r hr
      simp only [List.range'_succ, List.map_cons, List.prod_cons]
      exact Pth7.cons (h r (by omega)) (ih (r + 1) (by omega))
  have := key 8 0 rfl
  rwa [← List.range_eq_range'] at this

/-- Digit before the cell `(f, r)`. -/
def cix (u : Nat → Nat → Sh) (F R f r : Nat) : Nat := 8 * (offs u f + S (List.range' 0 r) fun r => R5.mm (u f r)) + enc (bet u F R f r)

/-- A file, from the steps of its cells. -/
theorem file_pth7 {u : Nat → Nat → Sh} {F R : Nat} (hR : R < 8) {f : Nat} {fr : Fr} {T : Nat → Cl} (hcs : fr.cs = (List.range 8).map T)
    (hmx : fr.mx = []) (hkg : fr.kg = decide (f = F)) {Jc G : Nat → Nat} {j j' : Nat} (hi : Jc 0 ∈ fr.inn.getD j [])
    (ho : fr.out.getD (Jc 8) none = some j')
    (h : ∀ r < 8, ∀ n, TStep (T r) (u f r) (Jc r) (8 * n + enc (bet u F R f r)) (Jc (r + 1)) (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1))) (G r)) :
    FPth7 fr (colOf u f) j (Bix u F R f) j' (Bix u F R (f + 1)) ((List.range 8).map G).prod := by
  have h1 : Pth7 fr.cs (colOf u f) (Jc 0) (cix u F R f 0) (Jc 8) (cix u F R f 8) ((List.range 8).map G).prod := by
    rw [hcs]
    refine cells_pth T (u f) Jc (cix u F R f) G fun r hr => ?_
    have := h r hr (offs u f + S (List.range' 0 r) fun r => R5.mm (u f r))
    unfold cix
    have e : S (List.range' 0 (r + 1)) (fun r => R5.mm (u f r)) = S (List.range' 0 r) (fun r => R5.mm (u f r)) + R5.mm (u f r) := by
      rw [← List.range_eq_range', ← List.range_eq_range', S_range_succ]
    rw [e, ← Nat.add_assoc]; exact this
  have c0 : cix u F R f 0 = 8 * offs u f + enc (bet u F R f 0) := by simp [cix]
  have c8 : cix u F R f 8 = 8 * offs u (f + 1) + enc (bet u F R f 8) := by
    unfold cix; rw [offs_succ, ← List.range_eq_range']
  rw [c0, c8] at h1
  refine ⟨hmx, _, hi, _, ho, ?_⟩
  rw [hkg]
  by_cases hF : f = F
  · subst hF
    simp only [decide_true, ite_true]
    have b7 : ∀ δ, enc (fun t => opn u f R δ t 0) = 7 := fun δ => rfl
    have e0 : Bix u f R f = 8 * offs u f + 7 := by
      unfold Bix
      rw [show bord u f R f = fun t => opn u f R false t 0 by
        funext t; simp only [bord, Nat.le_refl, ite_true, Nat.sub_self], b7]
    have e1 : Bix u f R (f + 1) = 8 * offs u (f + 1) + 7 := by
      unfold Bix
      rw [show bord u f R (f + 1) = fun t => opn u f R true t 0 by
        funext t; simp only [bord]; rw [ite_eq_right (by omega), show f + 1 - f - 1 = 0 by omega], b7]
    have small : ∀ r, enc (bet u f R f r) < 2 := by
      intro r
      unfold enc
      simp only [bet, ite_true, show ((1 : Nat) = 0) = False by simp, show ((2 : Nat) = 0) = False by simp, ite_false]
      cases (if r ≤ R then vert u f r R else vert u f (R + 1) r) <;> decide
    refine ⟨enc (bet u f R f 0), small 0, by omega, 8 * offs u (f + 1) + enc (bet u f R f 8), ?_, ?_, ?_⟩
    · have := small 8; omega
    · have := small 8; omega
    · rw [e0, show 8 * offs u f + 7 - 7 + enc (bet u f R f 0) = 8 * offs u f + enc (bet u f R f 0) by omega]
      exact h1
  · simp only [decide_eq_false hF, Bool.false_eq_true, ite_false]
    unfold Bix
    rw [← enc_congr (fun t _ => bet_zero (u := u) (R := R) hF), ← enc_congr (fun t ht => bet_eight (u := u) hR hF ht)]
    exact h1

end Chess.R7
