import ChessBound.E7Act
import ChessBound.R7Shp2
/-!
# En passant: a shape as a path through the files, any pawn next to `M`'s king
-/

namespace Chess.R7.Ep
open Count R5 R6

/-- `Shp` without the condition on black pawns that attack `M`'s king. -/
structure ShpE (u : Nat → Nat → Sh) (F R df dr : Nat) : Prop where
  hF : F < 8
  hR : R < 8
  king : ∀ f < 8, ∀ r < 8, u f r = .o ↔ f = F ∧ r = R
  other : ∀ f < 8, ∀ r < 8, u f r = .x ↔ f = df ∧ r = dr
  pawn : ∀ f < 8, ∀ r < 8, u f r = .w ∨ u f r = .b → pawnRk r = true

/-- Terms for a man. -/
def mnTE (F R df dr e f r : Nat) (W : Fl → Nat) (j : Nat) : List Tm :=
  if f = F ∧ r = R then [.km j]
  else if f = df ∧ r = dr then [.kd j]
  else .of (W (if kmN F R f r then .h else .n)) (W .o) j :: (if pawnRk r then [.pn e j] else [])

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat}
/-- A square that is not a king's, seen from `M`'s king. -/
theorem km_transE (h : ShpE u F R df dr) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8) (e o w : Nat) (h1 : u f r ≠ .o) (h2 : u f r ≠ .x) :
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
theorem kd_transE (h : ShpE u F R df dr) (n : Nat) {r : Nat} (hf : df < 8) (hr : r < 8) (hu : u df r = .x) :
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

end

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat} (h : ShpE u F R df dr) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8)
include h hf hr

theorem step_emE {t : List (List Tm)} {j j' e : Nat} (W : Fl → Nat) (hu : u f r = .e) (ht : Tm.em e j' ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStep ⟨kmP F R f r, t⟩ (u f r) j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1))) (gwt u F R f r e W) := by
  refine ⟨_, ht, rfl, fun A P Q => ?_⟩
  have := km_transE h n hf hr e 0 0 (by rw [hu]; decide) (by rw [hu]; decide) A P Q
  rw [hu] at this ⊢
  rw [rc_em] at this
  rw [tp_em]
  simpa [gwt, hu, gy] using this

theorem step_manE {t : List (List Tm)} {j j' e : Nat} {W : Fl → Nat} (hW : W .g = W .o) (hu : u f r ≠ .e)
    (ht : ∀ tm ∈ mnTE F R df dr e f r W j', tm ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStep ⟨kmP F R f r, t⟩ (u f r) j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1))) (gwt u F R f r e W) := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  by_cases h1 : f = F ∧ r = R
  · have hu1 := hk.2 h1
    refine ⟨.km j', ht _ (by unfold mnTE; rw [ite_eq_left h1]; exact List.mem_singleton.2 rfl), rfl, fun A P Q => ?_⟩
    obtain ⟨rfl, rfl⟩ := h1
    have := km_own (u := u) n hu1 A (fun _ => 0) (fun _ => 0)
    simp only [gwt, hu1, tpart, Tm.pw, Tm.c, Bool.false_eq_true, ite_false, R5.mm, show ((Sh.o = Sh.m) = False) by simp, Nat.add_zero]
    exact this
  · by_cases h2 : f = df ∧ r = dr
    · have hu1 := hx.2 h2
      refine ⟨.kd j', ht _ (by unfold mnTE; rw [ite_eq_right h1, ite_eq_left h2]; exact List.mem_singleton.2 rfl), rfl, fun A P Q => ?_⟩
      obtain ⟨rfl, rfl⟩ := h2
      have := kd_transE h n hf hr hu1 A (fun _ => 0) (fun _ => 0)
      simp only [gwt, hu1, tpart, Tm.pw, Tm.c, Bool.false_eq_true, ite_false, R5.mm, show ((Sh.x = Sh.m) = False) by simp, Nat.add_zero]
      exact this
    · have ho : u f r ≠ .o := fun e => h1 (hk.1 e)
      have hx' : u f r ≠ .x := fun e => h2 (hx.1 e)
      have hm : ∀ tm, tm ∈ (.of (W (if kmN F R f r then .h else .n)) (W .o) j' ::
          (if pawnRk r then [Tm.pn e j'] else [])) → tm ∈ (Cl.mk (kmP F R f r) t).tm j := by
        intro tm htm
        apply ht
        unfold mnTE; rw [ite_eq_right h1, ite_eq_right h2]; exact htm
      have key := km_transE h n hf hr e (W (if kmN F R f r then .h else .n)) (W .o) ho hx'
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
        refine ⟨.pn e j', hm _ (by simp), rfl, fun A P Q => ?_⟩
        have := key A P Q
        rw [hy] at this
        rw [tp_pn _ e (W (if kmN F R f r then .h else .n)) (W .o) _ _ (.inl rfl)]
        simpa only [gwt, hy, gy] using this
      | b =>
        have hp := h.pawn f hf r hr (.inr hy)
        rw [hp] at hm key
        refine ⟨.pn e j', hm _ (by simp), rfl, fun A P Q => ?_⟩
        have := key A P Q
        rw [hy] at this
        rw [tp_pn _ e (W (if kmN F R f r then .h else .n)) (W .o) _ _ (.inr rfl)]
        simpa only [gwt, hy, gy] using this
end

/-! ## Files with forced contents -/

/-- Terms of a cell with the forced contents `c`: 0 free, 6 a pawn with the letter `true`, otherwise empty. -/
def cellE (F R df dr f r e : Nat) (W : Fl → Nat) (c j : Nat) : List Tm :=
  if f = F ∧ r = R then (if c = 0 then [.km j] else [])
  else if f = df ∧ r = dr then (if c = 0 then [.kd j] else [])
  else match c with
    | 0 => .em e j :: mnTE F R df dr e f r W j
    | 6 => if pawnRk r then [.wp e j] else []
    | _ => [.em e j]

/-- File `f` with the part `A` of an automaton: factors `E`, weights `W`. -/
def fileE (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (f : Nat) (A : Au) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellE F R df dr f r (E f r) (W f r) ((A.cd.getD j []).getD r 0) j⟩
    inn := A.inn
    out := A.out
    mx := A.mx }

/-- The same for one pattern `C`, one state. -/
def file1E (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (C : Nat → Nat → Nat) (f : Nat) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, [cellE F R df dr f r (E f r) (W f r) (C f r) 0]⟩
    inn := [[0]]
    out := [some 0]
    mx := [] }

/-- The contents `y` agree with the code. -/
def fitE (c : Nat) (y : Sh) : Prop := match c with | 0 => True | 6 => y = .w | _ => y = .e

section
variable {u : Nat → Nat → Sh} {F R df dr : Nat} (h : ShpE u F R df dr)
include h

theorem cellE_step {f r e : Nat} {W : Fl → Nat} {c : Nat} (hW : W .g = W .o) (hf : f < 8) (hr : r < 8) (hc : fitE c (u f r)) (n : Nat) :
    TStep ⟨kmP F R f r, [cellE F R df dr f r e W c 0]⟩ (u f r) 0 (8 * n + enc (bet u F R f r)) 0
      (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1))) (gwt u F R f r e W) := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  have ht0 : (Cl.mk (kmP F R f r) [cellE F R df dr f r e W c 0]).tm 0 = cellE F R df dr f r e W c 0 := rfl
  have king : (f = F ∧ r = R) ∨ (f = df ∧ r = dr) → c = 0 := by
    intro hh
    have : u f r = .o ∨ u f r = .x := hh.imp hk.2 hx.2
    unfold fitE at hc
    split at hc
    · rfl
    · rw [hc] at this; rcases this with h | h <;> cases h
    · rw [hc] at this; rcases this with h | h <;> cases h
  by_cases hK : (f = F ∧ r = R) ∨ (f = df ∧ r = dr)
  · have h0 := king hK
    subst h0
    have hu : u f r ≠ .e := by rcases hK with h1 | h1
                               · rw [hk.2 h1]; decide
                               · rw [hx.2 h1]; decide
    refine step_manE (df := df) (dr := dr) h n hf hr hW hu fun tm ht => ?_
    rw [ht0]
    unfold cellE; unfold mnTE at ht
    by_cases h1 : f = F ∧ r = R
    · rw [ite_eq_left h1] at ht ⊢; exact ht
    · rw [ite_eq_right h1] at ht ⊢
      have h2 := hK.resolve_left h1
      rw [ite_eq_left h2] at ht ⊢; exact ht
  · have h1 : ¬(f = F ∧ r = R) := fun h => hK (.inl h)
    have h2 : ¬(f = df ∧ r = dr) := fun h => hK (.inr h)
    have ho : u f r ≠ .o := fun e => h1 (hk.1 e)
    have hx' : u f r ≠ .x := fun e => h2 (hx.1 e)
    unfold cellE at ht0 ⊢
    rw [ite_eq_right h1, ite_eq_right h2] at ht0 ⊢
    unfold fitE at hc
    split at hc
    · by_cases hu : u f r = .e
      · refine step_emE (df := df) (dr := dr) h n hf hr _ hu ?_
        exact List.mem_cons_self
      · refine step_manE (df := df) (dr := dr) h n hf hr hW hu fun tm ht => ?_
        exact List.mem_cons_of_mem _ ht
    · have hp := h.pawn f hf r hr (.inl hc)
      have key := km_transE h n hf hr e 0 0 ho hx'
      rw [hp] at key
      refine ⟨.wp e 0, by show _ ∈ (if pawnRk r = true then [Tm.wp e 0] else []); rw [ite_eq_left hp]; exact List.mem_singleton.2 rfl, rfl, fun A P Q => ?_⟩
      have := key A P Q
      rw [hc] at this ⊢
      rw [tp_wp _ e 0 0]
      simpa [gwt, hc, gy] using this
    · rename_i h3 h4
      obtain ⟨tm, t1, t2, t3⟩ := step_emE (df := df) (dr := dr) h n hf hr W (e := e) (t := [[.em e 0]]) (j := 0) (j' := 0) hc (List.mem_singleton.2 rfl)
      exact ⟨tm, t1, t2, t3⟩

theorem file1E_pth {E : Nat → Nat → Nat} {W : Nat → Nat → Fl → Nat} {C : Nat → Nat → Nat} (hW : ∀ f r, W f r .g = W f r .o)
    (hC : ∀ f < 8, ∀ r < 8, fitE (C f r) (u f r)) {f : Nat} (hf : f < 8) :
    FPth7 (file1E F R df dr E W C f) (colOf u f) 0 (Bix u F R f) 0 (Bix u F R (f + 1)) ((List.range 8).map fun r => gwt u F R f r (E f r) (W f r)).prod :=
  file_pth7 h.hR (T := fun r => ⟨kmP F R f r, [cellE F R df dr f r (E f r) (W f r) (C f r) 0]⟩) rfl rfl rfl (Jc := fun _ => 0)
    (List.mem_singleton.2 rfl) rfl fun _ hr n => cellE_step h (hW _ _) hf hr (hC f hf _ hr) n
end

/-! ## Colors changed on the odd files -/

def swp : Sh → Sh | .w => .b | .b => .w | y => y
/-- The shape with the letters of `acE`. -/
def sw (u : Nat → Nat → Sh) (f r : Nat) : Sh := if f % 2 = 1 then swp (u f r) else u f r

theorem swp_swp (y : Sh) : swp (swp y) = y := by cases y <;> rfl
theorem sw_sw (u : Nat → Nat → Sh) : sw (sw u) = u := by
  funext f r; unfold sw; split
  · exact swp_swp _
  · rfl

theorem sw_e {u : Nat → Nat → Sh} {f r : Nat} (y : Sh) (hy : y = .e ∨ y = .m ∨ y = .o ∨ y = .x) : sw u f r = y ↔ u f r = y := by
  unfold sw; split
  · rcases hy with rfl | rfl | rfl | rfl <;> cases u f r <;> simp [swp]
  · exact Iff.rfl

theorem sw_pawn {u : Nat → Nat → Sh} {f r : Nat} : (sw u f r = .w ∨ sw u f r = .b) ↔ (u f r = .w ∨ u f r = .b) := by
  unfold sw; split
  · cases u f r <;> simp [swp]
  · exact Iff.rfl

theorem Shp.swE {u : Nat → Nat → Sh} {F R df dr : Nat} (h : R5.Shp u F R df dr) : ShpE (sw u) F R df dr :=
  ⟨h.hF, h.hR, fun f hf r hr => (sw_e .o (by simp)).trans (h.king f hf r hr), fun f hf r hr => (sw_e .x (by simp)).trans (h.other f hf r hr),
    fun f hf r hr hh => h.pawn f hf r hr (sw_pawn.1 hh)⟩

theorem wd_sw (u : Nat → Nat → Sh) (d : Nat) : fw d (wd (colOf (sw u) d)) = wd (colOf u d) := by
  unfold fw colOf
  by_cases h : d % 2 = 1
  · rw [ite_eq_left h]
    generalize List.range 8 = l
    induction l with
    | nil => rfl
    | cons r l ih =>
      have e : sw u d r = swp (u d r) := by unfold sw; exact ite_eq_left h
      simp only [List.map_cons, wd] at ih ⊢
      rw [List.filterMap_cons, List.filterMap_cons, e]
      cases u d r <;> simp only [swp, List.map_cons, ih, Bool.not_true, Bool.not_false]
  · rw [ite_eq_right h]
    have e : (sw u d) = u d := by funext r; unfold sw; exact ite_eq_right h
    rw [e]

theorem pst_sw (u : Nat → Nat → Sh) (d : Nat) : pst u (d + 1) = acE d (pst u d) (wd (colOf (sw u) d)) := by
  unfold acE; rw [wd_sw]; rfl

/-- The sum over a selection of shapes that fit the forced contents; `l` are the columns with the letters of `acE`. -/
theorem shapesE (F R df dr : Nat) (E : Nat → Nat → Nat) (W : Nat → Nat → Fl → Nat) (C : Nat → Nat → Nat) (hW : ∀ f r, W f r .g = W f r .o)
    (H : PS → Nat → Nat) (Q : List (List Sh) → Bool) (g : List (List Sh) → Nat)
    (h : ∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols (sw u) = l ∧ R5.Shp u F R df dr ∧
      (∀ f < 8, ∀ r < 8, fitE (C f r) (sw u f r)) ∧
      g l ≤ ((List.range 8).map fun f => ((List.range 8).map fun r => gwt (sw u) F R f r (E f r) (W f r)).prod).prod * H (pst u 8) (Bix (sw u) F R 8)) :
    S (pi (List.replicate 8 Cols)) (fun l => if Q l then g l else 0) ≤
      S (List.range 8) fun s => VFE H (file1E F R df dr E W C) 8 ⟨0, 0, 0, 0⟩ 0 s := by
  rw [show (fun s => VFE H (file1E F R df dr E W C) 8 ⟨0, 0, 0, 0⟩ 0 s) = fun s => S (pi (List.replicate 8 Cols)) fun l =>
    bpE H (file1E F R df dr E W C) 8 l ⟨0, 0, 0, 0⟩ 0 s from funext fun s => VFE_eq H _ (fun d _ => by simp [file1E]) 8 _ 0 s]
  rw [S_comm]
  apply S_mono
  intro l hl'
  split
  · rename_i hq
    obtain ⟨u, rfl, h1, h3, h2⟩ := h l hl' hq
    have := bpE_ge H (file1E F R df dr E W C) (colOf (sw u)) (fun _ => 0) (Bix (sw u) F R) _ (pst u) (fun d _ => pst_sw u d)
      (fun d hd => file1E_pth (Shp.swE h1) hW h3 hd) 8 (Nat.le_refl _)
    rw [prod_reverse8 fun f => ((List.range 8).map fun r => gwt (sw u) F R f r (E f r) (W f r)).prod] at this
    have e : Bix (sw u) F R (8 - 8) = enc (bord (sw u) F R 0) := by simp [Bix, offs]
    rw [e, Nat.sub_self] at this
    refine Nat.le_trans (Nat.le_trans h2 this) ?_
    exact S_le_of_mem (List.mem_range.2 (enc_lt _)) fun s => bpE H (file1E F R df dr E W C) 8 (cols (sw u)) ⟨0, 0, 0, 0⟩ 0 s
  · exact Nat.zero_le _

end Chess.R7.Ep
