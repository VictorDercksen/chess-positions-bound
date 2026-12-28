import ChessBound.R6Iface
import ChessBound.R5Count
import ChessBound.R5TableCol
/-!
# Numbers and colors of the classes of a shape

`Few6` and `Col6` for the officers of a shape. Every class at a king has its codes (directions, squares at a knight's move); the numbers of
codes on the board are the limits `lim6`. Other facts about the codes, for example the colors of the squares, follow in the same way.
-/

namespace Chess.R7
open Count R5 R6

theorem countP_codes {α : Type} (l : List α) (hn : l.Nodup) (q : α → Bool) (code : α → Nat) (A : List Nat)
    (h1 : ∀ x ∈ l, q x = true → code x ∈ A) (h : ∀ x ∈ l, ∀ y ∈ l, q x = true → q y = true → code x = code y → x = y) :
    l.countP q ≤ A.length := by
  have h2 : ∀ j, l.countP (fun x => q x && decide (code x = j)) ≤ 1 := by
    intro j
    apply countP_le_one l hn
    intro x hx y hy hqx hqy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqx hqy
    exact h x hx y hy hqx.1 hqy.1 (hqx.2.trans hqy.2.symm)
  have h3 : l.countP q ≤ S A fun j => l.countP fun x => q x && decide (code x = j) := by
    simp only [countP_eq_S]
    rw [S_comm]
    apply S_mono; intro x hx
    by_cases hq : q x = true
    · have := S_le_of_mem (h1 x hx hq) fun j => if (q x && decide (code x = j)) = true then 1 else 0
      simpa [hq] using this
    · rw [ite_eq_right hq]; exact Nat.zero_le _
  refine Nat.le_trans h3 (Nat.le_trans (S_mono fun j _ => h2 j) ?_)
  rw [S_const]; omega

/-! ## Codes on the board -/

def avO (F R : Nat) : List Nat := (if 1 ≤ R then [0] else []) ++ (if R ≤ 6 then [1] else []) ++ (if 1 ≤ F then [2] else []) ++ (if F ≤ 6 then [3] else [])
def avG (F R : Nat) : List Nat := (if 1 ≤ F ∧ 1 ≤ R then [0] else []) ++ (if 1 ≤ F ∧ R ≤ 6 then [1] else []) ++
  (if F ≤ 6 ∧ 1 ≤ R then [2] else []) ++ (if F ≤ 6 ∧ R ≤ 6 then [3] else [])
/-- Is the square at a knight's move with this code on the board? -/
def knB (F R c : Nat) : Bool :=
  let x := if c / 4 = 0 then 1 else 2
  let y := 3 - x
  (if c % 2 = 0 then decide (x ≤ F) else decide (F + x ≤ 7)) && (if c / 2 % 2 = 0 then decide (y ≤ R) else decide (R + y ≤ 7))
def avH (F R : Nat) : List Nat := (List.range 8).filter (knB F R)
def av6 (F R : Nat) : Fl → List Nat | .n => [] | .o => avO F R | .g => avG F R | .h => avH F R

theorem av_lim : ∀ F < 8, ∀ R < 8, ∀ c ∈ [Fl.o, .g, .h], (av6 F R c).length ≤ lim6 (ktyp F R) c := by decide +kernel

theorem ktyp_lt (f r : Nat) : ktyp f r < 6 := by
  unfold ktyp; dsimp only; split <;> decide

/-- Code of an officer's square. -/
def cdF (F R : Nat) (c : Fl) (p : Nat × Nat) : Nat := match c with | .h => kcode F R p | _ => dirc F R p

section
variable {u : Nat → Nat → Sh} {F R : Nat}

/-- First men in a column. -/
theorem vuniq {r r' : Nat} (h1 : r < 8) (h2 : r' < 8) (h3 : r ≠ R) (h4 : r' ≠ R) (h5 : r < R ↔ r' < R)
    (h6 : (if r < R then vert u F (r + 1) R else vert u F (R + 1) r) = true)
    (h7 : (if r' < R then vert u F (r' + 1) R else vert u F (R + 1) r') = true) (h8 : u F r = .m) (h9 : u F r' = .m) : r = r' := by
  apply Classical.byContradiction; intro hne
  by_cases hr : r < R
  · rw [ite_eq_left hr] at h6
    rw [ite_eq_left (h5.1 hr)] at h7
    by_cases h10 : r < r'
    · have := vert_all h6 r' h2 (by omega) (h5.1 hr); rw [h9] at this; cases this
    · have := vert_all h7 r h1 (by omega) hr; rw [h8] at this; cases this
  · rw [ite_eq_right hr] at h6
    rw [ite_eq_right (fun h => hr (h5.2 h))] at h7
    by_cases h10 : r < r'
    · have := vert_all h7 r h1 (by omega) h10; rw [h8] at this; cases this
    · have := vert_all h6 r' h2 (by omega) (by omega); rw [h9] at this; cases this

theorem kn_inj {x y : Nat × Nat} (h1 : absd x.1 F * absd x.2 R = 2) (h2 : absd y.1 F * absd y.2 R = 2) (h3 : kcode F R x = kcode F R y) : x = y := by
  have h1 := mul_two h1; have h2 := mul_two h2
  unfold kcode at h3; unfold absd at *
  apply Prod.ext
  · split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> omega
  · split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> split at h3 <;> omega

/-- Two officers of a class with the same code are the same. -/
theorem cd_inj (hM : u F R ≠ .m) {c : Fl} (hc : c ≠ .n) {x y : Nat × Nat} (hx : x ∈ opos u) (hy : y ∈ opos u)
    (hqx : mcls u F R x.1 x.2 = c) (hqy : mcls u F R y.1 y.2 = c) (h : cdF F R c x = cdF F R c y) : x = y := by
  have notK : ∀ p ∈ opos u, ¬(p.1 = F ∧ p.2 = R) := by
    rintro p hp ⟨h1, h2⟩; have := (mem_opos hp).2.2; rw [h1, h2] at this; exact hM this
  obtain ⟨x1, x2, xm⟩ := mem_opos hx
  obtain ⟨y1, y2, ym⟩ := mem_opos hy
  have kx := notK x hx; have ky := notK y hy
  obtain ⟨xf, xr⟩ := x; obtain ⟨yf, yr⟩ := y
  cases c with
  | n => exact (hc rfl).elim
  | h => exact kn_inj (mcls_h hqx) (mcls_h hqy) h
  | o =>
    have hc : dirc F R (xf, xr) = dirc F R (yf, yr) := h
    simp only at *
    rcases mcls_o hqx with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases mcls_o hqy with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · subst a1; subst b1
      have : xr = yr := by
        refine vuniq x2 y2 (fun e => kx ⟨rfl, e⟩) (fun e => ky ⟨rfl, e⟩) ?_ a2 b2 xm ym
        unfold dirc at hc; simp only [ite_true] at hc
        split at hc <;> split at hc <;> omega
      rw [this]
    · exfalso; unfold dirc at hc; simp only [a1, b1, b2, ite_true, ite_false] at hc
      split at hc <;> split at hc <;> omega
    · exfalso; unfold dirc at hc; simp only [a1, b1, a2, ite_true, ite_false] at hc
      split at hc <;> split at hc <;> omega
    · have hs : xf < F ↔ yf < F := by
        unfold dirc at hc; simp only [a1, b1, a2, b2, ite_true, ite_false] at hc
        split at hc <;> split at hc <;> omega
      obtain ⟨e1, e2⟩ := R5.line_unique x2 y2 a1 b1 hs a2 b2 a3 b3 xm ym
      rw [e1, e2]
  | g =>
    have hc : dirc F R (xf, xr) = dirc F R (yf, yr) := h
    simp only at *
    obtain ⟨a1, t, a4, a2, a3⟩ := mcls_g hqx
    obtain ⟨b1, t', b4, b2, b3⟩ := mcls_g hqy
    have ht := (lineOf_rk F R a1 x2 a2).1
    have ht' := (lineOf_rk F R b1 y2 b2).1
    unfold dirc at hc
    simp only [a1, b1, a2, b2, ite_false, Option.some.injEq, a4, b4] at hc
    have hs : xf < F ↔ yf < F := by
      split at hc <;> split at hc <;> split at hc <;> split at hc <;> omega
    have he : t = t' := by
      split at hc <;> split at hc <;> split at hc <;> split at hc <;> omega
    subst he
    obtain ⟨e1, e2⟩ := R5.line_unique x2 y2 a1 b1 hs a2 b2 a3 b3 xm ym
    rw [e1, e2]

/-- The code of an officer is on the board. -/
theorem cd_av (hF : F < 8) (hR : R < 8) (hM : u F R ≠ .m) {c : Fl} (hc : c ≠ .n) {x : Nat × Nat} (hx : x ∈ opos u)
    (hqx : mcls u F R x.1 x.2 = c) : cdF F R c x ∈ av6 F R c := by
  obtain ⟨x1, x2, xm⟩ := mem_opos hx
  have kx : ¬(x.1 = F ∧ x.2 = R) := by rintro ⟨h1, h2⟩; rw [h1, h2] at xm; exact hM xm
  obtain ⟨xf, xr⟩ := x
  cases c with
  | n => exact (hc rfl).elim
  | h =>
    have h2 := mul_two (mcls_h hqx)
    simp only at x1 x2 h2
    show kcode F R (xf, xr) ∈ (List.range 8).filter (knB F R)
    have hlt : kcode F R (xf, xr) < 8 := by unfold kcode; split <;> split <;> split <;> omega
    rw [List.mem_filter]
    refine ⟨List.mem_range.2 hlt, ?_⟩
    unfold absd at h2
    unfold knB kcode absd
    simp only
    by_cases a : xf < F <;> by_cases b : xr < R <;> by_cases d : xf - F + (F - xf) = 1 <;> simp [a, b, d] <;> omega
  | o =>
    simp only at x1 x2 kx
    show dirc F R (xf, xr) ∈ avO F R
    unfold avO dirc
    simp only [List.mem_append]
    rcases mcls_o hqx with ⟨a1, _⟩ | ⟨a1, a2, _⟩
    · simp only at a1
      rw [ite_eq_left a1]
      have : xr ≠ R := fun e => kx ⟨a1, e⟩
      by_cases h : xr < R
      · rw [ite_eq_left h]; left; left; left; rw [ite_eq_left (by omega)]; simp
      · rw [ite_eq_right h]; left; left; right; rw [ite_eq_left (by omega)]; simp
    · simp only at a1 a2
      rw [ite_eq_right a1, ite_eq_left a2]
      by_cases h : xf < F
      · rw [ite_eq_left h]; left; right; rw [ite_eq_left (by omega)]; simp
      · rw [ite_eq_right h]; right; rw [ite_eq_left (by omega)]; simp
  | g =>
    simp only at x1 x2 kx
    show dirc F R (xf, xr) ∈ avG F R
    obtain ⟨a1, t, a4, a2, _⟩ := mcls_g hqx
    simp only at a1 a2
    have hr : (t = 0 ∧ 1 ≤ R) ∨ (t ≠ 0 ∧ R ≤ 6) := by
      unfold lineOf absd at a2
      split at a2
      · injection a2 with a2; right; omega
      · split at a2
        · injection a2 with a2; exact (a4 a2.symm).elim
        · split at a2
          · injection a2 with a2; left; omega
          · cases a2
    have hdc : dirc F R (xf, xr) = (if t = 0 then 0 else 1) + if xf < F then 0 else 2 := by
      unfold dirc
      rw [ite_eq_right a1, ite_eq_right (by rw [a2]; simp [a4]), a2]
      simp only [Option.some.injEq]
    rw [hdc]
    unfold avG
    simp only [List.mem_append]
    have hs : xf < F ∧ 1 ≤ F ∨ ¬ xf < F ∧ F ≤ 6 := by omega
    rcases hr with ⟨h0, hr⟩ | ⟨h0, hr⟩ <;> rcases hs with ⟨h1, hs⟩ | ⟨h1, hs⟩
    · left; left; left; rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left ⟨hs, hr⟩]; simp
    · left; right; rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left ⟨hs, hr⟩]; simp
    · left; left; right; rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left ⟨hs, hr⟩]; simp
    · right; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left ⟨hs, hr⟩]; simp

theorem cls_few (hF : F < 8) (hR : R < 8) (hM : u F R ≠ .m) (l : List (Nat × Nat)) (hl : l.Sublist (opos u)) {c : Fl} (hc : c ≠ .n)
    (d : Nat × Nat → Fl) (hd : ∀ p ∈ l, d p = c → mcls u F R p.1 p.2 = c) : l.countP (fun p => decide (d p = c)) ≤ lim6 (ktyp F R) c := by
  refine Nat.le_trans (countP_codes l ((opos_nodup u).sublist hl) _ (cdF F R c) (av6 F R c) (fun x hx hq => ?_) fun x hx y hy hqx hqy h => ?_)
    (av_lim F hF R hR c (by cases c <;> simp at hc ⊢))
  · simp only [decide_eq_true_eq] at hq; exact cd_av hF hR hM hc (hl.subset hx) (hd x hx hq)
  · simp only [decide_eq_true_eq] at hqx hqy; exact cd_inj hM hc (hl.subset hx) (hl.subset hy) (hd x hx hqx) (hd y hy hqy) h
end

/-- A class of the neighbouring squares is the class of the first man. -/
theorem dcls_mcls {u : Nat → Nat → Sh} {df dr f r : Nat} (hne : ¬(f = df ∧ r = dr)) {c : Fl} (hc : c ≠ .n) (h : dcls df dr f r = c) :
    mcls u df dr f r = c := by
  unfold dcls at h
  unfold mcls
  by_cases h1 : absd f df ≤ 1 ∧ absd r dr ≤ 1
  · rw [ite_eq_left h1] at h
    unfold absd at h1
    by_cases h2 : f = df
    · rw [ite_eq_left (.inl h2)] at h
      rw [ite_eq_left h2, ← h]
      have : r ≠ dr := fun e => hne ⟨h2, e⟩
      by_cases h3 : r < dr
      · rw [ite_eq_left h3, show r + 1 = dr by omega, vert_nil]; rfl
      · rw [ite_eq_right h3, show dr + 1 = r by omega, vert_nil]; rfl
    · rw [ite_eq_right h2]
      have h4 : absd f df - 1 = 0 := by unfold absd; omega
      unfold lineOf
      by_cases h3 : r = dr
      · rw [ite_eq_left (.inr h3)] at h
        rw [ite_eq_right (by unfold absd; omega), ite_eq_left h3, h4, ← h]; rfl
      · rw [ite_eq_right (by omega)] at h
        by_cases h5 : dr < r
        · rw [ite_eq_left (by unfold absd; omega), h4, ← h]; rfl
        · rw [ite_eq_right (by unfold absd; omega), ite_eq_right h3, ite_eq_left (by unfold absd; omega), h4, ← h]; rfl
  · rw [ite_eq_right h1] at h
    split at h
    · rename_i h2
      have h3 := mul_two h2
      rw [ite_eq_right (by intro e; rw [e] at h3; unfold absd at h3; omega)]
      have : lineOf df dr f r = none := by
        unfold lineOf; unfold absd at *
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this]; dsimp only; rw [ite_eq_left h2]; exact h
    · exact (hc h.symm).elim

theorem dcl6_mcls {DK : Nat} {u : Nat → Nat → Sh} {df dr f r : Nat} {c : Fl} (hc : c ≠ .n) (h : dcl6 DK u df dr f r = c) :
    mcls u df dr f r = c := by
  unfold dcl6 at h
  cases hm : mcls u df dr f r with
  | h => rw [hm] at h; exact h
  | _ => rw [hm] at h; dsimp only at h; split at h
         · exact h
         · exact (hc h.symm).elim

/-! ## Colors -/

theorem col_h {F R f r : Nat} (h : absd f F * absd r R = 2) : ((f + r) % 2 == 0) = !((F + R) % 2 == 0) := by
  have := mul_two h; unfold absd at this
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]; omega

theorem col_g {u : Nat → Nat → Sh} {F R f r : Nat} (h : mcls u F R f r = .g) : ((f + r) % 2 == 0) = ((F + R) % 2 == 0) := by
  obtain ⟨_, t, h1, h2, _⟩ := mcls_g h
  unfold lineOf at h2; unfold absd at h2
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  repeat' split at h2
  all_goals first | cases h2 | omega
  all_goals first | exact (h1 rfl).elim | omega

/-- Numbers and colors for any list of officers with the classes `d` at `D`'s king. -/
theorem few_col {u : Nat → Nat → Sh} {F R df dr : Nat} (hF : F < 8) (hR : R < 8) (hdf : df < 8) (hdr : dr < 8) (hM : u F R ≠ .m) (hD : u df dr ≠ .m)
    (l : List (Nat × Nat)) (hl : l.Sublist (opos u)) (d : Nat × Nat → Fl) (hd : ∀ p ∈ l, ∀ c, c ≠ .n → d p = c → mcls u df dr p.1 p.2 = c) :
    Few6 (ktyp F R) (ktyp df dr) (l.map fun p => ⟨mcls u F R p.1 p.2, d p, (p.1 + p.2) % 2 == 0⟩) ∧
    Col6 ((df + dr) % 2 == 0) (l.map fun p => ⟨mcls u F R p.1 p.2, d p, (p.1 + p.2) % 2 == 0⟩) := by
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨⟨!((F + R) % 2 == 0), ?_⟩, ?_⟩⟩
  · rw [List.countP_map]
    exact cls_few hF hR hM l hl hc (fun p => mcls u F R p.1 p.2) fun _ _ h => h
  · rw [List.countP_map]
    exact cls_few hdf hdr hD l hl hc d fun p hp h => hd p hp c hc h
  · intro x hx hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact col_h (mcls_h hh)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ⟨fun h => col_g (hd p hp _ (by decide) h), fun h => col_h (mcls_h (hd p hp _ (by decide) h))⟩

end Chess.R7
