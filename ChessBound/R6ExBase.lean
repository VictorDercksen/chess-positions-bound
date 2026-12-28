import ChessBound.R6ExNorm
/-!
# Exact constants, part 4: numbers without a class at `M`'s king

`NG_base`: the number is a sum of products of the letters of free men of `D` (`bl`) and of `T0`, the ways to give men of the colors
`d0, d1` to `D` with the letters of the rest. `T0_eq`: `T0` for a class vector and free officers with binomial coefficients.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

/-! ## Letters of the free men of `D` -/

theorem exS_mono (q r n d l : Nat) (z : List Cz) : exS 0 0 0 0 0 z ≤ exS q r n d l z := by unfold exS; omega

theorem exS_start (q r n d l : Nat) (z : List Cz) (hz : ∀ y ∈ z, y.2 ∈ K4) (h : q ≤ 1 ∧ r ≤ 2 ∧ n ≤ 2 ∧ d ≤ 1 ∧ l ≤ 1) :
    z.length + (q + r + n + d + l) ≤ exS q r n d l z + 7 := by
  have : z.length = z.countP (fun y => decide (y.2 = .queen)) + z.countP (fun y => decide (y.2 = .rook)) +
      z.countP (fun y => decide (y.2 = .knight)) + z.countP (fun y => decide (y.2 = .bishop) && y.1.2) +
      z.countP (fun y => decide (y.2 = .bishop) && !y.1.2) := by
    induction z with
    | nil => rfl
    | cons y z ih =>
      have h1 := hz y List.mem_cons_self
      have h2 := ih fun w hw => hz w (List.mem_cons_of_mem _ hw)
      simp only [List.countP_cons, List.length_cons]
      obtain ⟨⟨f, b⟩, k⟩ := y
      rcases Typ.K4_cases h1 with h1 | h1 | h1 | h1 <;> simp only at h1 <;> subst h1 <;> cases b <;> simp <;> omega
  unfold exS; omega

theorem bs_large {q r n d l M : Nat} (h : q ≤ 1 ∧ r ≤ 2 ∧ n ≤ 2 ∧ d ≤ 1 ∧ l ≤ 1) (ψ : Nat → Nat) (Y : List Cc)
    (hY : M + 7 < Y.length + (q + r + n + d + l)) : bs q r n d l M ψ Y = 0 := by
  unfold bs
  apply S_eq_zero; intro v hv
  apply ite_eq_right
  rintro ⟨_, h2⟩
  have h3 := exS_start q r n d l (Y.zip v) (fun y hy => Typ.pi_K4' Y v hv _ (List.of_mem_zip hy).2) h
  have h4 : v.length = Y.length := by simpa using length_of_mem_pi hv
  rw [List.length_zip, h4, Nat.min_self] at h3
  omega

/-- Letters of `d0 + d1` free men of `D` with exactly `e` promoted. -/
noncomputable def bl (q r n d l d0 d1 e : Nat) : Nat :=
  GF (List.replicate d0 (.n, true) ++ List.replicate d1 (.n, false)) 0 q r n d l / xb ^ e % xb

theorem bs_GF {q r n d l : Nat} (h : q ≤ 1 ∧ r ≤ 2 ∧ n ≤ 2 ∧ d ≤ 1 ∧ l ≤ 1) (M : Nat) (ψ : Nat → Nat) (Y : List Cc) (hY : Y.length ≤ 15) :
    bs q r n d l M ψ Y = S (List.range (M + 1)) fun e => GF Y 0 q r n d l / xb ^ e % xb * ψ e := by
  have hB : S (pi (Y.map fun _ => K4)) (fun u => if hc (Y.zip u) ≤ 0 then 1 else 0) < xb := by
    refine Nat.lt_of_le_of_lt (S_mono (g := fun _ => 1) fun u _ => by split <;> omega) ?_
    rw [S_pi_K4]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hY) (by decide)
  have e1 : GF Y 0 q r n d l = S (pi (Y.map fun _ => K4)) fun u => (if hc (Y.zip u) ≤ 0 then 1 else 0) * xb ^ exS q r n d l (Y.zip u) := by
    rw [GF_eq Y 0 q r n d l h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
    apply S_congr; intro u _; split
    · rw [Nat.one_mul]
    · rw [Nat.zero_mul]
  rw [e1]
  simp only [S_digit _ _ _ _ _ hB, ← S_mul_right]
  unfold bs
  rw [S_comm]
  apply S_congr; intro v _
  have h2 : ∀ e, (if exS q r n d l (Y.zip v) = e then (if hc (Y.zip v) ≤ 0 then 1 else 0) else 0) * ψ e =
      if exS q r n d l (Y.zip v) = e then (if hc (Y.zip v) ≤ 0 then ψ e else 0) else 0 := by
    intro e; split
    · split
      · rw [Nat.one_mul]
      · rw [Nat.zero_mul]
    · rw [Nat.zero_mul]
  simp only [h2]
  rw [S_ite_eq (List.range (M + 1)) List.nodup_range (exS q r n d l (Y.zip v)) fun e => if hc (Y.zip v) ≤ 0 then ψ e else 0]
  simp only [List.mem_range]
  by_cases h1 : hc (Y.zip v) ≤ 0 <;> by_cases h2 : exS q r n d l (Y.zip v) ≤ M
  · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (by omega)]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp

/-! ## Sorting by the colors of the men of `D` -/

def ct (c : Bool) (Y : List Of) : Nat := Y.countP fun x => x.dark == c

/-- Ways to give `d0, d1` officers of the two colors to `D`, with the letters of `M`. -/
def T0 (w : Nat → List Cc → Nat) (L : List Of) (d0 d1 E : Nat) : Nat :=
  S (spl L) fun p => if ct true p.2 = d0 ∧ ct false p.2 = d1 then w E (p.1.map cd) else 0

theorem free_perm {Y : List Of} (h : ∀ x ∈ Y, x.m = .n) :
    (Y.map cm).Perm (List.replicate (ct true Y) (.n, true) ++ List.replicate (ct false Y) (.n, false)) := by
  induction Y with
  | nil => exact .refl _
  | cons x Y ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    obtain ⟨m, d, k⟩ := x
    simp only at hx; subst hx
    cases k with
    | true =>
      rw [show ct true (⟨.n, d, true⟩ :: Y) = ct true Y + 1 by unfold ct; rw [List.countP_cons]; rfl,
        show ct false (⟨.n, d, true⟩ :: Y) = ct false Y by unfold ct; rw [List.countP_cons]; rfl, List.replicate_succ]
      exact ih.cons _
    | false =>
      rw [show ct true (⟨.n, d, false⟩ :: Y) = ct true Y by unfold ct; rw [List.countP_cons]; rfl,
        show ct false (⟨.n, d, false⟩ :: Y) = ct false Y + 1 by unfold ct; rw [List.countP_cons]; rfl, List.replicate_succ]
      exact (ih.cons _).trans List.perm_middle.symm

theorem ct_len (Y : List Of) : Y.length = ct true Y + ct false Y := by
  unfold ct
  induction Y with
  | nil => rfl
  | cons x Y ih => rw [List.countP_cons, List.countP_cons, List.length_cons, ih]; cases x.dark <;> simp <;> omega

theorem NG_base (w : Nat → List Cc → Nat) {κ : Ky} (hκ : κ.ok) (hM : κ.M ≤ 8) {L : List Of} (hL : ∀ x ∈ L, x.m = .n) :
    NG w κ L = S (List.range 16) fun D => S (List.range (D + 1)) fun d0 => S (List.range (κ.M + 1)) fun e =>
      bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e * T0 w L d0 (D - d0) (min κ.A (κ.C - e)) := by
  unfold NG T0
  simp only [← S_mul_left]
  simp only [S_comm (List.range (κ.M + 1)) (spl L)]
  rw [S_congr fun D _ => S_comm (List.range (D + 1)) (spl L) _, S_comm]
  apply S_congr; intro p hp
  have hm := (spl_mem hp).2
  rw [bs_perm _ _ _ _ _ _ _ (free_perm fun x hx => hL x (hm x hx))]
  have hsw : ∀ D d0 e, bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e * (if ct true p.2 = d0 ∧ ct false p.2 = D - d0 then w (min κ.A (κ.C - e)) (p.1.map cd) else 0) =
      if ct true p.2 = d0 ∧ ct false p.2 = D - d0 then bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e * w (min κ.A (κ.C - e)) (p.1.map cd) else 0 := by
    intro D d0 e; split
    · rfl
    · rw [Nat.mul_zero]
  simp only [hsw]
  have hin : ∀ D d0, (S (List.range (κ.M + 1)) fun e => if ct true p.2 = d0 ∧ ct false p.2 = D - d0 then
      bl κ.q κ.r κ.n κ.d κ.l d0 (D - d0) e * w (min κ.A (κ.C - e)) (p.1.map cd) else 0) =
      if ct true p.2 = d0 then (if ct false p.2 = D - d0 then S (List.range (κ.M + 1)) fun e =>
        bl κ.q κ.r κ.n κ.d κ.l (ct true p.2) (ct false p.2) e * w (min κ.A (κ.C - e)) (p.1.map cd) else 0) else 0 := by
    intro D d0
    by_cases h1 : ct true p.2 = d0
    · by_cases h2 : ct false p.2 = D - d0
      · simp only [h1, h2, and_self, ite_true]
      · simp only [h2, and_false, ite_false, S_zero, ite_self]
    · simp only [h1, false_and, ite_false, S_zero]
  simp only [hin]
  have hd : ∀ D, (S (List.range (D + 1)) fun d0 => if ct true p.2 = d0 then (if ct false p.2 = D - d0 then S (List.range (κ.M + 1)) fun e =>
        bl κ.q κ.r κ.n κ.d κ.l (ct true p.2) (ct false p.2) e * w (min κ.A (κ.C - e)) (p.1.map cd) else 0) else 0) =
      if ct true p.2 + ct false p.2 = D then S (List.range (κ.M + 1)) fun e =>
        bl κ.q κ.r κ.n κ.d κ.l (ct true p.2) (ct false p.2) e * w (min κ.A (κ.C - e)) (p.1.map cd) else 0 := by
    intro D
    rw [S_ite_eq (List.range (D + 1)) List.nodup_range (ct true p.2) fun d0 => if ct false p.2 = D - d0 then S (List.range (κ.M + 1)) fun e =>
        bl κ.q κ.r κ.n κ.d κ.l (ct true p.2) (ct false p.2) e * w (min κ.A (κ.C - e)) (p.1.map cd) else 0]
    simp only [List.mem_range]
    by_cases h1 : ct true p.2 + ct false p.2 = D
    · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      split
      · rw [ite_eq_right (by omega)]
      · rfl
  simp only [hd]
  rw [S_ite_eq (List.range 16) List.nodup_range (ct true p.2 + ct false p.2) fun _ => S (List.range (κ.M + 1)) fun e =>
        bl κ.q κ.r κ.n κ.d κ.l (ct true p.2) (ct false p.2) e * w (min κ.A (κ.C - e)) (p.1.map cd)]
  simp only [List.mem_range]
  by_cases h : ct true p.2 + ct false p.2 < 16
  · rw [ite_eq_left h, bs_GF hκ _ _ _ (by simp; omega)]; rfl
  · rw [ite_eq_right h]
    exact bs_large hκ _ _ (by simp; omega)

/-! ## `T0` with binomial coefficients -/

/-- Letters of `M` from a table by the numbers of the classes. Classes of the wrong color do not occur; they are counted as free. -/
def wt (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (E : Nat) (X : List Cc) : Nat :=
  tb (X.count (.o, true)) (X.count (.o, false)) (X.count (.g, true)) (X.count (.h, false)) (X.count (.n, true))
    (X.count (.n, false) + X.count (.g, false) + X.count (.h, true)) E

theorem wt_perm (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (E : Nat) {X X' : List Cc} (h : X.Perm X') : wt tb E X = wt tb E X' := by
  unfold wt; simp only [h.count_eq]

theorem T0_eq (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (i : Iv) (F0 F1 d0 d1 E : Nat) :
    T0 (wt tb) (il i ++ fl F0 F1) d0 d1 E =
      S (List.range (i.o0 + 1)) fun r1 => ch i.o0 r1 * S (List.range (i.o1 + 1)) fun r2 => ch i.o1 r2 *
      S (List.range (i.g + 1)) fun r3 => ch i.g r3 * S (List.range (i.h + 1)) fun r4 => ch i.h r4 *
        if r1 + r3 ≤ d0 ∧ d0 ≤ r1 + r3 + F0 ∧ r2 + r4 ≤ d1 ∧ d1 ≤ r2 + r4 + F1 then
          ch F0 (d0 - (r1 + r3)) * (ch F1 (d1 - (r2 + r4)) *
            tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - (d0 - (r1 + r3))) (F1 - (d1 - (r2 + r4))) E) else 0 := by
  let H : List Of → List Of → Nat := fun X Y => if ct true Y = d0 ∧ ct false Y = d1 then wt tb E (X.map cd) else 0
  show S (spl _) (fun p => H p.1 p.2) = _
  unfold il fl
  rw [show ∀ a b c d e f : List Of, (a ++ (b ++ (c ++ d))) ++ (e ++ f) = a ++ (b ++ (c ++ (d ++ (e ++ (f ++ []))))) by simp]
  rw [spl_rep']
  apply S_congr; intro r1 _; congr 1
  rw [spl_rep' _ _ _ fun X Y => H (_ ++ X) (_ ++ Y)]
  apply S_congr; intro r2 _; congr 1
  rw [spl_rep' _ _ _ fun X Y => H (_ ++ (_ ++ X)) (_ ++ (_ ++ Y))]
  apply S_congr; intro r3 _; congr 1
  rw [spl_rep' _ _ _ fun X Y => H (_ ++ (_ ++ (_ ++ X))) (_ ++ (_ ++ (_ ++ Y)))]
  apply S_congr; intro r4 _; congr 1
  rw [spl_rep' _ _ _ fun X Y => H (_ ++ (_ ++ (_ ++ (_ ++ X)))) (_ ++ (_ ++ (_ ++ (_ ++ Y))))]
  have inner : ∀ f0, (S (spl (List.replicate F1 (⟨.n, .n, false⟩ : Of) ++ [])) fun p =>
      H (List.replicate (i.o0 - r1) ⟨.n, .o, true⟩ ++ (List.replicate (i.o1 - r2) ⟨.n, .o, false⟩ ++ (List.replicate (i.g - r3) ⟨.n, .g, true⟩ ++
        (List.replicate (i.h - r4) ⟨.n, .h, false⟩ ++ (List.replicate (F0 - f0) ⟨.n, .n, true⟩ ++ p.1)))))
        (List.replicate r1 ⟨.n, .o, true⟩ ++ (List.replicate r2 ⟨.n, .o, false⟩ ++ (List.replicate r3 ⟨.n, .g, true⟩ ++
        (List.replicate r4 ⟨.n, .h, false⟩ ++ (List.replicate f0 ⟨.n, .n, true⟩ ++ p.2)))))) =
      S (List.range (F1 + 1)) fun f1 => ch F1 f1 * if r1 + r3 + f0 = d0 ∧ r2 + r4 + f1 = d1 then
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - f1) E else 0 := by
    intro f0
    rw [spl_rep' _ _ _ fun X Y => H (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ X))))) (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ Y)))))]
    apply S_congr; intro f1 _; congr 1
    simp only [spl, S_cons, S_nil, Nat.add_zero, List.append_nil, H]
    have a1 : ct true (List.replicate r1 (⟨.n, .o, true⟩ : Of) ++ (List.replicate r2 ⟨.n, .o, false⟩ ++ (List.replicate r3 ⟨.n, .g, true⟩ ++
        (List.replicate r4 ⟨.n, .h, false⟩ ++ (List.replicate f0 ⟨.n, .n, true⟩ ++ List.replicate f1 ⟨.n, .n, false⟩))))) = r1 + r3 + f0 := by
      unfold ct; simp [List.countP_append, List.countP_replicate]; omega
    have a2 : ct false (List.replicate r1 (⟨.n, .o, true⟩ : Of) ++ (List.replicate r2 ⟨.n, .o, false⟩ ++ (List.replicate r3 ⟨.n, .g, true⟩ ++
        (List.replicate r4 ⟨.n, .h, false⟩ ++ (List.replicate f0 ⟨.n, .n, true⟩ ++ List.replicate f1 ⟨.n, .n, false⟩))))) = r2 + r4 + f1 := by
      unfold ct; simp [List.countP_append, List.countP_replicate]; omega
    rw [a1, a2]
    split
    · unfold wt
      simp [cd, List.count_append, List.count_replicate]
    · rfl
  simp only [inner]
  -- the two last sums have at most one term each
  have e1 : ∀ f0 f1, (if r1 + r3 + f0 = d0 ∧ r2 + r4 + f1 = d1 then
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - f1) E else 0) =
      if d1 - (r2 + r4) = f1 then (if r2 + r4 ≤ d1 ∧ r1 + r3 + f0 = d0 then
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - f1) E else 0) else 0 := by
    intro f0 f1
    by_cases h1 : r1 + r3 + f0 = d0 <;> by_cases h2 : r2 + r4 + f1 = d1
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by omega), ite_eq_left ⟨by omega, h1⟩]
    · rw [ite_eq_right (fun h => h2 h.2)]; split
      · rw [ite_eq_right (by omega)]
      · rfl
    · rw [ite_eq_right (fun h => h1 h.1)]; split
      · rw [ite_eq_right (fun h => h1 h.2)]
      · rfl
    · rw [ite_eq_right (fun h => h1 h.1)]; split
      · rw [ite_eq_right (fun h => h1 h.2)]
      · rfl
  have e2 : ∀ f0, (S (List.range (F1 + 1)) fun f1 => ch F1 f1 * if r1 + r3 + f0 = d0 ∧ r2 + r4 + f1 = d1 then
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - f1) E else 0) =
      if d0 - (r1 + r3) = f0 then (if r1 + r3 ≤ d0 ∧ r2 + r4 ≤ d1 ∧ d1 ≤ r2 + r4 + F1 then ch F1 (d1 - (r2 + r4)) *
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - (d1 - (r2 + r4))) E else 0) else 0 := by
    intro f0
    simp only [e1]
    have : ∀ f1, (ch F1 f1 * if d1 - (r2 + r4) = f1 then (if r2 + r4 ≤ d1 ∧ r1 + r3 + f0 = d0 then
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - f1) E else 0) else 0) =
        if d1 - (r2 + r4) = f1 then ch F1 f1 * (if r2 + r4 ≤ d1 ∧ r1 + r3 + f0 = d0 then
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - f1) E else 0) else 0 := by
      intro f1; split
      · rfl
      · rw [Nat.mul_zero]
    simp only [this]
    rw [S_ite_eq (List.range (F1 + 1)) List.nodup_range (d1 - (r2 + r4)) fun f1 => ch F1 f1 * (if r2 + r4 ≤ d1 ∧ r1 + r3 + f0 = d0 then
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - f1) E else 0)]
    simp only [List.mem_range]
    by_cases h1 : r1 + r3 + f0 = d0 ∧ r2 + r4 ≤ d1
    · by_cases h2 : d1 ≤ r2 + r4 + F1
      · rw [ite_eq_left (by omega), ite_eq_left ⟨h1.2, h1.1⟩, ite_eq_left (by omega), ite_eq_left ⟨by omega, h1.2, h2⟩]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (fun h => h2 h.2.2)]
    · have hz : ¬ (r2 + r4 ≤ d1 ∧ r1 + r3 + f0 = d0) := fun h => h1 ⟨h.2, h.1⟩
      simp only [hz, ite_false, Nat.mul_zero, ite_self]
      symm; split
      · rw [ite_eq_right (by omega)]
      · rfl
  simp only [e2]
  have e3 : ∀ f0, (ch F0 f0 * if d0 - (r1 + r3) = f0 then (if r1 + r3 ≤ d0 ∧ r2 + r4 ≤ d1 ∧ d1 ≤ r2 + r4 + F1 then ch F1 (d1 - (r2 + r4)) *
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - (d1 - (r2 + r4))) E else 0) else 0) =
      if d0 - (r1 + r3) = f0 then ch F0 f0 * (if r1 + r3 ≤ d0 ∧ r2 + r4 ≤ d1 ∧ d1 ≤ r2 + r4 + F1 then ch F1 (d1 - (r2 + r4)) *
        tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - (d1 - (r2 + r4))) E else 0) else 0 := by
    intro f0; split
    · rfl
    · rw [Nat.mul_zero]
  simp only [e3]
  rw [S_ite_eq (List.range (F0 + 1)) List.nodup_range (d0 - (r1 + r3)) fun f0 => ch F0 f0 * (if r1 + r3 ≤ d0 ∧ r2 + r4 ≤ d1 ∧ d1 ≤ r2 + r4 + F1 then
        ch F1 (d1 - (r2 + r4)) * tb (i.o0 - r1) (i.o1 - r2) (i.g - r3) (i.h - r4) (F0 - f0) (F1 - (d1 - (r2 + r4))) E else 0)]
  simp only [List.mem_range]
  by_cases h1 : r1 + r3 ≤ d0 ∧ r2 + r4 ≤ d1 ∧ d1 ≤ r2 + r4 + F1
  · by_cases h2 : d0 ≤ r1 + r3 + F0
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left ⟨h1.1, h2, h1.2.1, h1.2.2⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (fun h => h2 h.2.1)]
  · rw [ite_eq_right h1, Nat.mul_zero, ite_self, ite_eq_right fun h => h1 ⟨h.1, h.2.2.1, h.2.2.2⟩]

end Chess.R5.T.Ex
