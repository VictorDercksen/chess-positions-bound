import ChessBound.R5TableSide
/-!
# Table of constants, part 6: the bounds for one side are checked by the kernel

`tb_ok`: if the checks succeed, `cf` and `wf` have all properties required in `Tb`.
-/

namespace Chess.R5.T
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

/-! ## Vectors of states -/

abbrev Vt := List (List (List (List (List (List Nat)))))

noncomputable def getV (V : Vt) : Fn := fun c q r n d l =>
  nth (nth (nth (nth (nth (nth V [] c) [] q) [] r) [] n) [] d) 0 l

noncomputable def mkV (G : Fn) : Vt :=
  (List.range 2).map fun c => (List.range 2).map fun q => (List.range 3).map fun r => (List.range 3).map fun n =>
    (List.range 2).map fun d => (List.range 2).map fun l => G c q r n d l

/-- Equal on all states. -/
def Req (G G' : Fn) : Prop := ∀ c q r n d l, c < 2 → q < 2 → r < 3 → n < 3 → d < 2 → l < 2 → G c q r n d l = G' c q r n d l

theorem getV_mkV (G : Fn) : Req (getV (mkV G)) G := by
  intro c q r n d l h1 h2 h3 h4 h5 h6
  unfold getV mkV
  rw [nth_map 2 c h1, nth_map 2 q h2, nth_map 3 r h3, nth_map 3 n h4, nth_map 2 d h5, nth_map 2 l h6]

theorem htm_congr (f : Fl) (k : Kind) (c : Nat) (g g' : Nat → Nat) (h : ∀ i ≤ c, g i = g' i) : htm f k c g = htm f k c g' := by
  unfold htm
  cases hits f k with
  | false => exact h c (Nat.le_refl _)
  | true => cases c with
    | zero => rfl
    | succ c => exact h c (by omega)

theorem inc_congr (b : Bool) (y y' z z' : Nat) (h : b = true → y = y') (h' : z = z') : inc b y z = inc b y' z' := by
  cases b with
  | false => rw [h']; rfl
  | true => exact h rfl

theorem stepS_congr (x : Fl × Bool) {G G' : Fn} (h : Req G G') : Req (stepS x G) (stepS x G') := by
  intro c q r n d l h1 h2 h3 h4 h5 h6
  unfold stepS
  congr 1
  · exact htm_congr _ _ _ _ _ fun i hi => inc_congr _ _ _ _ _
      (fun e => h _ _ _ _ _ _ (by omega) h2 h3 (by rw [Nat.blt_eq] at e; omega) h5 h6) (h _ _ _ _ _ _ (by omega) h2 h3 h4 h5 h6)
  congr 1
  · refine htm_congr _ _ _ _ _ fun i hi => ?_
    cases x.2 with
    | false =>
      exact inc_congr _ _ _ _ _ (fun e => h _ _ _ _ _ _ (by omega) h2 h3 h4 h5 (by rw [Nat.blt_eq] at e; omega))
        (h _ _ _ _ _ _ (by omega) h2 h3 h4 h5 h6)
    | true =>
      exact inc_congr _ _ _ _ _ (fun e => h _ _ _ _ _ _ (by omega) h2 h3 h4 (by rw [Nat.blt_eq] at e; omega) h6)
        (h _ _ _ _ _ _ (by omega) h2 h3 h4 h5 h6)
  congr 1
  · exact htm_congr _ _ _ _ _ fun i hi => inc_congr _ _ _ _ _
      (fun e => h _ _ _ _ _ _ (by omega) h2 (by rw [Nat.blt_eq] at e; omega) h4 h5 h6) (h _ _ _ _ _ _ (by omega) h2 h3 h4 h5 h6)
  · exact htm_congr _ _ _ _ _ fun i hi => inc_congr _ _ _ _ _
      (fun e => h _ _ _ _ _ _ (by omega) (by rw [Nat.blt_eq] at e; omega) h3 h4 h5 h6) (h _ _ _ _ _ _ (by omega) h2 h3 h4 h5 h6)

theorem Req.trans {G G' G'' : Fn} (h : Req G G') (h' : Req G' G'') : Req G G'' :=
  fun c q r n d l h1 h2 h3 h4 h5 h6 => (h c q r n d l h1 h2 h3 h4 h5 h6).trans (h' c q r n d l h1 h2 h3 h4 h5 h6)

noncomputable def vstep (x : Fl × Bool) (V : Vt) : Vt := mkV (stepS x (getV V))
noncomputable def iterV (n : Nat) (x : Fl × Bool) (V : Vt) : Vt := Nat.rec V (fun _ W => vstep x W) n

theorem vstep_ok {V : Vt} {G : Fn} (x : Fl × Bool) (h : Req (getV V) G) : Req (getV (vstep x V)) (stepS x G) :=
  (getV_mkV _).trans (stepS_congr x h)

theorem iter_GF {V : Vt} {L : List (Fl × Bool)} (n : Nat) (x : Fl × Bool) (h : Req (getV V) (GF L)) :
    Req (getV (iterV n x V)) (GF (List.replicate n x ++ L)) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [List.replicate_succ]; exact vstep_ok x ih

/-! ## Many lists in one number -/

def Yb : Nat := xb ^ 16

noncomputable def PG : List (List (Fl × Bool)) → Fn
  | [] => fun _ _ _ _ _ _ => 0
  | L :: Ls => fun c q r n d l => GF L c q r n d l + Yb * PG Ls c q r n d l

theorem htm_lin (f : Fl) (k : Kind) (c : Nat) (g g' : Nat → Nat) (a : Nat) :
    htm f k c (fun c => g c + a * g' c) = htm f k c g + a * htm f k c g' := by
  unfold htm
  cases hits f k with
  | false => rfl
  | true => cases c <;> rfl

theorem inc_lin (b : Bool) (y y' z z' a : Nat) : inc b (y + a * y') (z + a * z') = inc b y z + a * inc b y' z' := by
  cases b with
  | true => rfl
  | false =>
    show xb * (z + a * z') = xb * z + a * (xb * z')
    rw [Nat.mul_add]; congr 1; ac_rfl

theorem stepS_lin (x : Fl × Bool) (G G' : Fn) (a : Nat) :
    stepS x (fun c q r n d l => G c q r n d l + a * G' c q r n d l) = fun c q r n d l => stepS x G c q r n d l + a * stepS x G' c q r n d l := by
  funext c q r n d l
  obtain ⟨f, b⟩ := x
  unfold stepS
  simp only [Nat.add_eq]
  cases b with
  | false => simp only [inc_lin, htm_lin, Nat.mul_add]; omega
  | true => simp only [inc_lin, htm_lin, Nat.mul_add]; omega

theorem stepS_zero (x : Fl × Bool) : stepS x (fun _ _ _ _ _ _ => 0) = fun _ _ _ _ _ _ => 0 := by
  have h := stepS_lin x (fun _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ => 0) 1
  funext c q r n d l
  have h1 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h c) q) r) n) d) l
  simp only [Nat.mul_zero, Nat.add_zero, Nat.one_mul] at h1
  omega

theorem stepS_PG (x : Fl × Bool) (Ls : List (List (Fl × Bool))) : stepS x (PG Ls) = PG (Ls.map (x :: ·)) := by
  induction Ls with
  | nil => exact stepS_zero x
  | cons L Ls ih =>
    unfold PG
    rw [stepS_lin, ih]; rfl

theorem iter_PG {V : Vt} {Ls : List (List (Fl × Bool))} (n : Nat) (x : Fl × Bool) (h : Req (getV V) (PG Ls)) :
    Req (getV (iterV n x V)) (PG (Ls.map (List.replicate n x ++ ·))) := by
  induction n with
  | zero =>
    have e : Ls.map (List.replicate 0 x ++ ·) = Ls := by simp
    rw [e]; exact h
  | succ n ih =>
    have := vstep_ok x ih
    rw [stepS_PG, List.map_map] at this
    exact this

/-! ## Class vectors with colors -/

/-- Men with a class: `a` dark and `b` light on orthogonal lines, `g` on diagonals, `h` at a knight's move. -/
def flg (γ : Bool) (p : Nat × Nat × Nat × Nat) : List (Fl × Bool) :=
  List.replicate p.1 (.o, true) ++ (List.replicate p.2.1 (.o, false) ++ (List.replicate p.2.2.1 (.g, γ) ++
    (List.replicate p.2.2.2 (.h, false) ++ [])))

noncomputable def vF (γ : Bool) (p : Nat × Nat × Nat × Nat) : Vt :=
  match p with
  | (a, b, g, h) => iterV a (.o, true) (iterV b (.o, false) (iterV g (.g, γ) (iterV h (.h, false) (mkV fun _ _ _ _ _ _ => 1))))

theorem vF_ok (γ : Bool) (p : Nat × Nat × Nat × Nat) : Req (getV (vF γ p)) (GF (flg γ p)) := by
  obtain ⟨a, b, g, h⟩ := p
  exact iter_GF _ _ (iter_GF _ _ (iter_GF _ _ (iter_GF _ _ (getV_mkV _))))

noncomputable def hor (γ : Bool) (ps : List (Nat × Nat × Nat × Nat)) : Fn := fun c q r n d l =>
  List.rec 0 (fun p _ ih => Nat.add (getV (vF γ p) c q r n d l) (Nat.mul Yb ih)) ps

theorem hor_ok (γ : Bool) (ps : List (Nat × Nat × Nat × Nat)) : Req (hor γ ps) (PG (ps.map (flg γ))) := by
  induction ps with
  | nil => intro c q r n d l _ _ _ _ _ _; rfl
  | cons p ps ih =>
    intro c q r n d l h1 h2 h3 h4 h5 h6
    show getV (vF γ p) c q r n d l + Yb * hor γ ps c q r n d l = GF (flg γ p) c q r n d l + Yb * PG (ps.map (flg γ)) c q r n d l
    rw [vF_ok γ p c q r n d l h1 h2 h3 h4 h5 h6, ih c q r n d l h1 h2 h3 h4 h5 h6]

/-- Sums of the first digits are at most the limits. -/
noncomputable def cumle (lim : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ => true) (fun _ ih E acc x =>
    and (Nat.ble (Nat.add acc (Nat.mod x xb)) (lim E)) (ih (Nat.succ E) (Nat.add acc (Nat.mod x xb)) (Nat.div x xb))) n

theorem cumle_ok (lim : Nat → Nat) (n : Nat) : ∀ E acc x, cumle lim n E acc x = true → ∀ j < n,
    acc + S (List.range (j + 1)) (fun e => x / xb ^ e % xb) ≤ lim (E + j) := by
  induction n with
  | zero => intro _ _ _ _ j hj; omega
  | succ n ih =>
    intro E acc x h j hj
    have h : (Nat.ble (acc + x % xb) (lim E) && cumle lim n (E + 1) (acc + x % xb) (x / xb)) = true := h
    rw [Bool.and_eq_true] at h
    have h1 := Nat.le_of_ble_eq_true h.1
    cases j with
    | zero => simpa [List.range_succ] using h1
    | succ j =>
      have h2 := ih _ _ _ h.2 j (by omega)
      rw [S_range_succ']
      simp only [Nat.pow_zero, Nat.div_one]
      rw [show E + (j + 1) = E + 1 + j by omega]
      refine Nat.le_trans (Nat.le_of_eq ?_) h2
      rw [Nat.add_assoc]; congr 2
      apply S_congr; intro e _
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm xb]

noncomputable def chkP (lim : (Nat × Nat × Nat × Nat) → Nat → Nat) (ps : List (Nat × Nat × Nat × Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih N => and (cumle (lim p) 9 0 0 (Nat.mod N Yb)) (ih (Nat.div N Yb))) ps

/-- Class vectors with `u` men; `a5 = 1`: no dark men on orthogonal lines. -/
def pats (a5 u : Nat) : List (Nat × Nat × Nat × Nat) :=
  ((List.range a5).flatMap fun a => (List.range (5 - a)).flatMap fun b => (List.range 5).flatMap fun g => (List.range 9).map fun h =>
    (a, b, g, h)).filter fun p => Nat.beq (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) u

noncomputable def chkU (γ : Bool) (c a5 : Nat) (lim : Nat → (Nat × Nat × Nat × Nat) → Nat → Nat) (u : Nat) : Bool :=
  (List.range (16 - u)).all fun F => (List.range (F + 1)).all fun fd =>
    chkP (lim F) (pats a5 u) (getV (iterV fd (.n, true) (iterV (F - fd) (.n, false) (mkV (hor γ (pats a5 u))))) c 0 0 0 0 0)

theorem chkP_ok (lim : (Nat × Nat × Nat × Nat) → Nat → Nat) (c : Nat) (e : (Nat × Nat × Nat × Nat) → List (Fl × Bool))
    (ps : List (Nat × Nat × Nat × Nat)) (hl : ∀ p ∈ ps, (e p).length ≤ 15) (h : chkP lim ps (PG (ps.map e) c 0 0 0 0 0) = true) :
    ∀ p ∈ ps, ∀ E < 9, WW c E (e p) ≤ lim p E := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    have h : (cumle (lim p) 9 0 0 (PG ((p :: ps).map e) c 0 0 0 0 0 % Yb) && chkP lim ps (PG ((p :: ps).map e) c 0 0 0 0 0 / Yb)) = true := h
    have e1 : PG ((p :: ps).map e) c 0 0 0 0 0 = GF (e p) c 0 0 0 0 0 + Yb * PG (ps.map e) c 0 0 0 0 0 := rfl
    have h1 := GF_digits c (e p) (hl p List.mem_cons_self)
    have hY : 0 < Yb := by decide
    have h0 : GF (e p) c 0 0 0 0 0 < Yb := h1.1
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt h0, Nat.zero_add,
      Bool.and_eq_true] at h
    intro p' hp' E hE
    rcases List.mem_cons.1 hp' with rfl | hp'
    · have := cumle_ok _ _ _ _ _ h.1 E hE
      rw [h1.2 E]
      simpa using this
    · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h.2 p' hp' E hE

theorem mem_pats {a5 u a b g h : Nat} (h1 : a < a5) (h2 : a + b ≤ 4) (h3 : g ≤ 4) (h4 : h ≤ 8) (h5 : a + b + g + h = u) :
    (a, b, g, h) ∈ pats a5 u := by
  unfold pats
  rw [List.mem_filter]
  refine ⟨?_, (beq_iff _ _).2 h5⟩
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, h1, b, by omega, g, by omega, h, by omega, rfl⟩

theorem chkU_ok {γ : Bool} {c a5 : Nat} (hc : c < 2) {lim : Nat → (Nat × Nat × Nat × Nat) → Nat → Nat} {u : Nat}
    (h : chkU γ c a5 lim u = true) {a b g k fd fl : Nat} (h1 : a < a5) (h2 : a + b ≤ 4) (h3 : g ≤ 4) (h4 : k ≤ 8)
    (h5 : a + b + g + k = u) (h6 : fd + fl + u ≤ 15) {E : Nat} (hE : E ≤ 8) :
    WW c E (List.replicate fd (.n, true) ++ (List.replicate fl (.n, false) ++ flg γ (a, b, g, k))) ≤ lim (fd + fl) (a, b, g, k) E := by
  have h7 := List.all_eq_true.1 (List.all_eq_true.1 h (fd + fl) (List.mem_range.2 (by omega))) fd (List.mem_range.2 (by omega))
  rw [show fd + fl - fd = fl by omega,
    iter_PG fd (.n, true) (iter_PG fl (.n, false) ((getV_mkV _).trans (hor_ok γ (pats a5 u)))) c 0 0 0 0 0 hc (by omega) (by omega) (by omega)
      (by omega) (by omega), List.map_map, List.map_map] at h7
  refine chkP_ok _ c _ (pats a5 u) (fun p hp => ?_) h7 (a, b, g, k) (mem_pats h1 h2 h3 h4 h5) E (by omega)
  have := (beq_iff _ _).1 (List.mem_filter.1 hp).2
  simp only [Function.comp, List.length_append, List.length_replicate, flg, List.length_nil]
  omega

/-! ## The limits -/

noncomputable def limM (F : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat := cf F (45 * (p.1 + p.2.1) + 9 * p.2.2.1 + p.2.2.2) E

noncomputable def wcum (F k E : Nat) : Nat := Nat.rec (wf F k 0) (fun e ih => Nat.add ih (wf F k (Nat.succ e))) E

theorem wcum_eq (F k E : Nat) : wcum F k E = S (List.range (E + 1)) (wf F k) := by
  induction E with
  | zero => show wf F k 0 = _; simp [List.range_succ]
  | succ E ih => rw [S_range_succ, ← ih]; rfl

noncomputable def limD (F : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat := wcum F (45 * (p.1 + p.2.1) + 9 * p.2.2.1 + p.2.2.2) E

/-- Normal form of a list of classes with colors. -/
theorem canonL (γ : Bool) (L : List (Fl × Bool)) (h1 : L.count (.g, !γ) = 0) (h2 : L.count (.h, true) = 0) :
    L.Perm (List.replicate (L.count (.n, true)) (.n, true) ++ (List.replicate (L.count (.n, false)) (.n, false) ++
      flg γ (L.count (.o, true), L.count (.o, false), L.count (.g, γ), L.count (.h, false)))) := by
  rw [List.perm_iff_count]
  intro x
  unfold flg
  simp only [List.count_append, List.count_replicate, List.count_nil]
  obtain ⟨f, b⟩ := x
  cases f <;> cases b <;> simp
  · cases γ <;> simp_all
  · cases γ <;> simp_all
  · exact h2

theorem count_two (L : List (Fl × Bool)) (f : Fl) : L.countP (fun x => decide (x.1 = f)) = L.count (f, true) + L.count (f, false) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.countP_cons, List.count_cons, List.count_cons, ih]
    obtain ⟨g, b⟩ := x
    by_cases h : g = f
    · subst h; cases b <;> simp <;> omega
    · simp [h]

theorem length_four (L : List (Fl × Bool)) : L.length = L.countP (fun x => decide (x.1 = .n)) + L.countP (fun x => decide (x.1 = .o)) +
    L.countP (fun x => decide (x.1 = .g)) + L.countP (fun x => decide (x.1 = .h)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.length_cons, List.countP_cons]
    obtain ⟨g, b⟩ := x
    cases g <;> simp <;> omega

/-- The bound for one side for colors in normal form. -/
theorem side_ok {γ : Bool} {c a5 : Nat} (hc : c < 2) {lim : Nat → (Nat × Nat × Nat × Nat) → Nat → Nat} {G : Nat → Nat → Nat → Nat}
    (hG : ∀ F p E, lim F p E = G F (45 * (p.1 + p.2.1) + 9 * p.2.2.1 + p.2.2.2) E)
    (h : ∀ u < 17, chkU γ c a5 lim u = true) (L : List (Fl × Bool)) (h1 : L.count (.g, !γ) = 0) (h2 : L.count (.h, true) = 0)
    (h3 : L.count (.o, true) < a5) (ho : L.countP (fun x => decide (x.1 = .o)) ≤ 4) (hg : L.countP (fun x => decide (x.1 = .g)) ≤ 4)
    (hh : L.countP (fun x => decide (x.1 = .h)) ≤ 8) {E : Nat} (hE : E ≤ 8) :
    WW c E L ≤ G (L.countP fun x => decide (x.1 = .n))
      (45 * L.countP (fun x => decide (x.1 = .o)) + 9 * L.countP (fun x => decide (x.1 = .g)) + L.countP (fun x => decide (x.1 = .h))) E := by
  by_cases hl : 16 ≤ L.length
  · rw [WW_large c E hE L hl]; exact Nat.zero_le _
  · have hlen := length_four L
    have c1 := count_two L .n
    have c2 := count_two L .o
    have c3 := count_two L .g
    have c4 := count_two L .h
    have c5 : L.count (.g, true) + L.count (.g, false) = L.count (.g, γ) := by cases γ <;> simp_all
    rw [WW_perm c E (canonL γ L h1 h2)]
    refine Nat.le_trans (chkU_ok hc (h (L.count (.o, true) + L.count (.o, false) + L.count (.g, γ) + L.count (.h, false)) (by omega)) h3
      (by omega) (by omega) (by omega) rfl (by omega) hE) (Nat.le_of_eq ?_)
    rw [hG, c1, c2, c3, c4, c5, h2, Nat.zero_add]

/-! ## The other properties -/

noncomputable def chkMono : Bool := (List.range 16).all fun F => (List.range 225).all fun k => (List.range 8).all fun E =>
  Nat.ble (cf F k E) (cf F k (E + 1))

/-- One man with a class instead of one without a class: not more letters. -/
noncomputable def chkF (g : Nat → Nat → Nat → Nat) (F : Nat) : Bool := (List.range 225).all fun k => (List.range 9).all fun E =>
  let y := g (F + 1) k E
  (Nat.ble 4 (k / 45) || Nat.ble (g F (k + 45) E) y) && ((Nat.ble 4 (k / 9 % 5) || Nat.ble (g F (k + 9) E) y) &&
    (Nat.ble 8 (k % 9) || Nat.ble (g F (k + 1) E) y))

theorem chkF_ok {g : Nat → Nat → Nat → Nat} (h16 : ∀ F k E, 16 ≤ F → g F k E = 0) (h : ∀ F < 16, chkF g F = true) (κ : Fl → Nat) (x : Fl) (E : Nat)
    (hx : x ≠ .n) (hL : Lim (bump x κ)) (hE : E ≤ 8) : liftK g (bump x κ) E ≤ liftK g (bump .n κ) E := by
  unfold liftK
  have e0 : bump x κ .n = κ .n := by unfold bump; rw [ite_eq_right hx]; rfl
  rw [e0]
  by_cases hF : 16 ≤ κ .n
  · rw [h16 _ _ _ hF]; exact Nat.zero_le _
  · obtain ⟨l1, l2, l3⟩ := hL
    unfold bump at l1 l2 l3
    have hk : 45 * κ .o + 9 * κ .g + κ .h < 225 := by omega
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 (h (κ .n) (by omega)) _ (List.mem_range.2 hk)) E (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
    obtain ⟨a1, a2, a3⟩ := h1
    have e1 : ix (bump .n κ .o, bump .n κ .g, bump .n κ .h) = 45 * κ .o + 9 * κ .g + κ .h := by simp [ix, bump]
    rw [e1, show bump .n κ .n = κ .n + 1 by simp [bump]]
    cases x with
    | n => exact absurd rfl hx
    | o =>
      simp at l1 l2 l3
      rw [show ix (bump .o κ .o, bump .o κ .g, bump .o κ .h) = 45 * κ .o + 9 * κ .g + κ .h + 45 by simp [ix, bump]; omega]
      rcases a1 with a1 | a1
      · have := Nat.le_of_ble_eq_true a1; omega
      · exact Nat.le_of_ble_eq_true a1
    | g =>
      simp at l1 l2 l3
      rw [show ix (bump .g κ .o, bump .g κ .g, bump .g κ .h) = 45 * κ .o + 9 * κ .g + κ .h + 9 by simp [ix, bump]; omega]
      rcases a2 with a1 | a1
      · have := Nat.le_of_ble_eq_true a1; omega
      · exact Nat.le_of_ble_eq_true a1
    | h =>
      simp at l1 l2 l3
      rw [show ix (bump .h κ .o, bump .h κ .g, bump .h κ .h) = 45 * κ .o + 9 * κ .g + κ .h + 1 by simp [ix, bump]; omega]
      rcases a3 with a1 | a1
      · have := Nat.le_of_ble_eq_true a1; omega
      · exact Nat.le_of_ble_eq_true a1

/-- All checks together give the properties of the bounds for one side. -/
theorem tb_ok (hl : wdP.length = 16) (hM : ∀ u < 17, chkU true 1 1 limM u = true) (hD : ∀ u < 17, chkU false 0 5 limD u = true)
    (hm : chkMono = true) (h3 : ∀ F < 16, chkF cf F = true) (h2 : ∀ F < 16, chkF wf F = true) : Tb (liftK cf) (liftK wf) where
  M := by
    have key : ∀ (X : List (Fl × Bool)) (E : Nat), E ≤ 8 → X.count (.g, false) = 0 → X.count (.h, true) = 0 → X.count (.o, true) = 0 →
        X.countP (fun x => decide (x.1 = .o)) ≤ 4 → X.countP (fun x => decide (x.1 = .g)) ≤ 4 → X.countP (fun x => decide (x.1 = .h)) ≤ 8 →
        WW 1 E X ≤ liftK cf (fun f => X.countP fun x => decide (x.1 = f)) E := fun X E hE a1 a2 a3 b1 b2 b3 =>
      side_ok (γ := true) (by omega) (fun _ _ _ => rfl) hM X a1 a2 (by omega) b1 b2 b3 hE
    intro X E c hE hc hL
    rw [wm_WW]
    have e1 : ∀ f, kd (X.map fl2) f = (X.map fun x => (x.d, x.dark)).countP fun x => decide (x.1 = f) := by
      intro f; unfold kd; rw [List.countP_map, List.countP_map]; rfl
    have c0 : ∀ (f : Fl) (b : Bool), (∀ x ∈ X, x.d = f → x.dark = !b) → (X.map fun x => (x.d, x.dark)).count (f, b) = 0 := by
      intro f b h
      rw [List.count_eq_zero]; intro hm
      obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
      have := h x hx (congrArg Prod.fst hx2)
      have e2 := congrArg Prod.snd hx2
      simp only at e2; rw [e2] at this; cases b <;> cases this
    have hL' : Lim fun f => (X.map fun x => (x.d, x.dark)).countP fun x => decide (x.1 = f) := hL.mono fun f => Nat.le_of_eq (e1 f).symm
    rw [show kd (X.map fl2) = _ from funext e1]
    cases c with
    | false =>
      exact key _ E hE (c0 .g false fun x hx h => (hc x hx).2.2 h) (c0 .h true fun x hx h => (hc x hx).2.1 h)
        (c0 .o true fun x hx h => (hc x hx).1 h) hL'.1 hL'.2.1 hL'.2.2
    | true =>
      rw [WW_flip]
      have e2 : ∀ f, ((X.map fun x => (x.d, x.dark)).map fun x => (x.1, !x.2)).countP (fun x => decide (x.1 = f)) =
          (X.map fun x => (x.d, x.dark)).countP fun x => decide (x.1 = f) := by intro f; rw [List.countP_map]; rfl
      have c1 : ∀ (f : Fl) (b : Bool), ((X.map fun x => (x.d, x.dark)).map fun x => (x.1, !x.2)).count (f, b) =
          (X.map fun x => (x.d, x.dark)).count (f, !b) := by
        intro f b; unfold List.count; rw [List.countP_map]; apply List.countP_congr; intro x _
        simp only [Function.comp, beq_iff_eq, Prod.ext_iff]; cases x.2 <;> cases b <;> simp
      rw [show (fun f => (X.map fun x => (x.d, x.dark)).countP fun x => decide (x.1 = f)) = _ from funext fun f => (e2 f).symm]
      refine key _ E hE ?_ ?_ ?_ ?_ ?_ ?_
      · rw [c1]; exact c0 .g true fun x hx h => (hc x hx).2.2 h
      · rw [c1]; exact c0 .h false fun x hx h => (hc x hx).2.1 h
      · rw [c1]; exact c0 .o false fun x hx h => (hc x hx).1 h
      · rw [e2]; exact hL'.1
      · rw [e2]; exact hL'.2.1
      · rw [e2]; exact hL'.2.2
  D := by
    have key : ∀ (X : List (Fl × Bool)) (E : Nat), E ≤ 8 → X.count (.h, true) = 0 →
        X.countP (fun x => decide (x.1 = .o)) ≤ 4 → X.countP (fun x => decide (x.1 = .g)) ≤ 4 → X.countP (fun x => decide (x.1 = .h)) ≤ 8 →
        WW 0 E X ≤ S (List.range (E + 1)) (liftK wf fun f => X.countP fun x => decide (x.1 = f)) := by
      intro X E hE a2 b1 b2 b3
      rw [WW_diag]
      have e2 : ∀ f, (X.map fun x => (x.1, if x.1 = .g then false else x.2)).countP (fun x => decide (x.1 = f)) =
          X.countP fun x => decide (x.1 = f) := by intro f; rw [List.countP_map]; rfl
      have a1 : (X.map fun x => (x.1, if x.1 = .g then false else x.2)).count (.g, true) = 0 := by
        rw [List.count_eq_zero]; intro hm
        obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
        have e3 := congrArg Prod.fst hx2
        have e4 := congrArg Prod.snd hx2
        simp only at e3 e4; rw [ite_eq_left e3] at e4; cases e4
      have a3 : (X.map fun x => (x.1, if x.1 = .g then false else x.2)).count (.h, true) = 0 := by
        rw [List.count_eq_zero]; intro hm
        obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
        have e3 := congrArg Prod.fst hx2
        have e4 := congrArg Prod.snd hx2
        simp only at e3 e4
        rw [ite_eq_right (by rw [e3]; decide)] at e4
        exact List.count_eq_zero.1 a2 (by rw [← e3, ← e4]; exact hx)
      have := side_ok (γ := false) (c := 0) (a5 := 5) (lim := limD) (G := wcum) (by omega) (fun _ _ _ => rfl) hD _ a1 a3
        (by have := count_two (X.map fun x => (x.1, if x.1 = .g then false else x.2)) .o; rw [e2] at this; omega)
        (by rw [e2]; exact b1) (by rw [e2]; exact b2) (by rw [e2]; exact b3) hE
      rw [e2, e2, e2, e2, wcum_eq] at this
      exact this
    intro X E c hE hc hL
    rw [wdx_WW]
    have e1 : ∀ f, km (X.map fl2) f = (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f) := by
      intro f; unfold km; rw [List.countP_map, List.countP_map]; rfl
    have hL' : Lim fun f => (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f) := hL.mono fun f => Nat.le_of_eq (e1 f).symm
    have c0 : ∀ b : Bool, c = !b → (X.map fun x => (x.m, x.dark)).count (.h, b) = 0 := by
      intro b hb
      rw [List.count_eq_zero]; intro hm
      obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hm
      have := hc x hx (congrArg Prod.fst hx2)
      have e2 := congrArg Prod.snd hx2
      simp only at e2; rw [e2, hb] at this; cases b <;> cases this
    rw [show km (X.map fl2) = _ from funext e1]
    cases c with
    | false =>
      exact key _ E hE (c0 true rfl) hL'.1 hL'.2.1 hL'.2.2
    | true =>
      rw [WW_flip]
      have e2 : ∀ f, ((X.map fun x => (x.m, x.dark)).map fun x => (x.1, !x.2)).countP (fun x => decide (x.1 = f)) =
          (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f) := by intro f; rw [List.countP_map]; rfl
      have c1 : ((X.map fun x => (x.m, x.dark)).map fun x => (x.1, !x.2)).count (.h, true) =
          (X.map fun x => (x.m, x.dark)).count (.h, false) := by
        unfold List.count; rw [List.countP_map]; apply List.countP_congr; intro x _
        simp only [Function.comp, beq_iff_eq, Prod.ext_iff]; cases x.2 <;> simp
      rw [show (fun f => (X.map fun x => (x.m, x.dark)).countP fun x => decide (x.1 = f)) = _ from funext fun f => (e2 f).symm]
      refine key _ E hE (by rw [c1]; exact c0 false rfl) ?_ ?_ ?_
      · rw [e2]; exact hL'.1
      · rw [e2]; exact hL'.2.1
      · rw [e2]; exact hL'.2.2
  mono := by
    intro κ E hL hE
    unfold liftK
    by_cases hF : 16 ≤ κ .n
    · rw [cf_16 _ _ _ hF]; exact Nat.zero_le _
    · have hk : ix (κ .o, κ .g, κ .h) < 225 := by obtain ⟨l1, l2, l3⟩ := hL; unfold ix; simp only; omega
      exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hm (κ .n) (List.mem_range.2 (by omega))) _
        (List.mem_range.2 hk)) E (List.mem_range.2 hE))
  p3 := fun κ x E hx hL hE => chkF_ok (fun F k E h => cf_16 F k E h) h3 κ x E hx hL hE
  p2 := fun κ x E hx hL hE => chkF_ok (fun F k E h => wf_16 hl F k E h) h2 κ x E hx hL hE

end Chess.R5.T
