import ChessBound.R6TabKer
import ChessBound.R5TableSideK
import ChessBound.R6TabData
import ChessBound.R6Iface
/-!
# Table for typed squares, part 4: letters of `M`, with marked men and with any colors on orthogonal squares

`wm2 mk E X`: letters for the men `X` of `M` without an attacker of `D`'s king together with the kinds of the marked men `mk`. A marked man
only changes the state in which the generating function of `R5TableSide` starts (`ev`), so all types of patterns share one computation.
-/

namespace Chess.R5.T.Typ
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

/-! ## Marked men as a start state -/

/-- Marked men of the kinds `κ` in front, bishops on dark squares. -/
def mm (κ : List Kind) : List Cz := κ.map fun k => ((.n, true), k)

/-- Value of `G` after the marked men `κ`. -/
noncomputable def ev (G : Fn) (κ : List Kind) : Nat → Nat → Nat → Nat → Nat → Nat :=
  List.rec (fun q r n d l => G 0 q r n d l) (fun k _ ih q r n d l => Kind.rec (motive := fun _ => Nat)
    0 (inc (Nat.blt n 2) (ih q r (n + 1) d l) (ih q r n d l)) (inc (Nat.blt d 1) (ih q r n (d + 1) l) (ih q r n d l))
    (inc (Nat.blt r 2) (ih q (r + 1) n d l) (ih q r n d l)) (inc (Nat.blt q 1) (ih (q + 1) r n d l) (ih q r n d l)) 0 k) κ

theorem ev_nil (G : Fn) (q r n d l : Nat) : ev G [] q r n d l = G 0 q r n d l := rfl
theorem ev_N (G : Fn) (κ : List Kind) (q r n d l : Nat) :
    ev G (.knight :: κ) q r n d l = inc (Nat.blt n 2) (ev G κ q r (n + 1) d l) (ev G κ q r n d l) := rfl
theorem ev_B (G : Fn) (κ : List Kind) (q r n d l : Nat) :
    ev G (.bishop :: κ) q r n d l = inc (Nat.blt d 1) (ev G κ q r n (d + 1) l) (ev G κ q r n d l) := rfl
theorem ev_R (G : Fn) (κ : List Kind) (q r n d l : Nat) :
    ev G (.rook :: κ) q r n d l = inc (Nat.blt r 2) (ev G κ q (r + 1) n d l) (ev G κ q r n d l) := rfl
theorem ev_Q (G : Fn) (κ : List Kind) (q r n d l : Nat) :
    ev G (.queen :: κ) q r n d l = inc (Nat.blt q 1) (ev G κ (q + 1) r n d l) (ev G κ q r n d l) := rfl

theorem K4_cases {k : Kind} (h : k ∈ K4) : k = .knight ∨ k = .bishop ∨ k = .rook ∨ k = .queen := by simpa [K4] using h

theorem ev_GF (L : List (Fl × Bool)) (κ : List Kind) (hκ : ∀ k ∈ κ, k ∈ K4) : ∀ q r n d l, q ≤ 1 → r ≤ 2 → n ≤ 2 → d ≤ 1 → l ≤ 1 →
    ev (GF L) κ q r n d l =
      S (pi (L.map fun _ => K4)) fun u => if hc (L.zip u) ≤ 0 then xb ^ exS q r n d l (mm κ ++ L.zip u) else 0 := by
  induction κ with
  | nil => intro q r n d l h1 h2 h3 h4 h5; rw [ev_nil, GF_eq L 0 q r n d l h1 h2 h3 h4 h5]; rfl
  | cons k κ ih =>
    intro q r n d l h1 h2 h3 h4 h5
    have ih := ih fun k hk => hκ k (List.mem_cons_of_mem _ hk)
    have base := ih q r n d l h1 h2 h3 h4 h5
    rcases K4_cases (hκ k List.mem_cons_self) with rfl | rfl | rfl | rfl
    · rw [ev_N, inc_eq _ _ 0 (fun u => L.zip u) _ _ (fun z => exS q r (n + 1) d l (mm κ ++ z)) (fun z => exS q r n d l (mm κ ++ z))
        (fun h => ih q r (n + 1) d l h1 h2 (by rw [Nat.blt_eq] at h; omega) h4 h5) base]
      simp only [exS_N h3 (.n, true)]; rfl
    · rw [ev_B, inc_eq _ _ 0 (fun u => L.zip u) _ _ (fun z => exS q r n (d + 1) l (mm κ ++ z)) (fun z => exS q r n d l (mm κ ++ z))
        (fun h => ih q r n (d + 1) l h1 h2 h3 (by rw [Nat.blt_eq] at h; omega) h5) base]
      simp only [exS_D h4 .n]; rfl
    · rw [ev_R, inc_eq _ _ 0 (fun u => L.zip u) _ _ (fun z => exS q (r + 1) n d l (mm κ ++ z)) (fun z => exS q r n d l (mm κ ++ z))
        (fun h => ih q (r + 1) n d l h1 (by rw [Nat.blt_eq] at h; omega) h3 h4 h5) base]
      simp only [exS_R h2 (.n, true)]; rfl
    · rw [ev_Q, inc_eq _ _ 0 (fun u => L.zip u) _ _ (fun z => exS (q + 1) r n d l (mm κ ++ z)) (fun z => exS q r n d l (mm κ ++ z))
        (fun h => ih (q + 1) r n d l (by rw [Nat.blt_eq] at h; omega) h2 h3 h4 h5) base]
      simp only [exS_Q h1 (.n, true)]; rfl

theorem ev_congr {G G' : Fn} (h : Req G G') (κ : List Kind) (hκ : ∀ k ∈ κ, k ∈ K4) : ∀ q r n d l, q < 2 → r < 3 → n < 3 → d < 2 → l < 2 →
    ev G κ q r n d l = ev G' κ q r n d l := by
  induction κ with
  | nil => intro q r n d l h1 h2 h3 h4 h5; exact h 0 q r n d l (by omega) h1 h2 h3 h4 h5
  | cons k κ ih =>
    intro q r n d l h1 h2 h3 h4 h5
    have ih := ih fun k hk => hκ k (List.mem_cons_of_mem _ hk)
    have base := ih q r n d l h1 h2 h3 h4 h5
    rcases K4_cases (hκ k List.mem_cons_self) with rfl | rfl | rfl | rfl
    · rw [ev_N, ev_N]; exact inc_congr _ _ _ _ _ (fun e => ih _ _ _ _ _ h1 h2 (by rw [Nat.blt_eq] at e; omega) h4 h5) base
    · rw [ev_B, ev_B]; exact inc_congr _ _ _ _ _ (fun e => ih _ _ _ _ _ h1 h2 h3 (by rw [Nat.blt_eq] at e; omega) h5) base
    · rw [ev_R, ev_R]; exact inc_congr _ _ _ _ _ (fun e => ih _ _ _ _ _ h1 (by rw [Nat.blt_eq] at e; omega) h3 h4 h5) base
    · rw [ev_Q, ev_Q]; exact inc_congr _ _ _ _ _ (fun e => ih _ _ _ _ _ (by rw [Nat.blt_eq] at e; omega) h2 h3 h4 h5) base

theorem ev_lin (G G' : Fn) (a : Nat) (κ : List Kind) (hκ : ∀ k ∈ κ, k ∈ K4) : ∀ q r n d l,
    ev (fun c q r n d l => G c q r n d l + a * G' c q r n d l) κ q r n d l = ev G κ q r n d l + a * ev G' κ q r n d l := by
  induction κ with
  | nil => intros; rfl
  | cons k κ ih =>
    intro q r n d l
    have ih := ih fun k hk => hκ k (List.mem_cons_of_mem _ hk)
    rcases K4_cases (hκ k List.mem_cons_self) with rfl | rfl | rfl | rfl
    · rw [ev_N, ev_N, ev_N, ih, ih, inc_lin]
    · rw [ev_B, ev_B, ev_B, ih, ih, inc_lin]
    · rw [ev_R, ev_R, ev_R, ih, ih, inc_lin]
    · rw [ev_Q, ev_Q, ev_Q, ih, ih, inc_lin]

/-- Sum over all kinds of the marked men. -/
noncomputable def vK (K : List (List Kind)) (G : Fn) : Nat := Sr (pi K) fun κ => ev G κ 0 0 0 0 0

/-- Letters for the squares `L` without attackers, with marked men of the kinds `K`. -/
def WWm (K : List (List Kind)) (E : Nat) (L : List (Fl × Bool)) : Nat :=
  S (pi (L.map fun _ => K4)) fun u => S (pi K) fun κ => if hc (L.zip u) ≤ 0 ∧ exS 0 0 0 0 0 (mm κ ++ L.zip u) ≤ E then 1 else 0

def okK (K : List (List Kind)) : Bool := K.all fun ks => ks.all fun k => decide (k ∈ K4)

theorem pi_K4 {K : List (List Kind)} (h : okK K = true) : ∀ κ ∈ pi K, ∀ k ∈ κ, k ∈ K4 := by
  induction K with
  | nil => intro κ hκ k hk; simp [pi] at hκ; subst hκ; cases hk
  | cons ks K ih =>
    unfold okK at h ih
    rw [List.all_cons, Bool.and_eq_true] at h
    intro κ hκ k hk
    simp only [pi, List.mem_flatMap, List.mem_map] at hκ
    obtain ⟨a, ha, w, hw, rfl⟩ := hκ
    rcases List.mem_cons.1 hk with rfl | hk
    · exact of_decide_eq_true (List.all_eq_true.1 h.1 k ha)
    · exact ih h.2 w hw k hk

theorem len_exS (z : List Cz) (hz : ∀ y ∈ z, y.2 ∈ K4) : z.length ≤ exS 0 0 0 0 0 z + 7 ∧ exS 0 0 0 0 0 z ≤ z.length := by
  refine ⟨?_, exS_le z⟩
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
      rcases K4_cases h1 with h1 | h1 | h1 | h1 <;> simp only at h1 <;> subst h1 <;> cases b <;> simp <;> omega
  unfold exS; omega

theorem pi_K4' (L : List (Fl × Bool)) : ∀ u ∈ pi (L.map fun _ => K4), ∀ k ∈ u, k ∈ K4 := by
  induction L with
  | nil => intro u hu k hk; simp [pi] at hu; subst hu; cases hk
  | cons x L ih =>
    intro u hu k hk
    simp only [List.map_cons, pi, List.mem_flatMap, List.mem_map] at hu
    obtain ⟨a, ha, w, hw, rfl⟩ := hu
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ha
    · exact ih w hw k hk

theorem mm_mem {κ : List Kind} (h : ∀ k ∈ κ, k ∈ K4) {L : List (Fl × Bool)} {u : List Kind} (hu : u ∈ pi (L.map fun _ => K4)) :
    ∀ y ∈ mm κ ++ L.zip u, y.2 ∈ K4 := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · unfold mm at hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy; exact h k hk
  · exact pi_K4' L u hu _ (List.of_mem_zip hy).2

theorem mm_len {K : List (List Kind)} {κ : List Kind} (hκ : κ ∈ pi K) {L : List (Fl × Bool)} {u : List Kind}
    (hu : u ∈ pi (L.map fun _ => K4)) : (mm κ ++ L.zip u).length = K.length + L.length := by
  have h1 := length_of_mem_pi hκ
  have h2 : u.length = L.length := by simpa using length_of_mem_pi hu
  unfold mm
  rw [List.length_append, List.length_map, List.length_zip, h1, h2, Nat.min_self]

/-- Too many men. -/
theorem WWm_large {K : List (List Kind)} (hK : okK K = true) {E : Nat} (hE : E ≤ 8) (L : List (Fl × Bool)) (h : 16 ≤ K.length + L.length) :
    WWm K E L = 0 := by
  unfold WWm
  apply S_eq_zero; intro u hu
  apply S_eq_zero; intro κ hκ
  apply ite_eq_right
  rintro ⟨_, h2⟩
  have h3 := (len_exS _ (mm_mem (pi_K4 hK κ hκ) hu)).1
  rw [mm_len hκ hu] at h3
  omega

/-- The digits of `vK K (GF L)` count the letters by the number of promoted men. -/
theorem vK_digits {K : List (List Kind)} (hK : okK K = true) (L : List (Fl × Bool)) (h : K.length + L.length ≤ 15)
    (hn : S (pi K) (fun _ => 1) * 4 ^ L.length < xb) :
    vK K (GF L) < Yb ∧ ∀ E, WWm K E L = S (List.range (E + 1)) fun e => vK K (GF L) / xb ^ e % xb := by
  let LL : List (List Kind × List Kind) := (pi (L.map fun _ => K4)).flatMap fun u => (pi K).map fun κ => (u, κ)
  have hS : ∀ f : List Kind → List Kind → Nat, S LL (fun x => f x.1 x.2) = S (pi (L.map fun _ => K4)) fun u => S (pi K) fun κ => f u κ := by
    intro f; simp only [LL]; rw [S_flatMap]; apply S_congr; intro u _; rw [S_map]
  have hm : ∀ x ∈ LL, x.1 ∈ pi (L.map fun _ => K4) ∧ x.2 ∈ pi K := by
    intro x hx
    simp only [LL, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨u, hu, κ, hκ, rfl⟩ := hx; exact ⟨hu, hκ⟩
  let w : List Kind × List Kind → Nat := fun x => if hc (L.zip x.1) ≤ 0 then 1 else 0
  let i : List Kind × List Kind → Nat := fun x => exS 0 0 0 0 0 (mm x.2 ++ L.zip x.1)
  have hB : S LL w < xb := by
    refine Nat.lt_of_le_of_lt (S_mono (g := fun _ => 1) fun u _ => by simp only [w]; split <;> omega) ?_
    rw [hS fun _ _ => 1]
    have : ∀ l : List (List Kind), S l (fun _ => S (pi K) fun _ => 1) = S (pi K) (fun _ => 1) * S l fun _ => 1 := by
      intro l; rw [← S_mul_left]; apply S_congr; intro _ _; rw [Nat.mul_one]
    rw [this, S_pi_K4]; exact hn
  have e1 : vK K (GF L) = S LL fun x => w x * xb ^ i x := by
    unfold vK
    rw [Sr_eq, hS fun u κ => (if hc (L.zip u) ≤ 0 then 1 else 0) * xb ^ exS 0 0 0 0 0 (mm κ ++ L.zip u), S_comm]
    apply S_congr; intro κ hκ
    rw [ev_GF L κ (pi_K4 hK κ hκ) 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
    apply S_congr; intro u _; split
    · rw [Nat.one_mul]
    · rw [Nat.zero_mul]
  rw [e1]
  constructor
  · have := S_lt_pow LL w i xb 16 hB
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (S_congr fun x hx => ?_)) this
    obtain ⟨h1, h2⟩ := hm x hx
    have h3 := (len_exS _ (mm_mem (pi_K4 hK _ h2) h1)).2
    rw [mm_len h2 h1] at h3
    exact (ite_eq_left (show i x < 16 by simp only [i]; omega)).symm
  · intro E
    simp only [S_digit _ _ _ _ _ hB]
    unfold WWm
    rw [← hS fun u κ => if hc (L.zip u) ≤ 0 ∧ exS 0 0 0 0 0 (mm κ ++ L.zip u) ≤ E then 1 else 0, S_comm]
    apply S_congr; intro x _
    rw [S_ite_eq (List.range (E + 1)) List.nodup_range (i x) fun _ => w x]
    simp only [List.mem_range, i, w]
    by_cases h1 : hc (L.zip x.1) ≤ 0 <;> by_cases h2 : exS 0 0 0 0 0 (mm x.2 ++ L.zip x.1) ≤ E
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (by omega)]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; simp

/-! ## The check -/

/-- Many lists in one number. -/
noncomputable def HG (G : List (Fl × Bool) → Nat) : List (List (Fl × Bool)) → Nat
  | [] => 0
  | L :: Ls => G L + Yb * HG G Ls

theorem vK_PG {K : List (List Kind)} (hK : okK K = true) (Ls : List (List (Fl × Bool))) :
    vK K (PG Ls) = HG (fun L => vK K (GF L)) Ls := by
  induction Ls with
  | nil =>
    unfold vK; rw [Sr_eq]
    apply S_eq_zero; intro κ hκ
    have h := ev_lin (fun _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ => 0) 1 κ (pi_K4 hK κ hκ) 0 0 0 0 0
    simp only [Nat.mul_zero, Nat.add_zero, Nat.one_mul] at h
    show ev (fun _ _ _ _ _ _ => 0) κ 0 0 0 0 0 = 0
    omega
  | cons L Ls ih =>
    show _ = vK K (GF L) + Yb * HG _ Ls
    rw [← ih]
    unfold vK
    rw [Sr_eq, Sr_eq, Sr_eq, ← S_mul_left, ← S_add]
    apply S_congr; intro κ hκ
    exact ev_lin (GF L) (PG Ls) Yb κ (pi_K4 hK κ hκ) 0 0 0 0 0

theorem vK_congr {K : List (List Kind)} (hK : okK K = true) {G G' : Fn} (h : Req G G') : vK K G = vK K G' := by
  unfold vK; rw [Sr_eq, Sr_eq]
  apply S_congr; intro κ hκ
  exact ev_congr h κ (pi_K4 hK κ hκ) 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)

theorem chkP_ok' (lim : (Nat × Nat × Nat × Nat) → Nat → Nat) (W : Nat → List (Fl × Bool) → Nat) (G : List (Fl × Bool) → Nat)
    (e : (Nat × Nat × Nat × Nat) → List (Fl × Bool)) (ps : List (Nat × Nat × Nat × Nat))
    (hG : ∀ p ∈ ps, G (e p) < Yb ∧ ∀ E, W E (e p) = S (List.range (E + 1)) fun i => G (e p) / xb ^ i % xb)
    (h : chkP lim ps (HG G (ps.map e)) = true) : ∀ p ∈ ps, ∀ E < 9, W E (e p) ≤ lim p E := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    have h : (cumle (lim p) 9 0 0 (HG G ((p :: ps).map e) % Yb) && chkP lim ps (HG G ((p :: ps).map e) / Yb)) = true := h
    have e1 : HG G ((p :: ps).map e) = G (e p) + Yb * HG G (ps.map e) := rfl
    have h1 := hG p List.mem_cons_self
    have hY : 0 < Yb := by decide
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1.1, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt h1.1, Nat.zero_add,
      Bool.and_eq_true] at h
    intro p' hp' E hE
    rcases List.mem_cons.1 hp' with rfl | hp'
    · have := cumle_ok _ _ _ _ _ h.1 E hE
      rw [h1.2 E]
      simpa using this
    · exact ih (fun p hp => hG p (List.mem_cons_of_mem _ hp)) h.2 p' hp' E hE

/-- Limit from a table `P`: `P * r / sc`. -/
noncomputable def limP (P : List Nat) (sc r F : Nat) (p : Nat × Nat × Nat × Nat) (E : Nat) : Nat :=
  Nat.div (Nat.mul (cfP P F (45 * (p.1 + p.2.1) + 9 * p.2.2.1 + p.2.2.2) E) r) sc

noncomputable def Vv (F fd u : Nat) : Fn :=
  getV (iterV fd (.n, true) (iterV (F - fd) (.n, false) (mkV (hor true (pats 5 u)))))

/-- Kinds of the marked men, factor `r`: at most `N - 1` men besides them. -/
noncomputable def chkU2 (P : List Nat) (sc N : Nat) (tys : List (List (List Kind) × Nat)) (u : Nat) : Bool :=
  (List.range (N - u)).all fun F => (List.range (F + 1)).all fun fd => tys.all fun t =>
    chkP (limP P sc t.2 F) (pats 5 u) (vK t.1 (Vv F fd u))

/-- Conditions on the kinds of the marked men. -/
def okT (N : Nat) (K : List (List Kind)) : Bool :=
  okK K && Nat.beq (K.length + N) 16 && Nat.blt (S (pi K) (fun _ => 1) * 4 ^ (N - 1)) xb

theorem side2_ok {P : List Nat} {sc N r : Nat} {tys : List (List (List Kind) × Nat)} {K : List (List Kind)} (ht : (K, r) ∈ tys) (hK : okT N K = true)
    (h : ∀ u < 17, chkU2 P sc N tys u = true) (L : List (Fl × Bool)) (h1 : L.count (.g, false) = 0) (h2 : L.count (.h, true) = 0)
    (ho : L.countP (fun x => decide (x.1 = .o)) ≤ 4) (hg : L.countP (fun x => decide (x.1 = .g)) ≤ 4)
    (hh : L.countP (fun x => decide (x.1 = .h)) ≤ 8) {E : Nat} (hE : E ≤ 8) :
    sc * WWm K E L ≤ r * cfP P (L.countP fun x => decide (x.1 = .n))
      (45 * L.countP (fun x => decide (x.1 = .o)) + 9 * L.countP (fun x => decide (x.1 = .g)) + L.countP (fun x => decide (x.1 = .h))) E := by
  unfold okT at hK
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff, Nat.blt_eq] at hK
  obtain ⟨⟨hK, hN⟩, hS⟩ := hK
  by_cases hl : N ≤ L.length
  · rw [WWm_large hK hE L (by omega), Nat.mul_zero]; exact Nat.zero_le _
  · have hlen := length_four L
    have c1 := count_two L .n
    have c2 := count_two L .o
    have c3 := count_two L .g
    have c4 := count_two L .h
    let u := L.count (.o, true) + L.count (.o, false) + L.count (.g, true) + L.count (.h, false)
    have h7 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (h u (by omega)) (L.count (.n, true) + L.count (.n, false))
      (List.mem_range.2 (by omega))) (L.count (.n, true)) (List.mem_range.2 (by omega))) (K, r) ht
    simp only at h7
    unfold Vv at h7
    rw [show L.count (.n, true) + L.count (.n, false) - L.count (.n, true) = L.count (.n, false) by omega,
      vK_congr hK (iter_PG (L.count (.n, true)) (.n, true) (iter_PG (L.count (.n, false)) (.n, false) ((getV_mkV _).trans (hor_ok true (pats 5 u))))),
      vK_PG hK, List.map_map, List.map_map] at h7
    have h8 := chkP_ok' _ (WWm K) (fun L => vK K (GF L)) _ (pats 5 u) (fun p hp => by
      have := (beq_iff _ _).1 (List.mem_filter.1 hp).2
      have hle : K.length + (List.replicate (L.count (.n, true)) ((.n : Fl), true) ++ (List.replicate (L.count (.n, false)) ((.n : Fl), false) ++ flg true p)).length ≤ 15 := by
        simp only [List.length_append, List.length_replicate, flg, List.length_nil]; omega
      refine vK_digits hK _ hle (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)) hS)
      show (List.replicate (L.count (.n, true)) ((.n : Fl), true) ++ (List.replicate (L.count (.n, false)) ((.n : Fl), false) ++ flg true p)).length ≤ _
      omega) h7 (L.count (.o, true), L.count (.o, false), L.count (.g, true), L.count (.h, false))
      (mem_pats (by omega) (by omega) (by omega) (by omega) rfl) E (by omega)
    have hperm := canonL true L (by simpa using h1) h2
    have e9 : WWm K E L = WWm K E (List.replicate (L.count (.n, true)) (.n, true) ++ (List.replicate (L.count (.n, false)) (.n, false) ++
        flg true (L.count (.o, true), L.count (.o, false), L.count (.g, true), L.count (.h, false)))) := by
      unfold WWm
      exact S_word_perm K4 hperm (fun z => S (pi K) fun κ => if hc z ≤ 0 ∧ exS 0 0 0 0 0 (mm κ ++ z) ≤ E then 1 else 0) fun z z' hz => by
        apply S_congr; intro κ _
        rw [hc_perm hz, exS_perm _ _ _ _ _ (List.Perm.append_left (mm κ) hz)]
    rw [e9]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h8) ?_
    unfold limP
    rw [c1, c2, c3, c4, h1, h2, Nat.zero_add, Nat.add_zero]
    refine Nat.le_trans (Nat.mul_div_le _ _) (Nat.le_of_eq (Nat.mul_comm _ _))

/-! ## The other properties -/

noncomputable def chkMonoP (P : List Nat) : Bool := (List.range 16).all fun F => (List.range 225).all fun k => (List.range 8).all fun E =>
  Nat.ble (cfP P F k E) (cfP P F k (E + 1))

theorem cfP_mono {P : List Nat} (hl : P.length ≤ 225) (hm : chkMonoP P = true) (F k E E' : Nat) (h : E ≤ E') (hE : E' ≤ 8) :
    cfP P F k E ≤ cfP P F k E' := by
  have step : ∀ E < 8, cfP P F k E ≤ cfP P F k (E + 1) := by
    intro E hE
    by_cases hF : F < 16
    · by_cases hk : k < 225
      · exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hm F (List.mem_range.2 hF)) k
          (List.mem_range.2 hk)) E (List.mem_range.2 hE))
      · unfold cfP; rw [nth_len P 0 k (by omega)]; simp
    · rw [cfP_16 _ _ _ _ (by omega)]; exact Nat.zero_le _
  obtain ⟨d, rfl⟩ : ∃ d, E' = E + d := ⟨E' - E, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega) (by omega)) (step (E + d) (by omega))

/-- The order properties of a table `P`, with the present table for `D`. -/
theorem tp_ok {P : List Nat} (hc : chkP0 P = true) (hm : chkMonoP P = true) (h3 : ∀ F < 16, chkF (cfP P) F = true)
    {wd : (Fl → Nat) → Nat → Nat} (h2 : ∀ κ x e, x ≠ .n → Lim (bump x κ) → e ≤ 8 → wd (bump x κ) e ≤ wd (bump .n κ) e) :
    Tp (liftK (cfP P)) wd where
  mono := fun κ E _ hE => cfP_mono (by unfold chkP0 at hc; rw [Bool.and_eq_true] at hc; exact Nat.le_of_ble_eq_true hc.1) hm _ _ _ _ (by omega) (by omega)
  p3 := fun κ x E hx hL hE => chkF_ok (fun F k E h => cfP_16 P F k E h) h3 κ x E hx hL hE
  p2 := h2

end Chess.R5.T.Typ
