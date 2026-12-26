import ChessBound.R5SpecialMask
/-!
# En passant patterns with a safe king: summation over the patterns

The files are read from a to h. For a fixed king the sum over the 14 patterns (file of the pawn
that advanced, file of the pawn beside it) is computed in one pass.
-/

namespace Chess.Count

set_option exponentiation.threshold 100000

/-! ## Products of file polynomials -/

def prodF (l : List FP) : FP := l.foldr mulF [(.zero, 1)]

theorem ev_mul_congr {P P' Q Q' : FP} (h : ∀ φ, ev P φ = ev P' φ) (h' : ∀ φ, ev Q φ = ev Q' φ)
    (φ : Stat → Nat) : ev (mulF P Q) φ = ev (mulF P' Q') φ := by
  rw [ev_mul, ev_mul, h]
  apply ev_congr; intro s _; exact h' _

theorem ev_one_mul (Q : FP) (φ : Stat → Nat) : ev (mulF [(.zero, 1)] Q) φ = ev Q φ := by
  rw [ev_mul]; simp [ev, Stat.zero_add]

theorem ev_prodF_perm {l l' : List FP} (h : l.Perm l') (φ : Stat → Nat) :
    ev (prodF l) φ = ev (prodF l') φ := by
  induction h generalizing φ with
  | nil => rfl
  | cons P _ ih => exact ev_mul_congr (fun _ => rfl) ih φ
  | swap P Q l =>
    show ev (mulF Q (mulF P (prodF l))) φ = ev (mulF P (mulF Q (prodF l))) φ
    rw [ev_swap3, ev_mul_assoc]
  | trans _ _ h1 h2 => rw [h1, h2]

theorem ev_prodF_append (l l' : List FP) (φ : Stat → Nat) :
    ev (prodF (l ++ l')) φ = ev (mulF (prodF l) (prodF l')) φ := by
  induction l generalizing φ with
  | nil => exact (ev_one_mul _ φ).symm
  | cons P l ih =>
    show ev (mulF P (prodF (l ++ l'))) φ = ev (mulF (mulF P (prodF l)) (prodF l')) φ
    rw [ev_mul_assoc]
    exact ev_mul_congr (fun _ => rfl) ih φ

/-- Distance of two files. -/
def dst (f g : Nat) : Nat := if f ≤ g then g - f else f - g

/-- Polynomial of file `g` when the king stands on file `f`. -/
def FF (c : Color) (r : Nat) (f g : Fin 8) (m : Nat → Sh → Bool) : FP :=
  if g = f then kingM r m else fileM c r (dst f.val g.val) m

theorem dst_gAt : ∀ f : Fin 8, ∀ δ : Bool, ∀ n < 7, n + 1 ≤ nSide f.val δ →
    dst f.val (gAt f.val δ (n + 1)).val = n + 1 ∧ gAt f.val δ (n + 1) ≠ f := by decide +kernel

theorem sideM_prod (c : Color) (r : Nat) (f : Fin 8) (δ : Bool) (q : Fin 8 → Nat → Sh → Bool)
    (n : Nat) (hn : n ≤ nSide f.val δ) :
    sideM c r f.val δ q n = prodF ((sideFs f.val δ n).map fun g => FF c r f g (q g)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h7 := nSide_le f δ
    obtain ⟨h1, h2⟩ := dst_gAt f δ n (by omega) hn
    simp only [sideM, sideFs, List.map_cons]
    show _ = mulF _ (prodF _)
    rw [ih (by omega)]
    unfold FF
    rw [ite_eq_right h2, h1]

theorem totM_prod (c : Color) (r : Nat) (f : Fin 8) (q : Fin 8 → Nat → Sh → Bool)
    (φ : Stat → Nat) :
    ev (totM c r f q) φ = ev (prodF ((List.finRange 8).map fun g => FF c r f g (q g))) φ := by
  rw [← ev_prodF_perm ((filesK_perm f).map fun g => FF c r f g (q g))]
  unfold totM filesK
  rw [sideM_prod c r f true q _ (by simp [nSide]), sideM_prod c r f false q _ (by simp [nSide]),
    List.map_cons, List.map_append]
  show _ = ev (mulF _ (prodF _)) φ
  have h1 : FF c r f f (q f) = kingM r (q f) := ite_eq_left rfl
  rw [h1]
  exact ev_mul_congr (fun _ => rfl) (fun ψ => (ev_prodF_append _ _ ψ).symm) φ

/-! ## Patterns -/

/-- Allowed symbols on the file of the pawn that advanced (`1`), of the pawn beside it (`2`), and on
other files (`0`); `c` is the side that moved. -/
def epAl (c : Color) (t y : Nat) (a : Sh) : Bool :=
  match c with
  | .white => if t = 1 then (if y = 1 ∨ y = 2 then a = .e else if y = 3 then a = .w else true)
      else if t = 2 then (if y = 3 then a = .b else true) else true
  | .black => if t = 1 then (if y = 5 ∨ y = 6 then a = .e else if y = 4 then a = .b else true)
      else if t = 2 then (if y = 4 then a = .w else true) else true

/-- File of the pawn beside. -/
def epS (x : Fin 8 × Bool) : Fin 8 := if x.2 then x.1 + 1 else x.1 - 1

def epTy (x : Fin 8 × Bool) (g : Fin 8) : Nat := if g = x.1 then 1 else if g = epS x then 2 else 0

/-- No pattern so far, half a pattern, a full pattern. -/
def E0 : List (Nat → FP) → FP
  | [] => [(.zero, 1)]
  | C :: l => mulF (C 0) (E0 l)
def EX (t : Nat) : List (Nat → FP) → FP
  | [] => []
  | C :: l => mulF (C t) (E0 l)
def E2 : List (Nat → FP) → FP
  | [] => []
  | C :: l => mulF (C 0) (E2 l) ++ (mulF (C 1) (EX 2 l) ++ mulF (C 2) (EX 1 l))

theorem ev_mul_nil (P : FP) (φ : Stat → Nat) : ev (mulF P []) φ = 0 := by
  rw [ev_mul]; unfold ev; simp [S_zero]

theorem ev_mul_app3 (P Q R : FP) (φ : Stat → Nat) :
    ev (mulF P (Q ++ R)) φ = ev (mulF P Q) φ + ev (mulF P R) φ := ev_mul_append _ _ _ _

theorem epCases_eq : epCases = [(0, true), (1, false), (1, true), (2, false), (2, true), (3, false),
    (3, true), (4, false), (4, true), (5, false), (5, true), (6, false), (6, true), (7, false)] := by
  decide

theorem finRange8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

/-- Sum over the patterns on the first files `xs`, written as a recursion. -/
def patS : List (Nat → FP) → List (List FP)
  | [] => []
  | [_] => []
  | C :: D :: l => (C 1 :: D 2 :: l.map fun E => E 0) :: (C 2 :: D 1 :: l.map fun E => E 0) ::
      (patS (D :: l)).map (C 0 :: ·)

theorem E0_prod (l : List (Nat → FP)) : E0 l = prodF (l.map fun E => E 0) := by
  induction l with
  | nil => rfl
  | cons C l ih => simp only [E0, ih]; rfl

theorem S_ev_mul {α : Type} (P : FP) (l : List α) (f : α → FP) (φ : Stat → Nat) :
    S l (fun a => ev (mulF P (f a)) φ) = ev (mulF P (l.flatMap f)) φ := (ev_mul_flatMap _ _ _ _).symm

theorem patS_eq (l : List (Nat → FP)) (φ : Stat → Nat) :
    S (patS l) (fun L => ev (prodF L) φ) = ev (E2 l) φ := by
  match l with
  | [] => rfl
  | [C] =>
    simp only [patS, E2, EX, S_nil, ev_append, ev_mul_nil]
  | C :: D :: l =>
    have ih := patS_eq (D :: l)
    have h1 : S ((patS (D :: l)).map (C 0 :: ·)) (fun L => ev (prodF L) φ) =
        ev (mulF (C 0) (E2 (D :: l))) φ := by
      rw [S_map]
      show S (patS (D :: l)) (fun L => ev (mulF (C 0) (prodF L)) φ) = _
      rw [S_ev_mul]
      apply ev_mul_congr (fun _ => rfl)
      intro ψ
      rw [ev_flatMap, ih]
    rw [show E2 (C :: D :: l) = mulF (C 0) (E2 (D :: l)) ++ (mulF (C 1) (EX 2 (D :: l)) ++
      mulF (C 2) (EX 1 (D :: l))) from rfl]
    simp only [patS, S_cons, h1, ev_append, EX, E0_prod]
    show ev (mulF (C 1) (mulF (D 2) (prodF _))) φ + (ev (mulF (C 2) (mulF (D 1) (prodF _))) φ + _) = _
    omega

theorem patterns_sum (C : Fin 8 → Nat → FP) (φ : Stat → Nat) :
    S epCases (fun x => ev (prodF ((List.finRange 8).map fun g => C g (epTy x g))) φ) =
      ev (E2 ((List.finRange 8).map C)) φ := by
  rw [← patS_eq, ← S_map (fun x => (List.finRange 8).map fun g => C g (epTy x g)) epCases
    (fun L => ev (prodF L) φ)]
  apply S_perm
  have h : (epCases.map fun x => (List.finRange 8).map fun g => (g, epTy x g)).Perm
      ([((0 : Fin 8), true), (1, false), (1, true), (2, false), (2, true), (3, false),
        (3, true), (4, false), (4, true), (5, false), (5, true), (6, false), (6, true),
        (7, false)].map fun x => (List.finRange 8).map fun g => (g, epTy x g)) := by
    rw [epCases_eq]
  have e : ∀ x ∈ epCases, ((List.finRange 8).map fun g => C g (epTy x g)) =
      ((List.finRange 8).map fun g => (g, epTy x g)).map fun p => C p.1 p.2 := by
    intro x _; rw [List.map_map]; rfl
  rw [List.map_congr_left e, epCases_eq, finRange8]
  exact .refl _

/-! ## Reflection of the files -/

def mir (x : Fin 8 × Bool) : Fin 8 × Bool := (x.1.rev, !x.2)

theorem FF_rev (c : Color) (r : Nat) (f g : Fin 8) (m : Nat → Sh → Bool) :
    FF c r f.rev g.rev m = FF c r f g m := by
  have h : ∀ f g : Fin 8, dst f.rev.val g.rev.val = dst f.val g.val ∧ (g.rev = f.rev ↔ g = f) := by
    decide +kernel
  obtain ⟨h1, h2⟩ := h f g
  unfold FF
  rw [h1]
  by_cases h3 : g = f
  · rw [ite_eq_left h3, ite_eq_left (h2.2 h3)]
  · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (h2.1 h))]

/-- The king on file `f` and on the reflected file give the same sum. -/
theorem E2_rev (c : Color) (r : Nat) (f : Fin 8) (m : Nat → Nat → Sh → Bool) (φ : Stat → Nat) :
    ev (E2 ((List.finRange 8).map fun g t => FF c r f.rev g (m t))) φ =
      ev (E2 ((List.finRange 8).map fun g t => FF c r f g (m t))) φ := by
  rw [← patterns_sum (fun g t => FF c r f.rev g (m t)), ← patterns_sum (fun g t => FF c r f g (m t))]
  have hp : (epCases.map mir).Perm epCases := by decide +kernel
  rw [← S_perm hp, S_map]
  apply S_congr; intro x hx
  have ht : ∀ x ∈ epCases, ∀ g : Fin 8, epTy (mir x) g.rev = epTy x g := by decide +kernel
  have hr : ((List.finRange 8).map Fin.rev).Perm (List.finRange 8) := by decide +kernel
  rw [← ev_prodF_perm (hr.map fun g => FF c r f.rev g (m (epTy (mir x) g))), List.map_map]
  congr 2
  apply List.map_congr_left; intro g _
  simp only [Function.comp, FF_rev, ht x hx g]

end Chess.Count
