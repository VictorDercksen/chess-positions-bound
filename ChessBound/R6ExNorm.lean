import ChessBound.R6ExThy
import ChessBound.R6IfaceE
/-!
# Exact constants, part 3: normal form

If no color has more doubly classified officers than free ones, all double classes can be removed without making the number smaller.
What remains is a list of officers with a class at `M`'s king, officers with a class at `D`'s king, and free officers.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false

/-- Officers with class `z` on squares of color `b`, at `M`'s and at `D`'s king. -/
def cM (z : Fl) (b : Bool) (L : List Of) : Nat := L.countP fun x => decide (x.m = z) && (x.dark == b)
def cD (z : Fl) (b : Bool) (L : List Of) : Nat := L.countP fun x => decide (x.d = z) && (x.dark == b)

def wO (p q : Fl → Nat) (L : List Of) : Nat := (L.map fun x => p x.m * q x.d).prod

theorem wO_perm (p q : Fl → Nat) {L L' : List Of} (h : L.Perm L') : wO p q L = wO p q L' := by
  induction h with
  | nil => rfl
  | cons x _ ih => unfold wO at ih ⊢; simp only [List.map_cons, List.prod_cons, ih]
  | swap x y l => unfold wO; simp only [List.map_cons, List.prod_cons]; ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

theorem undoubleX {w : Nat → List Cc → Nat} (hw : Wok w) (κ : Ky) (k : Nat) :
    ∀ L : List Of, R6.dbl6 L = k → (∀ X, R6.dblX X L ≤ R6.freX X L) →
    ∃ L', R6.dbl6 L' = 0 ∧ L'.length = L.length ∧ (∀ z b, z ≠ .n → cM z b L' = cM z b L ∧ cD z b L' = cD z b L) ∧
      (∀ p q, wO p q L' = wO p q L) ∧ NG w κ L ≤ NG w κ L' := by
  induction k with
  | zero => exact fun L h _ => ⟨L, h, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, Nat.le_refl _⟩
  | succ k ih =>
    intro L hd hf
    obtain ⟨x, hx, qx⟩ := List.countP_pos_iff.1 (show 0 < L.countP (fun x => decide (x.m ≠ .n) && decide (x.d ≠ .n)) by
      unfold R6.dbl6 at hd; omega)
    obtain ⟨f, g, c⟩ := x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at qx
    have h1 : 0 < R6.dblX c L := List.countP_pos_iff.2 ⟨_, hx, by simp [qx]⟩
    obtain ⟨y, hy, qy⟩ := List.countP_pos_iff.1 (show 0 < L.countP (fun x => (x.dark == c) && (decide (x.m = .n) && decide (x.d = .n))) from
      Nat.lt_of_lt_of_le h1 (hf c))
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at qy
    have hy0 : y = ⟨.n, .n, c⟩ := by obtain ⟨m, d, k⟩ := y; simp only at qy; rw [qy.1, qy.2.1, qy.2.2]
    subst hy0
    have hne : (⟨.n, .n, c⟩ : Of) ≠ ⟨f, g, c⟩ := fun h => qx.1 (congrArg Of.m h).symm
    have p1 := List.perm_cons_erase hx
    have p2 := List.perm_cons_erase ((List.mem_erase_of_ne hne).2 hy)
    generalize ((L.erase ⟨f, g, c⟩).erase ⟨.n, .n, c⟩) = r at p2
    have hp : L.Perm (⟨f, g, c⟩ :: ⟨.n, .n, c⟩ :: r) := p1.trans (p2.cons _)
    have d1 : R6.dbl6 (⟨f, .n, c⟩ :: ⟨.n, g, c⟩ :: r) = k := by
      have : R6.dbl6 L = R6.dbl6 r + 1 := by
        unfold R6.dbl6; rw [hp.countP_eq, List.countP_cons, List.countP_cons]; simp [qx]
      have : R6.dbl6 (⟨f, .n, c⟩ :: ⟨.n, g, c⟩ :: r) = R6.dbl6 r := by
        unfold R6.dbl6; rw [List.countP_cons, List.countP_cons]; simp
      omega
    have d2 : ∀ X, R6.dblX X (⟨f, .n, c⟩ :: ⟨.n, g, c⟩ :: r) ≤ R6.freX X (⟨f, .n, c⟩ :: ⟨.n, g, c⟩ :: r) := by
      intro X
      have h := hf X
      unfold R6.dblX R6.freX at h ⊢
      rw [hp.countP_eq, hp.countP_eq] at h
      simp only [List.countP_cons] at h ⊢
      by_cases hX : c = X
      · subst hX; simp [qx] at h ⊢; omega
      · simp [hX] at h ⊢; exact h
    obtain ⟨L', e1, e2, e3, e4, e5⟩ := ih _ d1 d2
    refine ⟨L', e1, ?_, ?_, ?_, ?_⟩
    · rw [e2, hp.length_eq]; rfl
    · intro z b hz
      obtain ⟨a1, a2⟩ := e3 z b hz
      rw [a1, a2]
      have hz' : ¬ Fl.n = z := fun h => hz h.symm
      unfold cM cD
      rw [hp.countP_eq, hp.countP_eq]
      simp [List.countP_cons, hz']
    · intro p q
      rw [e4, wO_perm p q hp]
      unfold wO; simp only [List.map_cons, List.prod_cons]; ac_rfl
    · refine Nat.le_trans ?_ e5
      rw [NG_perm hw κ hp]
      exact NG_exch hw κ f g c r

/-! ## The list that remains -/

/-- Officers with a class at `M`'s king; `c` is the color of its square. -/
def jl (c : Bool) (a b g h : Nat) : List Cc :=
  List.replicate h (.h, !c) ++ (List.replicate g (.g, c) ++ (List.replicate b (.o, false) ++ (List.replicate a (.o, true) ++ [])))

def oj (x : Cc) : Of := ⟨x.1, .n, x.2⟩

/-- Officers with a class at `D`'s king. -/
def il (i : Iv) : List Of :=
  List.replicate i.o0 ⟨.n, .o, true⟩ ++ (List.replicate i.o1 ⟨.n, .o, false⟩ ++ (List.replicate i.g ⟨.n, .g, true⟩ ++ List.replicate i.h ⟨.n, .h, false⟩))

def fl (F0 F1 : Nat) : List Of := List.replicate F0 ⟨.n, .n, true⟩ ++ List.replicate F1 ⟨.n, .n, false⟩

theorem count_cl {L : List Of} (h0 : R6.dbl6 L = 0) (z : Fl) (hz : z ≠ .n) (b : Bool) :
    L.count ⟨z, .n, b⟩ = cM z b L ∧ L.count ⟨.n, z, b⟩ = cD z b L := by
  have h : ∀ y ∈ L, y.m = .n ∨ y.d = .n := by
    intro y hy
    have := List.countP_eq_zero.1 h0 y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Classical.not_not] at this
    by_cases h1 : y.m = .n
    · exact .inl h1
    · exact .inr (this h1)
  constructor
  · unfold List.count cM
    apply List.countP_congr; intro y hy
    obtain ⟨m, d, k⟩ := y
    have := h _ hy
    simp only [beq_iff_eq, Of.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; subst h1; rcases this with h2 | h2
      · exact absurd h2 hz
      · exact ⟨rfl, h2, h3⟩
  · unfold List.count cD
    apply List.countP_congr; intro y hy
    obtain ⟨m, d, k⟩ := y
    have := h _ hy
    simp only [beq_iff_eq, Of.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h1, h3⟩; subst h1; rcases this with h2 | h2
      · exact ⟨h2, rfl, h3⟩
      · exact absurd h2 hz

theorem norm_perm {L : List Of} (h0 : R6.dbl6 L = 0) {c : Bool} (hg : cM .g (!c) L = 0) (hh : cM .h c L = 0) (hg' : cD .g false L = 0)
    (hh' : cD .h true L = 0) :
    L.Perm ((jl c (cM .o true L) (cM .o false L) (cM .g c L) (cM .h (!c) L)).map oj ++
      (il ⟨cD .o true L, cD .o false L, cD .g true L, cD .h false L⟩ ++ fl (L.count ⟨.n, .n, true⟩) (L.count ⟨.n, .n, false⟩))) := by
  rw [List.perm_iff_count]
  intro x
  have hdd : ∀ m d b, m ≠ .n → d ≠ .n → L.count ⟨m, d, b⟩ = 0 := by
    intro m d b h1 h2
    rw [List.count_eq_zero]; intro h3
    have := List.countP_eq_zero.1 h0 _ h3
    simp [h1, h2] at this
  have a := fun z hz b => (count_cl h0 z hz b).1
  have b := fun z hz b => (count_cl h0 z hz b).2
  unfold jl il fl
  simp only [List.map_append, List.map_replicate, List.map_nil, List.count_append, List.count_replicate, List.count_nil, oj]
  obtain ⟨m, d, k⟩ := x
  by_cases hm : m = .n
  · subst hm
    by_cases hd : d = .n
    · subst hd; cases k <;> simp
    · rw [b d hd k]; cases d <;> cases k <;> simp_all
  · by_cases hd : d = .n
    · subst hd; rw [a m hm k]; cases m <;> cases k <;> cases c <;> simp_all
    · rw [hdd m d k hm hd]; cases m <;> cases d <;> simp_all

end Chess.R5.T.Ex
