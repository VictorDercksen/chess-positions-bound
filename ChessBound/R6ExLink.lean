import ChessBound.R6ExPw
import ChessBound.R6TabEnd
/-!
# Exact constants, part 8: from the sum over the splits to `NG`, impossible keys, normal form of a key
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

/-! ## Colors: `D`'s king on color 0 -/

/-- Exchanges the colors if `c = false`. -/
def fp (c : Bool) (x : Of) : Of := ⟨x.m, x.d, if c then x.dark else !x.dark⟩

theorem fp_cl (c : Bool) (X : List Of) : (X.map (fp c)).map cd = Typ.cl c X := by unfold Typ.cl; rw [List.map_map]; rfl

theorem noh_hc (c : Bool) (z : List (Of × Kind)) : noh z = true ↔ hc (z.map fun y => (cm (fp c y.1), y.2)) ≤ 0 := by
  unfold noh hc
  rw [List.countP_map, Nat.le_zero, List.countP_eq_zero, List.all_eq_true]
  constructor
  · intro h y hy h2
    have := h y hy
    have h2 : hits y.1.m y.2 = true := h2
    rw [h2] at this; cases this
  · intro h y hy
    have : ¬ hits y.1.m y.2 = true := h y hy
    cases h3 : hits y.1.m y.2
    · rfl
    · exact absurd h3 this

theorem ex1_exS (c : Bool) (z : List (Of × Kind)) : ex1 z = exS 0 0 0 0 0 (z.map fun y => (cm (fp c y.1), y.2)) := by
  unfold ex1 exS
  simp only [List.countP_map, Function.comp_def, Nat.zero_add, cm, fp]
  cases c <;> simp <;> omega

theorem SP_NG {W : Nat → List Of → Nat} {w : Nat → List Cc → Nat} {α β A M C : Nat} (c : Bool) (l : List Of) (hA : A ≤ 8)
    (h : ∀ X E, (∀ x ∈ X, x ∈ l) → E ≤ 8 → α * W E X ≤ β * w E (Typ.cl c X)) :
    α * Typ.SP W A M C l ≤ β * NG w ⟨l.length, 0, 0, 0, 0, 0, A, M, C⟩ (l.map (fp c)) := by
  unfold Typ.SP NG
  simp only
  rw [S_spl_map (fp c) l fun X Y => bs 0 0 0 0 0 M (fun e => w (min A (C - e)) (X.map cd)) (Y.map cm), ← S_mul_left, ← S_mul_left]
  apply S_mono; intro p hp
  have hm := spl_mem hp
  rw [← S_mul_left]
  have e1 : bs 0 0 0 0 0 M (fun e => w (min A (C - e)) ((p.1.map (fp c)).map cd)) ((p.2.map (fp c)).map cm) =
      S (pi (p.2.map fun _ => K4)) fun v => if noh (p.2.zip v) = true ∧ ex1 (p.2.zip v) ≤ M then w (min A (C - ex1 (p.2.zip v))) (Typ.cl c p.1) else 0 := by
    rw [fp_cl, show (p.2.map (fp c)).map cm = p.2.map (cm ∘ fp c) from List.map_map]
    unfold bs
    symm
    refine S_word_map (cm ∘ fp c) p.2 (fun z => if noh z = true ∧ ex1 z ≤ M then w (min A (C - ex1 z)) (Typ.cl c p.1) else 0)
      (fun z => if hc z ≤ 0 ∧ exS 0 0 0 0 0 z ≤ M then w (min A (C - exS 0 0 0 0 0 z)) (Typ.cl c p.1) else 0) fun u _ => ?_
    have a1 := noh_hc c (p.2.zip u)
    have a2 := ex1_exS c (p.2.zip u)
    simp only [Function.comp_def, ← a2]
    by_cases q : noh (p.2.zip u) = true
    · simp only [q, a1.1 q, true_and]
    · have : ¬ hc ((p.2.zip u).map fun y => (cm (fp c y.1), y.2)) ≤ 0 := fun h => q (a1.2 h)
      rw [ite_eq_right (fun h => q h.1), ite_eq_right (fun h => this h.1)]
  rw [e1, ← S_mul_left]
  apply S_mono; intro v _
  split
  · exact h p.1 _ hm.1 (by omega)
  · exact Nat.le_refl _

/-! ## Impossible keys and the normal form -/

def Ky.s (κ : Ky) : Nat := κ.q + κ.r + κ.n + κ.d + κ.l

/-- Too many men: `μ` marked men are not in the list. -/
theorem NG_dead {w : Nat → List Cc → Nat} {μ : Nat} (hw : ∀ E X, E + 7 < X.length + μ → w E X = 0) {κ : Ky} (hκ : κ.ok) (hM : κ.M ≤ κ.C)
    (h : 14 + κ.C < κ.t + μ + κ.s) {L : List Of} (hL : L.length = κ.t) : NG w κ L = 0 := by
  unfold NG
  apply S_eq_zero; intro p hp
  unfold bs
  apply S_eq_zero; intro v hv
  split
  · rename_i h1
    have h2 := spl_length hp
    have h3 : v.length = p.2.length := by simpa using length_of_mem_pi hv
    have h4 := exS_start κ.q κ.r κ.n κ.d κ.l ((p.2.map cm).zip v) (fun y hy => Typ.pi_K4' (p.2.map cm) v hv _ (List.of_mem_zip hy).2) hκ
    rw [List.length_zip, List.length_map, h3, Nat.min_self] at h4
    apply hw
    rw [List.length_map]
    unfold Ky.s at h
    omega
  · rfl

theorem NG_nrm (w : Nat → List Cc → Nat) (κ : Ky) (hM : κ.M ≤ κ.C) (L : List Of) :
    NG w κ L = NG w { κ with A := min κ.A κ.C, C := min κ.C (κ.A + κ.M) } L := by
  unfold NG bs
  apply S_congr; intro p _
  apply S_congr; intro v _
  split
  · rename_i h
    have key : ∀ e ≤ κ.M, min κ.A (κ.C - e) = min (min κ.A κ.C) (min κ.C (κ.A + κ.M) - e) := by intro e he; omega
    exact congrArg (fun E => w E (p.1.map cd)) (key _ h.2)
  · rfl

/-- Normal form of a key, `none` if there are too many men. -/
def nrmK (μ : Nat) (κ : Ky) : Option Ky :=
  if 14 + min κ.C (κ.A + κ.M) < κ.t + μ + κ.s then none else some { κ with A := min κ.A κ.C, C := min κ.C (κ.A + κ.M) }

theorem nrmK_ok {w : Nat → List Cc → Nat} {μ T : Nat} (hw : ∀ E X, E + 7 < X.length + μ → w E X = 0) {κ : Ky} (hκ : κ.ok) (hM : κ.M ≤ κ.C) {k : Kt}
    (h : match nrmK μ κ with | none => k = .dead | some κ' => KtOk w T k (some κ')) : KtOk w T k (some κ) := by
  let κ' : Ky := { κ with A := min κ.A κ.C, C := min κ.C (κ.A + κ.M) }
  by_cases h1 : 14 + min κ.C (κ.A + κ.M) < κ.t + μ + κ.s
  · rw [show nrmK μ κ = none from ite_eq_left h1] at h
    subst h
    refine KtOk.zero κ fun L hL => ?_
    rw [NG_nrm w κ hM L]
    exact NG_dead hw (κ := κ') hκ (show κ.M ≤ min κ.C (κ.A + κ.M) by omega) h1 hL
  · rw [show nrmK μ κ = some κ' from ite_eq_right h1] at h
    exact KtOk.norm κ κ' rfl (NG_nrm w κ hM) h

/-- The same for the key after one more man of `D`. -/
def nrmO (μ : Nat) (o : Option Ky) : Option Ky := match o with | none => none | some κ => nrmK μ κ

theorem add_inv {κ κ' : Ky} {k : Kind} {c : Bool} (hκ : κ.ok) (hM : κ.M ≤ κ.C) (h : κ.add k c = some κ') : κ'.ok ∧ κ'.M ≤ κ'.C := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hκ
  unfold Ky.add at h
  repeat' split at h
  all_goals first | (cases h; refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only <;> omega) | cases h

theorem kid_ok {w : Nat → List Cc → Nat} {μ T : Nat} (hw : ∀ E X, E + 7 < X.length + μ → w E X = 0) {κ : Ky} (hκ : κ.ok) (hM : κ.M ≤ κ.C)
    {kd : Kind} {c : Bool} {k : Kt} (h : match nrmO μ (κ.add kd c) with | none => k = .dead | some κ' => KtOk w T k (some κ')) :
    KtOk w T k (κ.add kd c) := by
  cases e : κ.add kd c with
  | none => rw [e] at h; have h : k = .dead := h; subst h; exact KtOk.dead
  | some κ' => rw [e] at h; obtain ⟨a, b⟩ := add_inv hκ hM e; exact nrmK_ok hw a b h

end Chess.R5.T.Ex
