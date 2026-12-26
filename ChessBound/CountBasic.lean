/-!
# Finite sums, products of alphabets, and cardinality bounds

A small self-contained toolkit (core Lean only) used by the counting proofs.
-/

namespace Chess.Count

/-! ## Sums over lists -/

/-- `S l f` is the sum of `f` over the list `l`. -/
def S {α : Type u} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + S l f

section S
variable {α : Type u} {β : Type v}

@[simp] theorem S_nil (f : α → Nat) : S [] f = 0 := rfl
@[simp] theorem S_cons (a : α) (l : List α) (f : α → Nat) : S (a :: l) f = f a + S l f := rfl

theorem S_append (l₁ l₂ : List α) (f : α → Nat) : S (l₁ ++ l₂) f = S l₁ f + S l₂ f := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem S_congr {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) : S l f = S l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [S_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem S_mono {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) : S l f ≤ S l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem S_zero (l : List α) : S l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem S_eq_zero {l : List α} {f : α → Nat} (h : ∀ a ∈ l, f a = 0) : S l f = 0 := by
  rw [S_congr h, S_zero]

theorem S_add (l : List α) (f g : α → Nat) : S l (fun a => f a + g a) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [S_cons, ih]; omega

theorem S_mul_left (l : List α) (c : Nat) (f : α → Nat) :
    S l (fun a => c * f a) = c * S l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [S_cons, ih, Nat.mul_add]

theorem S_mul_right (l : List α) (c : Nat) (f : α → Nat) :
    S l (fun a => f a * c) = S l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [S_cons, ih, Nat.add_mul]

theorem S_comm (l : List α) (m : List β) (f : α → β → Nat) :
    S l (fun a => S m (f a)) = S m (fun b => S l (fun a => f a b)) := by
  induction l with
  | nil => simp [S_zero]
  | cons a l ih => simp only [S_cons, ih, S_add]

theorem S_map (g : β → α) (l : List β) (f : α → Nat) : S (l.map g) f = S l (fun b => f (g b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, S_cons, ih]

theorem S_flatMap (g : β → List α) (l : List β) (f : α → Nat) :
    S (l.flatMap g) f = S l (fun b => S (g b) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, S_append, S_cons, ih]

theorem S_le_of_mem {l : List α} {a : α} (h : a ∈ l) (f : α → Nat) : f a ≤ S l f := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [S_cons]
    cases h with
    | head => omega
    | tail _ h => have := ih h; omega

theorem S_ite_eq [DecidableEq α] (l : List α) (hn : l.Nodup) (a : α) (f : α → Nat) :
    S l (fun b => if a = b then f b else 0) = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hn
    simp only [S_cons, ih hn.2, List.mem_cons]
    by_cases h : a = b
    · subst h; simp [hn.1]
    · simp [h]

/-- Grouping a sum by the value of a key. -/
theorem S_group [DecidableEq β] (l : List α) (ks : List β) (hn : ks.Nodup) (key : α → β)
    (w : α → Nat) (f : β → Nat) (h : ∀ a ∈ l, key a ∈ ks ∨ w a * f (key a) = 0) :
    S l (fun a => w a * f (key a)) =
      S ks (fun k => S l (fun a => if key a = k then w a else 0) * f k) := by
  simp only [← S_mul_right]
  rw [← S_comm]
  apply S_congr
  intro a ha
  have : (fun k => (if key a = k then w a else 0) * f k) =
      (fun k => if key a = k then w a * f k else 0) := by
    funext k; split <;> simp
  rw [this, S_ite_eq ks hn (key a) (fun k => w a * f k)]
  rcases h a ha with h | h
  · simp [h]
  · simp [h]

end S

/-! ## Products of alphabets -/

/-- All words whose `i`-th letter is taken from the `i`-th alphabet. -/
def pi {α : Type u} : List (List α) → List (List α)
  | [] => [[]]
  | A :: As => A.flatMap fun a => (pi As).map (a :: ·)

section pi
variable {α : Type u} {β : Type v}

@[simp] theorem S_pi_nil (f : List α → Nat) : S (pi []) f = f [] := by simp [pi]

theorem S_pi_cons (A : List α) (As : List (List α)) (f : List α → Nat) :
    S (pi (A :: As)) f = S A (fun a => S (pi As) (fun w => f (a :: w))) := by
  simp only [pi, S_flatMap, S_map]

theorem S_pi_append (As Bs : List (List α)) (f : List α → Nat) :
    S (pi (As ++ Bs)) f = S (pi As) (fun u => S (pi Bs) (fun v => f (u ++ v))) := by
  induction As generalizing f with
  | nil => simp
  | cons A As ih => simp only [List.cons_append, S_pi_cons, ih]

theorem mem_pi_map (l : List β) (alph : β → List α) (b : β → α) (h : ∀ s ∈ l, b s ∈ alph s) :
    l.map b ∈ pi (l.map alph) := by
  induction l with
  | nil => simp [pi]
  | cons s l ih =>
    simp only [List.map_cons, pi, List.mem_flatMap, List.mem_map]
    exact ⟨b s, h s (by simp), _, ih fun t ht => h t (by simp [ht]), rfl⟩

theorem length_of_mem_pi {As : List (List α)} {w : List α} (h : w ∈ pi As) :
    w.length = As.length := by
  induction As generalizing w with
  | nil => simp [pi] at h; simp [h]
  | cons A As ih =>
    simp only [pi, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, _, u, hu, rfl⟩ := h
    simp [ih hu]

end pi

/-! ## Cardinality bounds -/

/-- At most `N` elements satisfy `P`. -/
def CardLE {α : Type u} (P : α → Prop) (N : Nat) : Prop :=
  ∃ f : α → Nat, (∀ x, P x → f x < N) ∧ ∀ x y, P x → P y → f x = f y → x = y

section CardLE
variable {α : Type u} {β : Type v}

theorem CardLE.mono {P Q : α → Prop} {N M : Nat} (h : CardLE Q M) (hPQ : ∀ x, P x → Q x)
    (hNM : M ≤ N) : CardLE P N := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨f, fun x hx => Nat.lt_of_lt_of_le (h1 x (hPQ x hx)) hNM,
    fun x y hx hy => h2 x y (hPQ x hx) (hPQ y hy)⟩

theorem CardLE.or {P Q : α → Prop} {N M : Nat} (h : CardLE P N) (h' : CardLE Q M) :
    CardLE (fun x => P x ∨ Q x) (N + M) := by
  classical
  obtain ⟨f, h1, h2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  refine ⟨fun x => if P x then f x else N + g x, ?_, ?_⟩
  · intro x hx
    by_cases hp : P x
    · simp only [hp, ite_true]; have := h1 x hp; omega
    · simp only [hp, ite_false]; have := g1 x (hx.resolve_left hp); omega
  · intro x y hx hy hxy
    by_cases hp : P x <;> by_cases hq : P y <;> simp only [hp, hq, ite_true, ite_false] at hxy
    · exact h2 x y hp hq hxy
    · have := h1 x hp; omega
    · have := h1 y hq; omega
    · exact g2 x y (hx.resolve_left hp) (hy.resolve_left hq) (by omega)

theorem CardLE.false {P : α → Prop} (h : ∀ x, ¬ P x) : CardLE P 0 :=
  ⟨fun _ => 0, fun x hx => (h x hx).elim, fun x _ hx => (h x hx).elim⟩

theorem CardLE.exists_mem {P : β → α → Prop} (l : List β) (N : β → Nat)
    (h : ∀ t ∈ l, CardLE (P t) (N t)) : CardLE (fun x => ∃ t ∈ l, P t x) (S l N) := by
  induction l with
  | nil => exact CardLE.false (by simp)
  | cons t l ih =>
    refine ((h t (by simp)).or (ih fun u hu => h u (by simp [hu]))).mono ?_ (Nat.le_refl _)
    rintro x ⟨u, hu, hx⟩
    cases hu with
    | head => exact Or.inl hx
    | tail _ hu => exact Or.inr ⟨u, hu, hx⟩

theorem length_filter_eq_S (l : List β) (Q : β → Bool) :
    (l.filter Q).length = S l (fun w => if Q w then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : Q a <;> simp [h, ih, Nat.add_comm]

/-- Bound a predicate by encoding its elements in a list. -/
theorem CardLE.of_list {P : α → Prop} (l : List β) (g : α → β) (Q : β → Bool)
    (hinj : ∀ x y, P x → P y → g x = g y → x = y)
    (hm : ∀ x, P x → g x ∈ l ∧ Q (g x) = true) :
    CardLE P (S l (fun w => if Q w then 1 else 0)) := by
  classical
  have key : ∀ x, P x → ∃ i, ∃ h : i < (l.filter Q).length, (l.filter Q)[i] = g x := by
    intro x hx
    have := List.mem_filter.2 (hm x hx)
    exact List.mem_iff_getElem.1 this
  refine ⟨fun x => if h : P x then (key x h).choose else 0, ?_, ?_⟩
  · intro x hx
    simp only [hx, dite_eq_left]
    rw [← length_filter_eq_S]
    exact (key x hx).choose_spec.choose
  · intro x y hx hy hxy
    simp only [hx, hy, dite_eq_left] at hxy
    apply hinj x y hx hy
    rw [← (key x hx).choose_spec.choose_spec, ← (key y hy).choose_spec.choose_spec]
    simp only [hxy]

theorem CardLE.fin {P : α → Prop} {N : Nat} (h : CardLE P N) :
    ∃ f : {x : α // P x} → Fin N, Function.Injective f := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨fun x => ⟨f x.1, h1 x.1 x.2⟩, ?_⟩
  intro x y hxy
  exact Subtype.ext (h2 _ _ x.2 y.2 (Fin.mk.inj hxy))

end CardLE

/-! ## Reading coefficients of packed sums -/

theorem S_lt_pow {α : Type u} (l : List α) (w i : α → Nat) (B j : Nat) (hB : S l w < B) :
    S l (fun x => if i x < j then w x * B ^ i x else 0) < B ^ j := by
  have h0 : 0 < B := by omega
  cases j with
  | zero => simp [S_zero]
  | succ j =>
    have h1 : S l (fun x => if i x < j + 1 then w x * B ^ i x else 0) ≤ S l (fun x => w x * B ^ j) := by
      apply S_mono
      intro a _
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 (by omega))
      · exact Nat.zero_le _
    rw [S_mul_right] at h1
    refine Nat.lt_of_le_of_lt h1 ?_
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hB (Nat.pow_pos h0)

/-- If all weights together stay below the base `B`, the digit of index `j` of the packed sum is
the total weight of the terms of index `j`. -/
theorem S_digit {α : Type u} (l : List α) (w i : α → Nat) (B j : Nat) (hB : S l w < B) :
    S l (fun x => w x * B ^ i x) / B ^ j % B = S l (fun x => if i x = j then w x else 0) := by
  have h0 : 0 < B := by omega
  have hsplit : S l (fun x => w x * B ^ i x) =
      S l (fun x => if i x < j then w x * B ^ i x else 0) +
      B ^ j * (S l (fun x => if i x = j then w x else 0) +
        B * S l (fun x => if j < i x then w x * B ^ (i x - j - 1) else 0)) := by
    rw [← S_mul_left, ← S_add, ← S_mul_left, ← S_add]
    apply S_congr
    intro a _
    rcases Nat.lt_trichotomy (i a) j with h | h | h
    · simp [h, Nat.ne_of_lt h, Nat.not_lt.2 (Nat.le_of_lt h)]
    · simp [h, Nat.mul_comm]
    · have h1 : ¬ i a < j := by omega
      have h2 : i a ≠ j := by omega
      have h3 : i a = j + 1 + (i a - j - 1) := by omega
      simp only [h, h1, h2, ite_true, ite_false, Nat.zero_add]
      conv => lhs; rw [h3]
      rw [Nat.pow_add, Nat.pow_succ]
      ac_rfl
  have hle : S l (fun x => if i x = j then w x else 0) < B := by
    refine Nat.lt_of_le_of_lt (S_mono ?_) hB
    intro a _; split <;> omega
  rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos h0),
    Nat.div_eq_of_lt (S_lt_pow l w i B j hB), Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hle]

end Chess.Count
