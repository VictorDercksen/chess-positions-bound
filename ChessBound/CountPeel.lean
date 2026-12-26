import ChessBound.CountBasic
/-!
# Placing men letter by letter

`asg Gs ps F` sums `F` over all ways to label the positions `ps` with tags, where each
`g ∈ Gs` offers at most one tag per position. `asg_peel` removes one option `g` by first
choosing the set of positions that receive it.
-/

namespace Chess.Count

/-! ## Binomial coefficients -/

/-- Binomial coefficients. -/
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

@[simp] theorem ch_zero (n : Nat) : ch n 0 = 1 := by cases n <;> rfl
@[simp] theorem ch_zero_succ (k : Nat) : ch 0 (k + 1) = 0 := rfl
theorem ch_succ (n k : Nat) : ch (n + 1) (k + 1) = ch n k + ch n (k + 1) := rfl

theorem ch_eq_zero : ∀ {n k : Nat}, n < k → ch n k = 0
  | n, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by rw [ch_succ, ch_eq_zero (by omega), ch_eq_zero (by omega)]

theorem ch_mono (k : Nat) {n m : Nat} (h : n ≤ m) : ch n k ≤ ch m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases k with
    | zero => simp
    | succ k => rw [ch_succ]; omega

/-- `bin n φ` is the binomially weighted sum of `φ 0, ..., φ n`. -/
def bin : Nat → (Nat → Nat) → Nat
  | 0, φ => φ 0
  | n + 1, φ => bin n (fun i => φ (i + 1)) + bin n φ

theorem bin_congr {n : Nat} {φ ψ : Nat → Nat} (h : ∀ i ≤ n, φ i = ψ i) : bin n φ = bin n ψ := by
  induction n generalizing φ ψ with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    simp only [bin]
    rw [ih fun i hi => h (i + 1) (by omega), ih fun i hi => h i (by omega)]

theorem bin_mono {n : Nat} {φ ψ : Nat → Nat} (h : ∀ i ≤ n, φ i ≤ ψ i) : bin n φ ≤ bin n ψ := by
  induction n generalizing φ ψ with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    simp only [bin]
    exact Nat.add_le_add (ih fun i hi => h (i + 1) (by omega)) (ih fun i hi => h i (by omega))

theorem bin_add (n : Nat) (φ ψ : Nat → Nat) :
    bin n (fun i => φ i + ψ i) = bin n φ + bin n ψ := by
  induction n generalizing φ ψ with
  | zero => rfl
  | succ n ih => simp only [bin, ih]; omega

theorem range_succ_map (n : Nat) : List.range (n + 1) = 0 :: (List.range n).map (· + 1) :=
  List.range_succ_eq_map

theorem S_range_succ (n : Nat) (f : Nat → Nat) :
    S (List.range (n + 1)) f = S (List.range n) f + f n := by
  rw [List.range_succ, S_append]; simp

theorem S_range_succ' (n : Nat) (f : Nat → Nat) :
    S (List.range (n + 1)) f = f 0 + S (List.range n) (fun i => f (i + 1)) := by
  rw [range_succ_map, S_cons, S_map]

theorem bin_eq (n : Nat) (φ : Nat → Nat) :
    bin n φ = S (List.range (n + 1)) (fun i => ch n i * φ i) := by
  induction n generalizing φ with
  | zero => simp [bin, List.range_succ]
  | succ n ih =>
    simp only [bin, ih]
    rw [S_range_succ' (n + 1)]
    simp only [ch_succ, Nat.add_mul, S_add, ch_zero]
    rw [S_range_succ n (fun i => ch n (i + 1) * φ (i + 1)), ch_eq_zero (Nat.lt_succ_self n),
      S_range_succ' n (fun i => ch n i * φ i)]
    simp only [ch_zero]
    omega

theorem S_range_mono {n m : Nat} (h : n ≤ m) (f : Nat → Nat) :
    S (List.range n) f ≤ S (List.range m) f := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [S_range_succ]; omega

theorem S_range_le {N : Nat} (M : Nat) {f : Nat → Nat} (h : ∀ n, M ≤ n → f n = 0) :
    S (List.range N) f ≤ S (List.range M) f := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : M ≤ N
    · rw [S_range_succ, h N hN]; exact ih
    · exact S_range_mono (by omega) f

/-- The least possible value of `ch x b + ch y b` when `x + y = n`. -/
def bal (n b : Nat) : Nat := ch (n / 2) b + ch (n - n / 2) b

theorem ch_convex (b : Nat) : ∀ d x, ch (x + d) b + ch (x + 1) b ≤ ch x b + ch (x + d + 1) b := by
  intro d x
  cases b with
  | zero => simp
  | succ b =>
    rw [ch_succ, ch_succ]
    have := ch_mono b (show x ≤ x + d by omega)
    omega

theorem bal_le_aux (b : Nat) : ∀ d x, bal (x + (x + d)) b ≤ ch x b + ch (x + d) b := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro x
    match d with
    | 0 =>
      have h1 : (x + (x + 0)) / 2 = x := by omega
      have h2 : x + (x + 0) - x = x := by omega
      rw [bal, h1, h2, Nat.add_zero]; exact Nat.le_refl _
    | 1 =>
      have h1 : (x + (x + 1)) / 2 = x := by omega
      have h2 : x + (x + 1) - x = x + 1 := by omega
      simp [bal, h1, h2]
    | d + 2 =>
      have h := ih d (by omega) (x + 1)
      have e : x + 1 + (x + 1 + d) = x + (x + (d + 2)) := by omega
      rw [e] at h
      refine Nat.le_trans h ?_
      have := ch_convex b (d + 1) x
      have e1 : x + 1 + d = x + (d + 1) := by omega
      have e2 : x + (d + 2) = x + (d + 1) + 1 := by omega
      rw [e1, e2]
      omega

theorem bal_le (b x y : Nat) : bal (x + y) b ≤ ch x b + ch y b := by
  rcases Nat.le_total x y with h | h
  · have := bal_le_aux b (y - x) x
    rwa [show x + (y - x) = y by omega] at this
  · have := bal_le_aux b (x - y) y
    rw [show y + (x - y) = x by omega] at this
    rw [Nat.add_comm x y, Nat.add_comm (ch x b)]; exact this

theorem S_perm {α : Type u} {l l' : List α} (h : l.Perm l') (f : α → Nat) : S l f = S l' f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [S_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-! ## Contents and assignments -/

section asg
set_option linter.unusedSectionVars false
variable {P : Type u} {T : Type v} [DecidableEq T]

/-- Add one occurrence of tag `t`. -/
def bump (t : T) (κ : T → Nat) : T → Nat := fun u => κ u + if u = t then 1 else 0

/-- Number of occurrences of each tag. -/
def cnt : List T → T → Nat
  | [], _ => 0
  | t :: l, u => cnt l u + if u = t then 1 else 0

theorem cnt_cons (t : T) (l : List T) : cnt (t :: l) = bump t (cnt l) := rfl

def plus (κ μ : T → Nat) : T → Nat := fun u => κ u + μ u

theorem bump_bump (t u : T) (κ : T → Nat) : bump t (bump u κ) = bump u (bump t κ) := by
  funext x; simp only [bump]; omega

theorem plus_cnt_cons (t : T) (l : List T) (κ : T → Nat) :
    plus (cnt (t :: l)) κ = bump t (plus (cnt l) κ) := by
  funext x; simp only [plus, bump, cnt]; omega

theorem plus_bump (t : T) (μ κ : T → Nat) : plus μ (bump t κ) = bump t (plus μ κ) := by
  funext x; simp only [plus, bump]; omega

/-- Tags offered at a position. -/
def opts (Gs : List (P → Option T)) (p : P) : List T := Gs.filterMap fun g => g p

/-- Sum of `F` over the contents of all labellings of `ps`. -/
def asg (Gs : List (P → Option T)) (ps : List P) (F : (T → Nat) → Nat) : Nat :=
  S (pi (ps.map (opts Gs))) (fun w => F (cnt w))

@[simp] theorem asg_nil (Gs : List (P → Option T)) (F : (T → Nat) → Nat) :
    asg Gs [] F = F (cnt []) := by simp [asg]

/-- `f t` if the option offers `t`, otherwise `0`. -/
def orZero (o : Option T) (f : T → Nat) : Nat :=
  match o with
  | some t => f t
  | none => 0

theorem S_opts (Gs : List (P → Option T)) (p : P) (f : T → Nat) :
    S (opts Gs p) f = S Gs (fun g => orZero (g p) f) := by
  induction Gs with
  | nil => rfl
  | cons g Gs ih =>
    simp only [opts] at ih ⊢
    simp only [List.filterMap_cons, S_cons, ← ih]
    cases g p <;> simp [orZero]

theorem asg_cons (Gs : List (P → Option T)) (p : P) (ps : List P) (F : (T → Nat) → Nat) :
    asg Gs (p :: ps) F =
      S Gs (fun g => orZero (g p) fun t => asg Gs ps (fun κ => F (bump t κ))) := by
  rw [← S_opts]
  simp only [asg, List.map_cons, S_pi_cons, cnt_cons]

theorem asg_mono {Gs : List (P → Option T)} {ps : List P} {F G : (T → Nat) → Nat}
    (h : ∀ κ, F κ ≤ G κ) : asg Gs ps F ≤ asg Gs ps G := S_mono fun _ _ => h _

theorem asg_perm (Gs : List (P → Option T)) {ps qs : List P} (h : ps.Perm qs)
    (F : (T → Nat) → Nat) : asg Gs ps F = asg Gs qs F := by
  induction h generalizing F with
  | nil => rfl
  | cons x _ ih => simp only [asg_cons, ih]
  | swap x y l =>
    simp only [asg_cons, ← S_opts]
    rw [S_comm]
    simp only [bump_bump]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Ways to choose positions accepted by `g`: pairs (chosen, rest). -/
def subs (g : P → Option T) : List P → List (List P × List P)
  | [] => [([], [])]
  | p :: ps =>
    (if (g p).isSome then (subs g ps).map (fun cr => (p :: cr.1, cr.2)) else []) ++
      (subs g ps).map (fun cr => (cr.1, p :: cr.2))

theorem S_subs_cons (g : P → Option T) (p : P) (ps : List P) (f : List P × List P → Nat) :
    S (subs g (p :: ps)) f =
      (if (g p).isSome then S (subs g ps) (fun cr => f (p :: cr.1, cr.2)) else 0) +
      S (subs g ps) (fun cr => f (cr.1, p :: cr.2)) := by
  simp only [subs, S_append, S_map]
  split <;> simp [S_map]

theorem asg_peel (g : P → Option T) (Gs : List (P → Option T)) (ps : List P)
    (F : (T → Nat) → Nat) :
    asg (g :: Gs) ps F =
      S (subs g ps) (fun cr => asg Gs cr.2 (fun κ => F (plus (cnt (cr.1.filterMap g)) κ))) := by
  induction ps generalizing F with
  | nil =>
    simp only [asg_nil, subs, S_cons, S_nil, List.filterMap_nil, Nat.add_zero]
    congr 1
  | cons p ps ih =>
    rw [asg_cons, S_cons, S_subs_cons]
    congr 1
    · cases hg : g p with
      | none => simp [orZero]
      | some t =>
        simp only [orZero, ih, Option.isSome_some, ite_true, List.filterMap_cons, hg]
        simp only [plus_cnt_cons]
    · simp only [asg_cons]
      rw [S_comm]
      apply S_congr
      intro g' _
      cases g' p with
      | none => simp [orZero, S_zero]
      | some t => simp only [orZero, ih, plus_bump]

theorem subs_length {g : P → Option T} {ps : List P} {cr : List P × List P}
    (h : cr ∈ subs g ps) : cr.1.length + cr.2.length = ps.length := by
  induction ps generalizing cr with
  | nil => simp [subs] at h; subst h; rfl
  | cons p ps ih =>
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨a, ha, rfl⟩
    · split at h
      · simp only [List.mem_map] at h
        obtain ⟨a, ha, rfl⟩ := h
        have := ih ha
        simp only [List.length_cons]; omega
      · cases h
    · have := ih ha
      simp only [List.length_cons]; omega

theorem subs_countP {g : P → Option T} (q : P → Bool) {ps : List P} {cr : List P × List P}
    (h : cr ∈ subs g ps) : cr.1.countP q + cr.2.countP q = ps.countP q := by
  induction ps generalizing cr with
  | nil => simp [subs] at h; subst h; rfl
  | cons p ps ih =>
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨a, ha, rfl⟩
    · split at h
      · simp only [List.mem_map] at h
        obtain ⟨a, ha, rfl⟩ := h
        have := ih ha
        simp only [List.countP_cons]; omega
      · cases h
    · have := ih ha
      simp only [List.countP_cons]; omega

theorem subs_ok {g : P → Option T} {ps : List P} {cr : List P × List P}
    (h : cr ∈ subs g ps) : ∀ p ∈ cr.1, (g p).isSome = true := by
  induction ps generalizing cr with
  | nil => simp [subs] at h; subst h; simp
  | cons p ps ih =>
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨a, ha, rfl⟩
    · split at h
      · rename_i hp
        simp only [List.mem_map] at h
        obtain ⟨a, ha, rfl⟩ := h
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hp
        · exact ih ha q hq
      · cases h
    · exact ih (cr := a) ha

/-- Choosing positions when only the number chosen matters. -/
theorem S_subs_length (g : P → Option T) (ps : List P) (Φ : Nat → Nat) :
    S (subs g ps) (fun cr => Φ cr.1.length) = bin (ps.countP fun p => (g p).isSome) Φ := by
  induction ps generalizing Φ with
  | nil => simp [subs, bin]
  | cons p ps ih =>
    rw [S_subs_cons, List.countP_cons]
    by_cases h : (g p).isSome = true
    · simp only [h, ite_true, bin, List.length_cons]
      rw [ih, ih (fun i => Φ (i + 1))]
    · simp only [h, ih]; simp

/-- Sets consisting only of positions satisfying `q`. -/
theorem S_subs_mono (g : P → Option T) (q : P → Bool) (ps : List P) (b : Nat) :
    S (subs g ps) (fun cr => if cr.1.length = b ∧ cr.1.all q then 1 else 0) =
      ch (ps.countP fun p => (g p).isSome && q p) b := by
  induction ps generalizing b with
  | nil =>
    cases b <;> simp [subs]
  | cons p ps ih =>
    rw [S_subs_cons, List.countP_cons, ih]
    by_cases h : (g p).isSome = true
    · by_cases hq : q p = true
      · cases b with
        | zero => simp [h, hq, S_zero]
        | succ b =>
          simp only [h, hq, ite_true, List.length_cons, List.all_cons, Bool.true_and,
            Nat.add_right_cancel_iff, Bool.and_self]
          rw [ih, ch_succ]
      · simp [h, hq, S_zero]
    · simp [h]

end asg

/-! ## Choosing bishops: the two square colours -/

section bishops
set_option linter.unusedSectionVars false
variable {P : Type u} {T : Type v} [DecidableEq T]

/-- Both colours of square are used, or there is at most one bishop. -/
def mixed (dk : P → Bool) (c : List P) : Bool :=
  decide (c.length < 2) || !(c.all dk || c.all fun p => !dk p)

/-- Number of `b`-sets forced to be of a single colour, among `n` positions. -/
def mono (n b : Nat) : Nat := if b < 2 then 0 else bal n b

theorem S_subs_mixed (g : P → Option T) (dk : P → Bool) (ps : List P) (b : Nat) :
    S (subs g ps) (fun cr => if cr.1.length = b ∧ mixed dk cr.1 then 1 else 0) ≤
      ch (ps.countP fun p => (g p).isSome) b - mono (ps.countP fun p => (g p).isSome) b := by
  have hall : S (subs g ps) (fun cr => if cr.1.length = b then 1 else 0) =
      ch (ps.countP fun p => (g p).isSome) b := by
    have := S_subs_mono g (fun _ => true) ps b
    simpa using this
  by_cases hb : b < 2
  · simp only [mono, hb, ite_true, Nat.sub_zero, ← hall]
    apply S_mono
    intro cr _
    by_cases h : cr.1.length = b <;> simp [h]
    split <;> omega
  · have h1 := S_subs_mono g dk ps b
    have h2 := S_subs_mono g (fun p => !dk p) ps b
    have hsum : S (subs g ps) (fun cr => if cr.1.length = b ∧ mixed dk cr.1 then 1 else 0) +
        (S (subs g ps) (fun cr => if cr.1.length = b ∧ cr.1.all dk then 1 else 0) +
         S (subs g ps) (fun cr => if cr.1.length = b ∧ cr.1.all (fun p => !dk p) then 1 else 0)) ≤
        S (subs g ps) (fun cr => if cr.1.length = b then 1 else 0) := by
      rw [← S_add, ← S_add]
      apply S_mono
      intro cr _
      by_cases h : cr.1.length = b
      · simp only [h, true_and, ite_true, mixed, hb, decide_false, Bool.false_or]
        cases hc : cr.1 with
        | nil => rw [hc] at h; simp at h; omega
        | cons p c =>
          have : ¬ ((p :: c).all dk = true ∧ (p :: c).all (fun p => !dk p) = true) := by
            simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
            rintro ⟨⟨h1, _⟩, h2, _⟩
            simp [h1] at h2
          by_cases ha : (p :: c).all dk = true <;>
            by_cases hb : (p :: c).all (fun p => !dk p) = true
          · exact (this ⟨ha, hb⟩).elim
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
      · simp [h]
    rw [h1, h2, hall] at hsum
    have hc : (ps.countP fun p => (g p).isSome && dk p) +
        (ps.countP fun p => (g p).isSome && !dk p) = ps.countP fun p => (g p).isSome := by
      clear h1 h2 hsum hall
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.countP_cons]
        cases (g p).isSome <;> cases dk p <;> simp <;> omega
    have := bal_le b (ps.countP fun p => (g p).isSome && dk p)
      (ps.countP fun p => (g p).isSome && !dk p)
    rw [hc] at this
    simp only [mono, hb, ite_false]
    omega

/-- Placing bishops: single-coloured sets cost one more promotion, and there are at least
`mono n b` of them. -/
theorem S_subs_bishops (g : P → Option T) (dk : P → Bool) (ps : List P) (Ψ₀ Ψ₁ : Nat → Nat)
    (h : ∀ b, Ψ₁ b ≤ Ψ₀ b) :
    S (subs g ps) (fun cr => if mixed dk cr.1 then Ψ₀ cr.1.length else Ψ₁ cr.1.length) ≤
      S (List.range ((ps.countP fun p => (g p).isSome) + 1)) (fun b =>
        (ch (ps.countP fun p => (g p).isSome) b - mono (ps.countP fun p => (g p).isSome) b) * Ψ₀ b +
        mono (ps.countP fun p => (g p).isSome) b * Ψ₁ b) := by
  generalize hN : (ps.countP fun p => (g p).isSome) = N
  have hmle : ∀ b, mono N b ≤ ch N b := by
    intro b
    unfold mono
    split
    · omega
    · rename_i hb
      have : ∀ x y b, 1 ≤ b → ch x b + ch y b ≤ ch (x + y) b := by
        intro x y b hb
        induction y generalizing b with
        | zero => rw [Nat.add_zero, ch_eq_zero (show 0 < b by omega)]; omega
        | succ y ih =>
          obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          rw [← Nat.add_assoc, ch_succ, ch_succ]
          have := ih (b + 1) (by omega)
          have := ch_mono b (show y ≤ x + y by omega)
          omega
      have h2 := this (N / 2) (N - N / 2) b (by omega)
      rwa [show N / 2 + (N - N / 2) = N by omega] at h2
  have e1 : S (subs g ps) (fun cr => if mixed dk cr.1 then Ψ₀ cr.1.length else Ψ₁ cr.1.length) =
      S (subs g ps) (fun cr => Ψ₁ cr.1.length) +
      S (subs g ps) (fun cr => (if mixed dk cr.1 then 1 else 0) *
        (Ψ₀ cr.1.length - Ψ₁ cr.1.length)) := by
    rw [← S_add]
    apply S_congr
    intro cr _
    have := h cr.1.length
    split <;> omega
  have hlen : ∀ cr ∈ subs g ps, cr.1.length ∈ List.range (N + 1) := by
    intro cr hcr
    have h1 := subs_countP (fun p => (g p).isSome) hcr
    have h2 : cr.1.countP (fun p => (g p).isSome) = cr.1.length :=
      List.countP_eq_length.2 (subs_ok hcr)
    rw [List.mem_range]; omega
  rw [e1, S_subs_length, hN, bin_eq,
    S_group (subs g ps) (List.range (N + 1)) List.nodup_range (fun cr => cr.1.length)
      (fun cr => if mixed dk cr.1 then 1 else 0) (fun b => Ψ₀ b - Ψ₁ b)
      (fun cr hcr => Or.inl (hlen cr hcr)), ← S_add]
  apply S_mono
  intro b _
  have hm := S_subs_mixed g dk ps b
  rw [hN] at hm
  have : S (subs g ps) (fun cr => if cr.1.length = b then if mixed dk cr.1 then 1 else 0 else 0) =
      S (subs g ps) (fun cr => if cr.1.length = b ∧ mixed dk cr.1 then 1 else 0) := by
    apply S_congr; intro cr _
    by_cases h : cr.1.length = b <;> simp [h]
  rw [this]
  have h3 := Nat.mul_le_mul_right (Ψ₀ b - Ψ₁ b) hm
  have h4 := h b
  have h5 := hmle b
  refine Nat.le_trans (Nat.add_le_add_left h3 _) ?_
  obtain ⟨d, hd⟩ : ∃ d, Ψ₀ b = Ψ₁ b + d := ⟨Ψ₀ b - Ψ₁ b, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, ch N b = mono N b + c := ⟨ch N b - mono N b, by omega⟩
  rw [hd, hc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_add]
  omega

end bishops

end Chess.Count
