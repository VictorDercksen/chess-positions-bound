import ChessBound.CountCol
import ChessBound.CountSafeCard
/-!
# Dynamic programme for the shapes around a king

For a fixed rank `r` of the own king, all eight files are treated at once: the polynomials of
one side are computed outwards from the king, then the other side is added in a backward pass
that sums over the distance to the edge of the board.
-/

namespace Chess.Count

set_option exponentiation.threshold 100000

/-! ## The files have valid cells -/

theorem cells_of (f : Nat → Sh → Nat) (h0 : f 0 .w = 0 ∧ f 0 .b = 0) (h7 : f 7 .w = 0 ∧ f 7 .b = 0)
    (h8 : ∀ y a, f y a ≤ 8) : Cells ((List.range 8).map f) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro col hc hw
    have hl := Cols_len hc
    match col, hl with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
      have e : wprod ((List.range 8).map f) [a0, a1, a2, a3, a4, a5, a6, a7] =
          f 0 a0 * (f 1 a1 * (f 2 a2 * (f 3 a3 * (f 4 a4 * (f 5 a5 * (f 6 a6 * (f 7 a7 * 1))))))) :=
        rfl
      rw [e] at hw
      have g0 : f 0 a0 ≠ 0 := fun h => hw (by rw [h, Nat.zero_mul])
      have g7 : f 7 a7 ≠ 0 := fun h => hw (by simp [h])
      have k0 : a0 ≠ .w ∧ a0 ≠ .b := ⟨fun h => g0 (h ▸ h0.1), fun h => g0 (h ▸ h0.2)⟩
      have k7 : a7 ≠ .w ∧ a7 ≠ .b := ⟨fun h => g7 (h ▸ h7.1), fun h => g7 (h ▸ h7.2)⟩
      have one : ∀ a : Sh, (if decide (a = .w) = true then 1 else 0) +
          (if decide (a = .b) = true then 1 else 0) ≤ 1 := by intro a; cases a <;> decide
      have q1 := one a1
      have q2 := one a2
      have q3 := one a3
      have q4 := one a4
      have q5 := one a5
      have q6 := one a6
      simp only [List.countP_cons, List.countP_nil, k0.1, k0.2, k7.1, k7.2, decide_false,
        Bool.false_eq_true, ite_false]
      omega
  · have h1 : ∀ ws : List (Sh → Nat), (∀ w ∈ ws, ∀ a, w a ≤ 8) → totW ws ≤ 48 ^ ws.length := by
      intro ws
      induction ws with
      | nil => intro _; exact Nat.le_refl _
      | cons w ws ih =>
        intro h
        have h2 := ih fun v hv => h v (by simp [hv])
        have h3 : S allSh w ≤ 48 := by
          rw [S_allSh]
          have h4 := h w (by simp)
          have := h4 .e; have := h4 .w; have := h4 .b; have := h4 .o; have := h4 .x; have := h4 .m
          omega
        rw [List.length_cons, Nat.pow_succ']
        exact Nat.mul_le_mul h3 h2
    have h2 := h1 ((List.range 8).map f) (by
      intro w hw a
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hw
      exact h8 y a)
    rw [List.length_map, List.length_range] at h2
    exact Nat.lt_of_le_of_lt h2 (by decide +kernel)

theorem rw'_le (o c : Bool) (a : Sh) : rw' o c a ≤ 8 := by
  cases o <;> cases c <;> cases a <;> decide

theorem cells_S (c : Color) (r i : Nat) (s s' : St) : Cells (wsS c r i s s') := by
  apply cells_of
  · constructor <;> simp [cellW, okS]
  · constructor <;> simp [cellW, okS]
  · intro y a
    unfold cellW
    split
    · split
      · exact rw'_le _ _ _
      · split
        · exact rw'_le _ _ _
        · split
          · exact rw'_le _ _ _
          · split
            · split <;> omega
            · omega
    · omega

theorem cells_K (r d u : Nat) : Cells (wsK r d u) := by
  apply cells_of
  · constructor <;> simp [kcW, okK]
  · constructor <;> simp [kcW, okK]
  · intro y a
    simp only [kcW]
    repeat' split
    all_goals omega

/-! ## Formal backward pass -/

theorem Stat.add_comm (s t : Stat) : s.add t = t.add s := by
  simp only [Stat.add]; congr 1 <;> omega

/-- King's file together with the other side. -/
def Kf (c : Color) (r n : Nat) : FP := mulF (kingF r) (sideF c r (7 - n))

/-- States that may follow `s`. -/
def succs (r n : Nat) (s : St) : List St := sts.filter fun s' => s'.sub s && s'.valid r (n + 2)

/-- Sum over all ways to continue a side from state `s` after `n` files with at most `j` more
files, multiplied by the rest of the board. -/
def Yf (c : Color) (r : Nat) : Nat → Nat → St → FP
  | 0, n, s => scale (endW r n s) (Kf c r n)
  | j + 1, n, s => scale (endW r n s) (Kf c r n) ++
      (succs r n s).flatMap fun s' => mulF (colF (wsS c r (n + 1) s s')) (Yf c r j (n + 1) s')

theorem ev_mul_comm (P Q : FP) (φ : Stat → Nat) : ev (mulF P Q) φ = ev (mulF Q P) φ := by
  rw [ev_mul, ev_mul]
  unfold ev
  simp only [← S_mul_left]
  rw [S_comm]
  apply S_congr; intro s _; apply S_congr; intro t _
  rw [Stat.add_comm]; ac_rfl

theorem ev_mul_assoc (P Q R : FP) (φ : Stat → Nat) :
    ev (mulF (mulF P Q) R) φ = ev (mulF P (mulF Q R)) φ := by
  rw [ev_mul, ev_mul, ev_mul]
  apply ev_congr; intro s _
  rw [ev_mul]
  apply ev_congr; intro t _
  apply ev_congr; intro u _
  rw [Stat.add_assoc]

theorem ev_swap3 (A C Y : FP) (φ : Stat → Nat) :
    ev (mulF A (mulF C Y)) φ = ev (mulF (mulF C A) Y) φ := by
  rw [← ev_mul_assoc A, ev_mul (mulF A C), ev_mul (mulF C A)]
  exact ev_mul_comm _ _ _

theorem ev_add (P : FP) (φ ψ : Stat → Nat) : ev P (fun s => φ s + ψ s) = ev P φ + ev P ψ := by
  unfold ev; rw [← S_add]; apply S_congr; intro s _; rw [Nat.mul_add]

theorem ev_mul_left (P : FP) (c : Nat) (φ : Stat → Nat) : ev P (fun s => c * φ s) = c * ev P φ := by
  unfold ev; rw [← S_mul_left]; apply S_congr; intro s _; rw [Nat.mul_left_comm]

theorem ev_mul_append (P Q R : FP) (φ : Stat → Nat) :
    ev (mulF P (Q ++ R)) φ = ev (mulF P Q) φ + ev (mulF P R) φ := by
  rw [ev_mul, ev_mul, ev_mul, ← ev_add]
  apply ev_congr; intro s _
  rw [ev_append]

theorem ev_mul_flatMap {α : Type} (P : FP) (l : List α) (f : α → FP) (φ : Stat → Nat) :
    ev (mulF P (l.flatMap f)) φ = S l fun a => ev (mulF P (f a)) φ := by
  induction l with
  | nil => rw [List.flatMap_nil, ev_mul]; unfold ev; simp [S_zero]
  | cons a l ih => rw [List.flatMap_cons, ev_mul_append, ih, S_cons]

theorem ev_flatMap_mul {α : Type} (P : FP) (l : List α) (f : α → FP) (φ : Stat → Nat) :
    ev (mulF (l.flatMap f) P) φ = S l fun a => ev (mulF (f a) P) φ := by
  rw [ev_mul_comm, ev_mul_flatMap]
  apply S_congr; intro a _; rw [ev_mul_comm]

theorem ev_scale_mul (n : Nat) (P Q : FP) (φ : Stat → Nat) :
    ev (mulF (scale n P) Q) φ = ev (mulF P (scale n Q)) φ := by
  rw [ev_mul, ev_scale, ev_mul, ← ev_mul_left]
  apply ev_congr; intro s _
  rw [ev_scale]

theorem S_filter {α : Type} (l : List α) (q : α → Bool) (f : α → Nat) :
    S (l.filter q) f = S l fun a => if q a then f a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : q a = true <;> simp [h, ih]

theorem back_eq (c : Color) (r : Nat) (φ : Stat → Nat) (j n : Nat) :
    S sts (fun s => ev (mulF (dpA c r n s) (Yf c r j n s)) φ) =
      S (List.range (j + 1)) fun i => ev (mulF (sideF c r (n + i)) (Kf c r (n + i))) φ := by
  have hside : ∀ n, S sts (fun s => ev (mulF (dpA c r n s) (scale (endW r n s) (Kf c r n))) φ) =
      ev (mulF (sideF c r n) (Kf c r n)) φ := by
    intro n
    unfold sideF
    rw [ev_flatMap_mul]
    apply S_congr; intro s _; rw [ev_scale_mul]
  induction j generalizing n with
  | zero =>
    simp only [Yf, hside, Nat.zero_add, S_range_succ, List.range_zero, S_nil, Nat.add_zero]
  | succ j ih =>
    simp only [Yf, ev_mul_append, S_add, hside]
    rw [S_range_succ' (j + 1), Nat.add_zero]
    congr 1
    have h1 := ih (n + 1)
    have h2 : (fun i => ev (mulF (sideF c r (n + (i + 1))) (Kf c r (n + (i + 1)))) φ) =
        fun i => ev (mulF (sideF c r (n + 1 + i)) (Kf c r (n + 1 + i))) φ := by
      funext i; rw [show n + (i + 1) = n + 1 + i by omega]
    rw [h2, ← h1]
    simp only [ev_mul_flatMap, dpA, ev_flatMap_mul, succs, prev, S_filter]
    rw [S_comm]
    apply S_congr; intro s' _
    apply S_congr; intro s _
    split
    · exact ev_swap3 _ _ _ _
    · rfl

/-- Both sides can be exchanged. -/
theorem term_swap (c : Color) (r n : Nat) (hn : n ≤ 7) (φ : Stat → Nat) :
    ev (mulF (sideF c r n) (Kf c r n)) φ = ev (mulF (sideF c r (7 - n)) (Kf c r (7 - n))) φ := by
  unfold Kf
  rw [show 7 - (7 - n) = n by omega, ev_swap3, ev_mul_comm]

/-- By symmetry only distances up to three files on one side are needed. -/
theorem geo_rank (c : Color) (r : Nat) (φ : Stat → Nat) :
    S (List.finRange 8) (fun f => ev (totF c r f.val) φ) = 2 * ev (Yf c r 3 0 (start r)) φ := by
  have h := back_eq c r φ 3 0
  have h1 : S sts (fun s => ev (mulF (dpA c r 0 s) (Yf c r 3 0 s)) φ) = ev (Yf c r 3 0 (start r)) φ := by
    have : ∀ s ∈ sts, ev (mulF (dpA c r 0 s) (Yf c r 3 0 s)) φ =
        if start r = s then ev (Yf c r 3 0 s) φ else 0 := by
      intro s _
      by_cases hs : start r = s
      · subst hs
        rw [ite_eq_left rfl, ev_mul]
        simp only [dpA, ite_true]
        simp [ev, Stat.zero_add]
      · rw [ite_eq_right hs, ev_mul]
        simp only [dpA]
        rw [ite_eq_right (fun e => hs e.symm)]; rfl
    rw [S_congr this, S_ite_eq sts (by decide) (start r), ite_eq_left (mem_sts _)]
  rw [h1] at h
  rw [h]
  have h2 : ∀ f : Fin 8, ev (totF c r f.val) φ =
      ev (mulF (sideF c r (7 - f.val)) (Kf c r (7 - f.val))) φ := by
    intro f
    unfold totF Kf
    rw [show 7 - (7 - f.val) = f.val by omega, ev_swap3]
    exact ev_mul_assoc _ _ _ _
  have h4 : S (List.finRange 8) (fun f => ev (totF c r f.val) φ) =
      S ((List.finRange 8).map fun f => 7 - f.val) fun n =>
        ev (mulF (sideF c r n) (Kf c r n)) φ := by
    rw [S_map]; exact S_congr fun f _ => h2 f
  have h5 : ((List.finRange 8).map fun f : Fin 8 => 7 - f.val).Perm
      (List.range (3 + 1) ++ (List.range (3 + 1)).map fun i => 7 - i) := by decide
  let T : Nat → Nat := fun n => ev (mulF (sideF c r n) (Kf c r n)) φ
  have e1 : S (List.range (3 + 1)) T =
      S (List.range (3 + 1)) fun i => ev (mulF (sideF c r (0 + i)) (Kf c r (0 + i))) φ :=
    S_congr fun i _ => by rw [Nat.zero_add]
  have e2 : S (List.range (3 + 1)) (fun i => T (7 - i)) = S (List.range (3 + 1)) T :=
    S_congr fun i hi => (term_swap c r i (by rw [List.mem_range] at hi; omega) φ).symm
  rw [h4, S_perm h5, S_append, S_map, Nat.two_mul, ← e1]
  exact congrArg (S (List.range (3 + 1)) T + ·) e2

/-! ## Packed evaluation -/

/-- Index of a state in `sts`. -/
def sidx (s : St) : Nat := 4 * (!s.u).toNat + 2 * (!s.h).toNat + (!s.d).toNat

theorem getD_sts {α : Type} (f : St → α) (s : St) (d : α) : (sts.map f).getD (sidx s) d = f s := by
  obtain ⟨u, h, e⟩ := s; cases u <;> cases h <;> cases e <;> rfl

/-- Entry for a state. -/
def at' (l : List P3) (s : St) : P3 := l.getD (sidx s) .zero

/-- All file polynomials for one rank: distance, state before, state after. -/
def colT3 (c : Color) (r : Nat) : List (List (List P3)) :=
  (List.range 7).map fun i => sts.map fun s => sts.map fun s' =>
    if s'.sub s && s'.valid r (i + 2) then colN (wsS c r (i + 1) s s') else .zero

def colG (tb : List (List (List P3))) (n : Nat) (s s' : St) : P3 :=
  at' ((tb.getD n []).getD (sidx s) []) s'

theorem colG_eq (c : Color) (r : Nat) {n : Nat} (hn : n < 7) (s s' : St)
    (h : (s'.sub s && s'.valid r (n + 2)) = true) :
    colG (colT3 c r) n s s' = colN (wsS c r (n + 1) s s') := by
  unfold colG colT3 at'
  rw [getD_map_range _ _ 0 hn, getD_sts, getD_sts, ite_eq_left h]

/-- One step of the forward pass. -/
def fwStep (tb : List (List (List P3))) (r n : Nat) (a : List P3) : List P3 :=
  sts.map fun s' => fin3 (sumP (prev r (n + 1) s') fun s => mulZ (colG tb n s s') (at' a s))

/-- Forward pass: polynomials of the first `n` files by state. -/
def fwd (tb : List (List (List P3))) (r : Nat) : Nat → List P3
  | 0 => sts.map fun s => if s = start r then ⟨1, 0, 1⟩ else .zero
  | n + 1 => fwStep tb r n (fwd tb r n)

/-- All stages of the forward pass, last stage first. -/
def fwAll (tb : List (List (List P3))) (r : Nat) : Nat → List (List P3)
  | 0 => [sts.map fun s => if s = start r then ⟨1, 0, 1⟩ else .zero]
  | n + 1 =>
    let l := fwAll tb r n
    fwStep tb r n (l.headD []) :: l

theorem fwAll_eq (tb : List (List (List P3))) (r n : Nat) :
    fwAll tb r n = (List.range (n + 1)).map fun i => fwd tb r (n - i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fwAll]
    rw [range_succ_map (n + 1), List.map_cons, List.map_map, ih, range_succ_map n]
    simp only [List.map_cons, List.headD_cons, Nat.sub_zero, fwd]
    congr 1
    have e : fwd tb r n :: List.map (fun i => fwd tb r (n - i)) (List.map (· + 1) (List.range n)) =
        List.map (fun i => fwd tb r (n - i)) (List.range (n + 1)) := by
      rw [range_succ_map n, List.map_cons]; rfl
    rw [e]
    show _ = List.map ((fun i => fwd tb r (n + 1 - i)) ∘ fun x => x + 1)
      (0 :: List.map (· + 1) (List.range n))
    rw [← range_succ_map n]
    apply List.map_congr_left; intro i _
    simp only [Function.comp]; congr 1; omega

theorem Rep.one : Rep [(Stat.zero, 1)] ⟨1, 0, 1⟩ := by
  intro _
  refine ⟨?_, ?_, ?_⟩ <;> simp [px, tx, ev, okT, Stat.zero, ix]

theorem fwd_rep (c : Color) (r : Nat) (n : Nat) (hn : n ≤ 7) (s : St) :
    Rep (dpA c r n s) (at' (fwd (colT3 c r) r n) s) := by
  induction n generalizing s with
  | zero =>
    unfold at' fwd
    rw [getD_sts]
    simp only [dpA]
    split
    · exact Rep.one
    · exact Rep.nil
  | succ n ih =>
    unfold at' fwd fwStep
    rw [getD_sts]
    apply step_rep
    · intro s' hs'; rw [colG_eq c r (by omega) _ _ (List.mem_filter.1 hs').2]
      exact colN_rep _ (cells_S c r _ _ _)
    · intro s' _; exact ih (by omega) s'

/-- Packed polynomial of a side with `n` files. -/
def sideN (fw : List (List P3)) (r n : Nat) : P3 :=
  sumP sts fun s => (at' (fw.getD (7 - n) []) s).scale (endW r n s)

def fwT (tb : List (List (List P3))) (r : Nat) : List (List P3) := fwAll tb r 7

theorem endW_pos (r n : Nat) (s : St) : 1 ≤ endW r n s := by
  unfold endW; split
  · decide
  · exact Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem sideN_rep (c : Color) (r n : Nat) (hn : n ≤ 7) :
    Rep (sideF c r n) (sideN (fwT (colT3 c r) r) r n) := by
  unfold sideF sideN fwT
  rw [fwAll_eq]
  apply Rep.sum
  intro s _
  rw [getD_map_range _ _ 0 (by omega), show 7 - (7 - n) = n by omega]
  exact (fwd_rep c r n hn s).scale _ (endW_pos r n s)

/-- Packed polynomial of the king's file. -/
def kingN (r : Nat) : P3 := sumP (guesses r) fun g => (colN (wsK r g.1 g.2)).scale (endK r g.1 g.2)

theorem kingN_rep (r : Nat) : RepC (kingF r) (kingN r) := by
  unfold kingF kingN
  apply RepC.sum
  intro g _
  exact (colN_rep _ (cells_K r _ _)).scale _

def kfT (fw : List (List P3)) (r : Nat) : List P3 :=
  let k := kingN r
  (List.range 8).map fun n => fin3 (sumP [()] fun _ => mulZ k (sideN fw r (7 - n)))

theorem kfT_rep (c : Color) (r n : Nat) (hn : n ≤ 7) :
    Rep (Kf c r n) ((kfT (fwT (colT3 c r) r) r).getD n .zero) := by
  unfold kfT
  simp only
  rw [getD_map_range _ _ 0 (by omega)]
  have := step_rep [()] (fun _ => kingF r) (fun _ => sideF c r (7 - n)) (fun _ => kingN r)
    (fun _ => sideN (fwT (colT3 c r) r) r (7 - n)) (fun _ _ => kingN_rep r)
    (fun _ _ => sideN_rep c r (7 - n) (by omega))
  simpa [Kf] using this

/-- Entry of the backward pass. -/
def yEnt (tb : List (List (List P3))) (kf : List P3) (r n : Nat) (b : List P3) (s : St) : P3 :=
  ((kf.getD n .zero).scale (endW r n s)).add
    (fin3 (sumP (succs r n s) fun s' => mulZ (colG tb n s s') (at' b s')))

/-- Backward pass; the entries belong to `3 - j` files already read. -/
def bwd (tb : List (List (List P3))) (kf : List P3) (r : Nat) : Nat → List P3
  | 0 => sts.map fun s => (kf.getD 3 .zero).scale (endW r 3 s)
  | j + 1 =>
    let b := bwd tb kf r j
    sts.map fun s => yEnt tb kf r (2 - j) b s

theorem yEnt_rep (c : Color) (r j n : Nat) (hn : n < 7) (b : List P3)
    (hb : ∀ s, Rep (Yf c r j (n + 1) s) (at' b s)) (s : St) :
    Rep (Yf c r (j + 1) n s) (yEnt (colT3 c r) (kfT (fwT (colT3 c r) r) r) r n b s) := by
  unfold yEnt Yf
  apply Rep.append
  · exact (kfT_rep c r n (by omega)).scale _ (endW_pos r n s)
  · apply step_rep
    · intro s' hs'; rw [colG_eq c r hn _ _ (List.mem_filter.1 hs').2]
      exact colN_rep _ (cells_S c r _ _ _)
    · intro s' _; exact hb s'

theorem bwd_rep (c : Color) (r j : Nat) (hj : j ≤ 2) (s : St) :
    Rep (Yf c r j (3 - j) s) (at' (bwd (colT3 c r) (kfT (fwT (colT3 c r) r) r) r j) s) := by
  induction j generalizing s with
  | zero =>
    unfold at' bwd
    rw [getD_sts]
    exact (kfT_rep c r 3 (by omega)).scale _ (endW_pos r 3 s)
  | succ j ih =>
    unfold at' bwd
    simp only
    rw [getD_sts, show 3 - (j + 1) = 2 - j by omega]
    apply yEnt_rep c r j (2 - j) (by omega)
    intro s'
    have := ih (by omega) s'
    rwa [show 3 - j = 2 - j + 1 by omega] at this

/-- Packed polynomial for the boards with the king on rank `r`, file a to d. -/
def rankN (c : Color) (r : Nat) : P3 :=
  let tb := colT3 c r
  let kf := kfT (fwT tb r) r
  yEnt tb kf r 0 (bwd tb kf r 2) (start r)

theorem rankN_rep (c : Color) (r : Nat) : Rep (Yf c r 3 0 (start r)) (rankN c r) := by
  unfold rankN
  exact yEnt_rep c r 2 0 (by omega) _ (fun s => bwd_rep c r 2 (by omega) s) (start r)

/-! ## Reading the result -/

/-- Weighted sum of the coefficients with one enemy king. -/
def valN (T : Nat) (cc : Nat → Nat → Nat → Nat → Nat) : Nat :=
  S (List.range 9) fun w => S (List.range 9) fun b =>
    S (List.range 9) fun m => S (List.range 31) fun k =>
      T / BW ^ (((w * 15 + b) * 12 + m) * 39 + k) % BW * cc k w b m

theorem valN_eq (P : FP) (cc : Nat → Nat → Nat → Nat → Nat) (hP : tx P < BW)
    (h0 : ∀ k w b m, 30 < k ∨ 8 < w ∨ 8 < b ∨ 8 < m → cc k w b m = 0) :
    ev P (cS cc) = valN (px 1 P) cc := by
  let ks : List (Nat × Nat × Nat × Nat) := (List.range 9).flatMap fun w =>
    (List.range 9).flatMap fun b => (List.range 9).flatMap fun m => (List.range 31).map fun k => (w, b, m, k)
  let ω : Stat × Nat → Nat := fun t => if okT t.1 = true ∧ t.1.x = 1 then t.2 else 0
  let key : Stat × Nat → Nat × Nat × Nat × Nat := fun t => (t.1.w, t.1.b, t.1.m, t.1.k)
  let f : Nat × Nat × Nat × Nat → Nat := fun q => cc q.2.2.2 q.1 q.2.1 q.2.2.1
  have hr : ∀ n, (List.range n).Pairwise (· ≠ ·) := fun n => List.nodup_range
  have hks : ks.Nodup := by
    simp only [ks]
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun w _ => ?_, (hr 9).imp ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun b _ => ?_, (hr 9).imp ?_⟩
      · rw [List.pairwise_flatMap]
        refine ⟨fun m _ => ?_, (hr 9).imp ?_⟩
        · rw [List.pairwise_map]
          exact (hr 31).imp fun h he => h (by simpa using he)
        · intro m m' h x hx y hy he
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
          exact h (by simp at he; exact he.1)
      · intro b b' h x hx y hy he
        simp only [List.mem_flatMap, List.mem_map] at hx hy
        obtain ⟨_, _, _, _, rfl⟩ := hx
        obtain ⟨_, _, _, _, rfl⟩ := hy
        exact h (by simp at he; exact he.1)
    · intro w w' h x hx y hy he
      simp only [List.mem_flatMap, List.mem_map] at hx hy
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hx
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hy
      exact h (by simp at he; exact he.1)
  have e1 : ev P (cS cc) = S P fun t => ω t * f (key t) := by
    unfold ev
    apply S_congr; intro t _
    simp only [ω, f, key, cS]
    by_cases hx : t.1.x = 1
    · by_cases ho : okT t.1 = true
      · rw [ite_eq_left hx, ite_eq_left ⟨ho, hx⟩]
      · rw [ite_eq_left hx, ite_eq_right (fun h => ho h.1), h0, Nat.mul_zero, Nat.mul_zero]
        simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at ho; omega
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2), Nat.mul_zero, Nat.zero_mul]
  have e2 : px 1 P = S P fun t => ω t * BW ^ ix t.1 := by
    unfold px ev
    apply S_congr; intro t _
    simp only [ω]
    by_cases h : okT t.1 = true ∧ t.1.x = 1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Nat.mul_zero, Nat.zero_mul]
  have hω : S P ω < BW := by
    refine Nat.lt_of_le_of_lt ?_ hP
    unfold tx ev
    apply S_mono; intro t _
    simp only [ω]
    by_cases h : okT t.1 = true ∧ t.1.x = 1
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩, Nat.mul_one]; exact Nat.le_refl _
    · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [e1, S_group P ks hks key ω f]
  · have e3 : valN (px 1 P) cc = S ks fun q =>
        px 1 P / BW ^ (((q.1 * 15 + q.2.1) * 12 + q.2.2.1) * 39 + q.2.2.2) % BW * f q := by
      simp only [ks, valN, S_flatMap, S_map, f]
    rw [e3]
    apply S_congr; intro q hq
    refine congrArg (· * f q) ?_
    rw [e2, S_digit P ω (fun t => ix t.1) BW _ hω]
    apply S_congr; intro t _
    simp only [ks, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    obtain ⟨w, hw, b, hb, m, hm, k, hk, rfl⟩ := hq
    simp only [ω, key, Prod.mk.injEq]
    by_cases ho : okT t.1 = true ∧ t.1.x = 1
    · rw [ite_eq_left ho]
      have ho1 := ho.1
      simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at ho1
      by_cases hh : t.1.w = w ∧ t.1.b = b ∧ t.1.m = m ∧ t.1.k = k
      · rw [ite_eq_left hh]; obtain ⟨rfl, rfl, rfl, rfl⟩ := hh
        rw [ite_eq_left]; rfl
      · rw [ite_eq_right hh, ite_eq_right]; unfold ix; omega
    · rw [ite_eq_right ho]; simp
  · intro t _
    simp only [ω, key]
    by_cases ho : okT t.1 = true ∧ t.1.x = 1
    · left
      have ho1 := ho.1
      simp only [okT, Bool.and_eq_true, decide_eq_true_eq] at ho1
      simp only [ks, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨_, by omega, _, by omega, _, by omega, _, by omega, rfl⟩
    · right; rw [ite_eq_right ho, Nat.zero_mul]

/-- Faster reading of the digits, block by block. -/
def valF (T : Nat) (cc : Nat → Nat → Nat → Nat → Nat) : Nat :=
  S (List.range 9) fun w =>
    let tw := (T >>> (160 * (7020 * w))) &&& (2 ^ (160 * 7020) - 1)
    S (List.range 9) fun b =>
      let tb := (tw >>> (160 * (468 * b))) &&& (2 ^ (160 * 468) - 1)
      S (List.range 9) fun m =>
        let tm := (tb >>> (160 * (39 * m))) &&& (2 ^ (160 * 39) - 1)
        S (List.range 31) fun k => ((tm >>> (160 * k)) &&& (2 ^ 160 - 1)) * cc k w b m

theorem block_mod (B T i j L : Nat) (h : j < L) :
    T / B ^ i % B ^ L / B ^ j % B = T / B ^ (i + j) % B := by
  have h1 : L = j + (1 + (L - j - 1)) := by omega
  rw [h1, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.pow_one, Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem block_mod2 (B T i j L M : Nat) (h : j + M ≤ L) :
    T / B ^ i % B ^ L / B ^ j % B ^ M = T / B ^ (i + j) % B ^ M := by
  have h1 : L = j + (M + (L - j - M)) := by omega
  rw [h1, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem valF_eq (T : Nat) (cc : Nat → Nat → Nat → Nat → Nat) : valF T cc = valN T cc := by
  unfold valF valN
  apply S_congr; intro w _
  apply S_congr; intro b hb
  apply S_congr; intro m hm
  apply S_congr; intro k hk
  rw [List.mem_range] at hb hm hk
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  simp only [shiftRight_pow]
  rw [Nat.pow_mul 2 160 7020, Nat.pow_mul 2 160 468, Nat.pow_mul 2 160 39]
  change T / BW ^ (7020 * w) % BW ^ 7020 / BW ^ (468 * b) % BW ^ 468 / BW ^ (39 * m) % BW ^ 39 /
    BW ^ k % BW * _ = _
  rw [block_mod _ _ _ _ _ (by omega), block_mod2 _ _ _ _ _ _ (by omega),
    block_mod _ _ _ _ _ (by omega)]
  rw [show 7020 * w + 468 * b + (39 * m + k) = ((w * 15 + b) * 12 + m) * 39 + k by omega]

/-- Check of the contribution of one rank. -/
def rankOK (c : Color) (r : Nat) (cc : Nat → Nat → Nat → Nat → Nat) (N : Nat) : Bool :=
  let p := rankN c r
  Nat.blt p.t (BW - 1) && Nat.ble (2 * valF p.t1 cc) N

theorem rank_le (c : Color) (r : Nat) (cc : Nat → Nat → Nat → Nat → Nat) (N : Nat)
    (h0 : ∀ k w b m, 30 < k ∨ 8 < w ∨ 8 < b ∨ 8 < m → cc k w b m = 0)
    (h : rankOK c r cc N = true) :
    S (List.finRange 8) (fun f => ev (totF c r f.val) (cS cc)) ≤ N := by
  unfold rankOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [Nat.blt_eq] at h1
  obtain ⟨_, a2, a3⟩ := rankN_rep c r h1
  rw [geo_rank, valN_eq _ cc (by omega) h0, ← a2, ← valF_eq]
  exact Nat.le_of_ble_eq_true h2

/-- Total over all squares of the king. -/
theorem geo_total (c : Color) (cc : Nat → Nat → Nat → Nat → Nat) (Ns : List Nat)
    (h0 : ∀ k w b m, 30 < k ∨ 8 < w ∨ 8 < b ∨ 8 < m → cc k w b m = 0)
    (h : ∀ r < 8, rankOK c r cc (Ns.getD r 0) = true) :
    geoSum c (cS cc) ≤ S (List.range 8) fun r => Ns.getD r 0 := by
  unfold geoSum
  have : S (List.range 8) (fun r => Ns.getD r 0) =
      S (List.finRange 8) (fun r => Ns.getD r.val 0) := by
    have : List.range 8 = (List.finRange 8).map Fin.val := by decide
    rw [this, S_map]
  rw [this]
  apply S_mono; intro r _
  exact rank_le c r.val cc _ h0 (h r.val r.isLt)

end Chess.Count
