import ChessBound.CountPack
/-!
# Packed polynomial of one file

The polynomial is computed cell by cell in a compact layout and then spread to the layout `ix`.
-/

namespace Chess.Count

set_option exponentiation.threshold 100000

section
variable (Xw Xb Xm Xk : Nat)

/-- Monomial of a file read above `u` unmatched white pawns. -/
def mval (x u : Nat) (col : List Sh) : Nat :=
  if col.countP (· = .x) = x then
    Xw ^ col.countP (· = .w) * Xb ^ col.countP (· = .b) * Xm ^ (col.foldl stepH (u, 0)).2 *
      Xk ^ col.countP (· = .m) else 0

/-- Sum over all fillings of the cells with weights `ws`. -/
def Fn (ws : List (Sh → Nat)) (x u : Nat) : Nat :=
  S (pi (List.replicate ws.length allSh)) fun col => wprod ws col * mval Xw Xb Xm Xk x u col

theorem foldH_shift (col : List Sh) (u m : Nat) :
    (col.foldl stepH (u, m)).2 = m + (col.foldl stepH (u, 0)).2 := by
  induction col generalizing u m with
  | nil => simp
  | cons a col ih =>
    simp only [List.foldl_cons]
    cases a <;> cases u <;> simp only [stepH] <;> try exact ih _ _
    rw [ih _ (m + 1), ih _ (0 + 1)]; omega

theorem S_allSh (f : Sh → Nat) :
    S allSh f = f .e + (f .w + (f .b + (f .o + (f .x + (f .m + 0))))) := rfl

theorem Fn_nil (x u : Nat) : Fn Xw Xb Xm Xk [] x u = if x = 0 then 1 else 0 := by
  simp only [Fn, List.length_nil, List.replicate_zero, S_pi_nil, wprod, mval, List.countP_nil,
    List.foldl_nil, Nat.pow_zero, Nat.one_mul]
  by_cases h : x = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

/-- Value after a black pawn: a white pawn below is matched if there is one. -/
def prevU (F : Nat → Nat) : Nat → Nat
  | 0 => F 0
  | v + 1 => Xm * F v

def prevX (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | y + 1 => F y

theorem Fn_cons (w : Sh → Nat) (ws : List (Sh → Nat)) (x u : Nat) :
    Fn Xw Xb Xm Xk (w :: ws) x u =
      (w .e + w .o + w .m * Xk) * Fn Xw Xb Xm Xk ws x u +
      w .w * (Xw * Fn Xw Xb Xm Xk ws x (u + 1)) +
      w .b * (Xb * prevU Xm (Fn Xw Xb Xm Xk ws x) u) +
      w .x * prevX (fun y => Fn Xw Xb Xm Xk ws y u) x := by
  have hc : ∀ (a : Sh) (g : List Sh → Nat) (k : Nat),
      (∀ col, mval Xw Xb Xm Xk x u (a :: col) = k * g col) →
      S (pi (List.replicate ws.length allSh)) (fun col => w a * wprod ws col *
        mval Xw Xb Xm Xk x u (a :: col)) =
      w a * (k * S (pi (List.replicate ws.length allSh)) fun col => wprod ws col * g col) := by
    intro a g k h
    rw [← S_mul_left, ← S_mul_left]
    apply S_congr; intro col _; rw [h col]; ac_rfl
  unfold Fn
  simp only [List.length_cons, List.replicate_succ, S_pi_cons, wprod]
  have he := hc .e (mval Xw Xb Xm Xk x u) 1 (by
    intro col; simp only [mval, List.countP_cons, List.foldl_cons, stepH]; simp)
  have ho := hc .o (mval Xw Xb Xm Xk x u) 1 (by
    intro col; simp only [mval, List.countP_cons, List.foldl_cons, stepH]; simp)
  have hm := hc .m (mval Xw Xb Xm Xk x u) Xk (by
    intro col; simp only [mval, List.countP_cons, List.foldl_cons, stepH]
    by_cases hx : col.countP (fun a => decide (a = Sh.x)) = x <;> simp [hx, Nat.pow_succ] <;> ac_rfl)
  have hw := hc .w (mval Xw Xb Xm Xk x (u + 1)) Xw (by
    intro col; simp only [mval, List.countP_cons, List.foldl_cons, stepH]
    by_cases hx : col.countP (fun a => decide (a = Sh.x)) = x <;> simp [hx, Nat.pow_succ] <;> ac_rfl)
  have hb : S (pi (List.replicate ws.length allSh)) (fun col => w .b * wprod ws col *
        mval Xw Xb Xm Xk x u (.b :: col)) = w .b * (Xb * prevU Xm (fun v =>
          S (pi (List.replicate ws.length allSh)) fun col =>
              wprod ws col * mval Xw Xb Xm Xk x v col) u) := by
    cases u with
    | zero =>
      exact hc .b (mval Xw Xb Xm Xk x 0) Xb (by
        intro col; simp only [mval, List.countP_cons, List.foldl_cons, stepH]
        by_cases hx : col.countP (fun a => decide (a = Sh.x)) = x <;> simp [hx, Nat.pow_succ] <;> ac_rfl)
    | succ v =>
      have := hc .b (mval Xw Xb Xm Xk x v) (Xb * Xm) (by
        intro col; simp only [mval, List.countP_cons, List.foldl_cons, stepH, foldH_shift col v 1]
        by_cases hx : col.countP (fun a => decide (a = Sh.x)) = x <;>
          simp [hx, Nat.pow_succ, Nat.pow_add] <;> ac_rfl)
      rw [this, Nat.mul_assoc Xb]; rfl
  have hx : S (pi (List.replicate ws.length allSh)) (fun col => w .x * wprod ws col *
        mval Xw Xb Xm Xk x u (.x :: col)) = w .x * prevX (fun y =>
          S (pi (List.replicate ws.length allSh)) fun col =>
              wprod ws col * mval Xw Xb Xm Xk y u col) x := by
    cases x with
    | zero =>
      rw [S_eq_zero]; · simp [prevX]
      intro col _; simp [mval]
    | succ y =>
      have := hc .x (mval Xw Xb Xm Xk y u) 1 (by
        intro col; simp only [mval, List.countP_cons, List.foldl_cons, stepH]; simp)
      rw [this, Nat.one_mul]; rfl
  rw [S_allSh]
  rw [he, ho, hm, hw, hb, hx]
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- Values for `u = 0, 1, ...` from those of the cells above. -/
def goV (w : Sh → Nat) : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | p, a :: b :: L =>
    let ce := w .e + w .o + w .m * Xk
    (ce * a.1 + w .w * (Xw * b.1) + w .b * (Xb * p.1),
     ce * a.2 + w .w * (Xw * b.2) + w .b * (Xb * p.2) + w .x * a.1) ::
      goV w (Xm * a.1, Xm * a.2) (b :: L)
  | _, _ => []

def vec : List (Sh → Nat) → Nat → List (Nat × Nat)
  | [], n => (List.range n).map fun _ => (1, 0)
  | w :: ws, n =>
    let L := vec ws (n + 1)
    goV Xw Xb Xm Xk w (L.headD (0, 0)) L

theorem goV_eq (w : Sh → Nat) (ws : List (Sh → Nat)) (n u : Nat) (p : Nat × Nat)
    (hp : p = (prevU Xm (Fn Xw Xb Xm Xk ws 0) u, prevU Xm (Fn Xw Xb Xm Xk ws 1) u)) :
    goV Xw Xb Xm Xk w p ((List.range' u (n + 1)).map fun u =>
        (Fn Xw Xb Xm Xk ws 0 u, Fn Xw Xb Xm Xk ws 1 u)) =
      (List.range' u n).map fun u =>
        (Fn Xw Xb Xm Xk (w :: ws) 0 u, Fn Xw Xb Xm Xk (w :: ws) 1 u) := by
  induction n generalizing u p with
  | zero => simp [List.range', goV]
  | succ n ih =>
    have h1 := ih (u + 1) (Xm * Fn Xw Xb Xm Xk ws 0 u, Xm * Fn Xw Xb Xm Xk ws 1 u) rfl
    simp only [List.range'_succ, List.map_cons] at h1
    simp only [List.range'_succ, List.map_cons, goV]
    rw [h1]
    congr 1
    rw [Fn_cons, Fn_cons, hp]
    simp only [prevX, Nat.mul_zero, Nat.add_zero]

theorem vec_eq (ws : List (Sh → Nat)) (n : Nat) : vec Xw Xb Xm Xk ws n =
    (List.range' 0 n).map fun u => (Fn Xw Xb Xm Xk ws 0 u, Fn Xw Xb Xm Xk ws 1 u) := by
  induction ws generalizing n with
  | nil =>
    simp only [vec, List.range_eq_range', Fn_nil]
    rfl
  | cons w ws ih =>
    simp only [vec, ih]
    apply goV_eq
    simp only [List.range'_succ, List.map_cons, List.headD_cons]
    rfl

end

/-! ## Spreading to the layout -/

/-- Inner base: men on one file. -/
def Bk : Nat := BW ^ 9

def spread (s : Nat) : Nat :=
  S (List.range 7) fun a => BW ^ (7020 * a) * S (List.range (7 - a)) fun b => BW ^ (468 * b) *
    S (List.range 4) fun m => BW ^ (39 * m) * (s / Bk ^ ((a * 7 + b) * 4 + m) % Bk)

theorem shiftLeft_pow (x k n : Nat) : x <<< (n * k) = (2 ^ n) ^ k * x := by
  rw [Nat.shiftLeft_eq, ← Nat.pow_mul, Nat.mul_comm]

theorem shiftRight_pow (x k n : Nat) : x >>> (n * k) = x / (2 ^ n) ^ k := by
  rw [Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]

/-- `spread` with shifts and masks. -/
def spreadS (s : Nat) : Nat :=
  S (List.range 7) fun a => (S (List.range (7 - a)) fun b =>
    (S (List.range 4) fun m =>
      ((s >>> (1440 * ((a * 7 + b) * 4 + m))) &&& (2 ^ 1440 - 1)) <<< (160 * (39 * m)))
        <<< (160 * (468 * b))) <<< (160 * (7020 * a))

theorem Bk_eq : Bk = 2 ^ 1440 := by
  unfold Bk BW; rw [← Nat.pow_mul]

theorem spreadS_eq (s : Nat) : spreadS s = spread s := by
  unfold spreadS spread
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  simp only [shiftLeft_pow, shiftRight_pow, ← Bk_eq]
  rfl

/-- `k * x + a` without superfluous arithmetic. -/
def adw (k x a : Nat) : Nat := if k = 0 then a else if k = 1 then x + a else k * x + a

theorem adw_eq (k x a : Nat) : adw k x a = k * x + a := by
  unfold adw
  split
  · rename_i h; simp [h]
  · split
    · rename_i h; simp [h]
    · rfl

/-- `goV` with shifts. -/
def goVS (ew eb em ek : Nat) (w : Sh → Nat) : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
  | p, a :: b :: L =>
    let c0 := w .e + w .o
    (adw (w .b) (p.1 <<< eb) (adw (w .w) (b.1 <<< ew) (adw (w .m) (a.1 <<< ek)
        (if c0 = 1 then a.1 else c0 * a.1))),
     adw (w .b) (p.2 <<< eb) (adw (w .w) (b.2 <<< ew) (adw (w .m) (a.2 <<< ek)
        (adw (w .x) a.1 (if c0 = 1 then a.2 else c0 * a.2))))) ::
      goVS ew eb em ek w (a.1 <<< em, a.2 <<< em) (b :: L)
  | _, _ => []

theorem goVS_eq (ew eb em ek : Nat) (w : Sh → Nat) (p : Nat × Nat) (L : List (Nat × Nat)) :
    goVS ew eb em ek w p L = goV (2 ^ ew) (2 ^ eb) (2 ^ em) (2 ^ ek) w p L := by
  induction L generalizing p with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons b L =>
      have h1 : ∀ c x : Nat, (if c = 1 then x else c * x) = c * x := by
        intro c x; split
        · rename_i h; simp [h]
        · rfl
      simp only [goVS, goV, ih, adw_eq, h1, Nat.shiftLeft_eq]
      congr 1
      · congr 1
        · simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ _)]; omega
        · simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ _)]; omega
      · simp only [Nat.mul_comm]

def vecS (ew eb em ek : Nat) : List (Sh → Nat) → Nat → List (Nat × Nat)
  | [], n => (List.range n).map fun _ => (1, 0)
  | w :: ws, n =>
    let L := vecS ew eb em ek ws (n + 1)
    goVS ew eb em ek w (L.headD (0, 0)) L

theorem vecS_eq (ew eb em ek : Nat) (ws : List (Sh → Nat)) (n : Nat) :
    vecS ew eb em ek ws n = vec (2 ^ ew) (2 ^ eb) (2 ^ em) (2 ^ ek) ws n := by
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih => simp only [vecS, vec, ih, goVS_eq]

/-- Total weight of all fillings. -/
def totW : List (Sh → Nat) → Nat
  | [] => 1
  | w :: ws => S allSh w * totW ws

/-- Packed polynomial of a file. -/
def mk3 (r : Nat × Nat) (t : Nat) : P3 := ⟨spreadS r.1, spreadS r.2, t⟩

def colN (ws : List (Sh → Nat)) : P3 :=
  mk3 ((vecS (1440 * 28) (1440 * 4) 1440 160 ws 1).headD (0, 0)) (totW ws)

theorem vecS_Bk (ws : List (Sh → Nat)) (n : Nat) :
    vecS (1440 * 28) (1440 * 4) 1440 160 ws n = vec (Bk ^ 28) (Bk ^ 4) Bk BW ws n := by
  rw [vecS_eq, Nat.pow_mul, Nat.pow_mul, ← Bk_eq]; rfl

theorem vec_head (Xw Xb Xm Xk : Nat) (ws : List (Sh → Nat)) :
    (vec Xw Xb Xm Xk ws 1).headD (0, 0) = (Fn Xw Xb Xm Xk ws 0 0, Fn Xw Xb Xm Xk ws 1 0) := by
  rw [vec_eq]; rfl

theorem pow_layout (B a b m : Nat) : B ^ (((a * 15 + b) * 12 + m) * 39) =
    B ^ (7020 * a) * (B ^ (468 * b) * B ^ (39 * m)) := by
  rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

theorem S_wprod (ws : List (Sh → Nat)) :
    S (pi (List.replicate ws.length allSh)) (wprod ws) = totW ws := by
  induction ws with
  | nil => simp [wprod, totW]
  | cons w ws ih =>
    simp only [List.length_cons, List.replicate_succ, S_pi_cons, wprod, S_mul_left, ih, totW,
      S_mul_right]

/-- Weights for eight cells that forbid pawns on the first and last rank. -/
structure Cells (ws : List (Sh → Nat)) : Prop where
  len : ws.length = 8
  nz : ∀ col ∈ Cols, wprod ws col ≠ 0 → col.countP (· = .w) + col.countP (· = .b) ≤ 6
  tot : totW ws < BW

theorem Cols_len {col : List Sh} (h : col ∈ Cols) : col.length = 8 := by
  simpa [Cols] using length_of_mem_pi h

theorem colOK_of {ws : List (Sh → Nat)} (h : Cells ws) {col : List Sh} (hc : col ∈ Cols) :
    wprod ws col = 0 ∨ colOK (cstat col) := by
  by_cases h0 : wprod ws col = 0
  · exact Or.inl h0
  · right
    have h1 := h.nz col hc h0
    have h2 := cstat_mle col
    have h3 : col.countP (· = .m) ≤ 8 := by rw [← Cols_len hc]; exact List.countP_le_length
    simp only [colOK, cstat] at h2 ⊢
    omega
where
  cstat_mle (col : List Sh) : (cstat col).m ≤ (cstat col).w ∧ (cstat col).m ≤ (cstat col).b := by
    have key : ∀ (u : List Sh) (st : Nat × Nat),
        (u.foldl stepH st).1 + (u.foldl stepH st).2 ≤ st.1 + st.2 + u.countP (· = .w) ∧
        (u.foldl stepH st).2 ≤ st.2 + u.countP (· = .b) := by
      intro u
      induction u with
      | nil => intro st; simp
      | cons y u ih =>
        intro st
        simp only [List.foldl_cons, List.countP_cons]
        have h := ih (stepH st y)
        refine ⟨Nat.le_trans h.1 ?_, Nat.le_trans h.2 ?_⟩ <;> obtain ⟨w, m⟩ := st <;>
          cases w <;> cases y <;> simp [stepH] <;> omega
    have := key col (0, 0)
    simp only [cstat] at this ⊢
    omega

theorem spread_eq (ws : List (Sh → Nat)) (h : Cells ws) (x : Nat) :
    spread (Fn (Bk ^ 28) (Bk ^ 4) Bk BW ws x 0) =
      ev (colF ws) fun s => if s.x = x then BW ^ ix s else 0 := by
  let ω : List Sh → Nat := fun col =>
    if (cstat col).x = x then wprod ws col * BW ^ (cstat col).k else 0
  let j : List Sh → Nat := fun col => ((cstat col).w * 7 + (cstat col).b) * 4 + (cstat col).m
  have e1 : Fn (Bk ^ 28) (Bk ^ 4) Bk BW ws x 0 = S Cols fun col => ω col * Bk ^ j col := by
    unfold Fn; rw [h.len]
    apply S_congr; intro col _
    have hm : mval (Bk ^ 28) (Bk ^ 4) Bk BW x 0 col = if (cstat col).x = x then
      (Bk ^ 28) ^ (cstat col).w * (Bk ^ 4) ^ (cstat col).b * Bk ^ (cstat col).m *
        BW ^ (cstat col).k else 0 := rfl
    simp only [hm, ω, j]
    by_cases hx : (cstat col).x = x
    · rw [ite_eq_left hx, ite_eq_left hx]
      have : ∀ a b m : Nat, (Bk ^ 28) ^ a * (Bk ^ 4) ^ b * Bk ^ m = Bk ^ ((a * 7 + b) * 4 + m) := by
        intro a b m
        rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [this]; ac_rfl
    · rw [ite_eq_right hx, ite_eq_right hx]; simp
  have hω : S Cols ω < Bk := by
    have h1 : S Cols ω ≤ S Cols (fun col => wprod ws col * BW ^ 8) := by
      apply S_mono; intro col hc
      simp only [ω]; split
      · have h3 : (cstat col).k ≤ 8 := by
          rw [← Cols_len hc]; exact List.countP_le_length
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h3)
      · exact Nat.zero_le _
    have h2 : S Cols (wprod ws) = totW ws := by
      have := S_wprod ws; rw [h.len] at this; exact this
    rw [S_mul_right, h2] at h1
    refine Nat.lt_of_le_of_lt h1 ?_
    unfold Bk; rw [Nat.pow_succ' (n := 8)]
    exact Nat.mul_lt_mul_of_pos_right h.tot (Nat.pow_pos (by decide))
  let Y : Nat × Nat × Nat → Nat := fun t => BW ^ (((t.1 * 15 + t.2.1) * 12 + t.2.2) * 39)
  let ks : List (Nat × Nat × Nat) := (List.range 7).flatMap fun a =>
    (List.range (7 - a)).flatMap fun b => (List.range 4).map fun m => (a, b, m)
  let key : List Sh → Nat × Nat × Nat := fun col => ((cstat col).w, (cstat col).b, (cstat col).m)
  have hks : ks.Nodup := by decide
  have hmem : ∀ a b m, (a, b, m) ∈ ks ↔ a < 7 ∧ b < 7 - a ∧ m < 4 := by
    intro a b m
    simp only [ks, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h1, _, h2, _, h3, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨a, h1, b, h2, m, h3, rfl, rfl, rfl⟩
  have e2 : ev (colF ws) (fun s => if s.x = x then BW ^ ix s else 0) =
      S Cols fun col => ω col * Y (key col) := by
    rw [ev_colF]
    apply S_congr; intro col _
    simp only [ω, Y, key]
    by_cases hx : (cstat col).x = x
    · rw [ite_eq_left hx, ite_eq_left hx, Nat.mul_assoc, ← Nat.pow_add]; congr 2; unfold ix; omega
    · rw [ite_eq_right hx, ite_eq_right hx]; simp
  rw [e2, S_group Cols ks hks key ω Y]
  · have e3 : spread (Fn (Bk ^ 28) (Bk ^ 4) Bk BW ws x 0) =
        S ks fun t => (Fn (Bk ^ 28) (Bk ^ 4) Bk BW ws x 0 / Bk ^ ((t.1 * 7 + t.2.1) * 4 + t.2.2) % Bk) *
          Y t := by
      simp only [ks, spread, S_flatMap, S_map, Y, ← S_mul_left]
      apply S_congr; intro a _; apply S_congr; intro b _; apply S_congr; intro m _
      rw [pow_layout BW a b m]; ac_rfl
    rw [e3]
    apply S_congr; intro t ht
    refine congrArg (· * Y t) ?_
    rw [e1, S_digit _ _ _ _ _ hω]
    apply S_congr; intro col hc
    obtain ⟨a, b, m⟩ := t
    have ht := (hmem a b m).1 ht
    rcases colOK_of h hc with h0 | ⟨g1, g2, g3⟩
    · have : ω col = 0 := by simp [ω, h0]
      simp [this]
    · simp only [j, key, Prod.mk.injEq]
      by_cases hh : (cstat col).w = a ∧ (cstat col).b = b ∧ (cstat col).m = m
      · obtain ⟨rfl, rfl, rfl⟩ := hh; simp
      · rw [ite_eq_right hh, ite_eq_right]; intro he; apply hh; omega
  · intro col hc
    rcases colOK_of h hc with h0 | ⟨g1, g2, g3⟩
    · right; simp [ω, h0]
    · left; exact (hmem _ _ _).2 ⟨by omega, by omega, by omega⟩

theorem colN_rep (ws : List (Sh → Nat)) (h : Cells ws) : RepC (colF ws) (colN ws) := by
  unfold colN mk3
  rw [vecS_Bk, vec_head, spreadS_eq, spreadS_eq]
  refine ⟨?_, spread_eq ws h 0, spread_eq ws h 1, ?_⟩
  · intro t ht
    obtain ⟨col, hc, rfl⟩ := List.mem_map.1 ht
    exact colOK_of h hc
  · rw [ev_colF]
    have := S_wprod ws
    rw [h.len] at this
    simp only [Nat.mul_one]
    exact Nat.le_of_eq this

end Chess.Count
