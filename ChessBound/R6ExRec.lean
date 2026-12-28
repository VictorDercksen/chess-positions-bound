import ChessBound.R6ExBase
/-!
# Exact constants, part 5: the recursion in packed numbers

`V w js κ` packs the numbers for all class vectors at `D`'s king and all numbers of free officers. `RR_ok`: the recursion `RR` gives `V`
if the table entries (`KtOk`) and the masks (`McOk`) are correct.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-! ## Packed numbers -/

/-- Number of digits. -/
abbrev PP : Nat := 18225

def Vs (f : Nat → Nat) : Nat := S (List.range PP) fun p => f p * Bx ^ p

theorem Bx_eq : Bx = 2 ^ 80 := by decide
theorem Bx_pos : 0 < Bx := by decide

theorem Vs_dig {f : Nat → Nat} (h : ∀ p, f p < Bx) (p : Nat) : Vs f / Bx ^ p % Bx = if p < PP then f p else 0 := digits_range f Bx h PP p
theorem Vs_lt {f : Nat → Nat} (h : ∀ p, f p < Bx) : Vs f < Bx ^ PP := digits_lt f Bx h PP

theorem Vs_ext {x : Nat} {f : Nat → Nat} (hx : x < Bx ^ PP) (h : ∀ p < PP, x / Bx ^ p % Bx = f p) : x = Vs f := by
  rw [num_digits Bx PP x hx]
  unfold Vs
  apply S_congr; intro p hp
  rw [h p (List.mem_range.1 hp)]

theorem Vs_add (f g : Nat → Nat) : Vs f + Vs g = Vs fun p => f p + g p := by
  unfold Vs; rw [← S_add]; apply S_congr; intro p _; rw [Nat.add_mul]

theorem Vs_congr {f g : Nat → Nat} (h : ∀ p < PP, f p = g p) : Vs f = Vs g := by
  unfold Vs; apply S_congr; intro p hp; rw [h p (List.mem_range.1 hp)]

/-- Shift by the 675 digits of one more free officer of color 0. -/
theorem Vs_shift {f : Nat → Nat} (h : ∀ p, f p < Bx) :
    Nat.shiftRight (Vs f) sh = Vs fun p => if p + 675 < PP then f (p + 675) else 0 := by
  show Vs f >>> sh = _
  have e : (2 : Nat) ^ sh = Bx ^ 675 := by rw [Bx_eq, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, e]
  refine Vs_ext (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Vs_lt h)) fun p _ => ?_
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Vs_dig h, Nat.add_comm]

theorem Vs_mask {f : Nat → Nat} (h : ∀ p, f p < Bx) (v : Nat → Bool) :
    Nat.land (Vs f) (Vs fun p => if v p = true then Bx - 1 else 0) = Vs fun p => if v p = true then f p else 0 := by
  show Vs f &&& _ = _
  have h2 : ∀ p, (if v p = true then Bx - 1 else 0) < Bx := fun p => by split <;> decide
  refine Vs_ext (Nat.lt_of_le_of_lt Nat.and_le_left (Vs_lt h)) fun p hp => ?_
  have e : ∀ x y : Nat, (x &&& y) / Bx ^ p % Bx = (x / Bx ^ p % Bx) &&& (y / Bx ^ p % Bx) := by
    intro x y
    rw [Bx_eq, ← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rw [e, Vs_dig h, Vs_dig h2, ite_eq_left hp, ite_eq_left hp]
  split
  · have := h p
    rw [Bx_eq] at this ⊢
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  · exact Nat.and_zero _

/-! ## The values -/

def iv (k : Nat) : Iv := Is.getD k ⟨0, 0, 0, 0⟩

/-- Digit of the number for the officers `js` and the key `κ`. -/
def vd (w : Nat → List Cc → Nat) (js : List Cc) (κ : Ky) (p : Nat) : Nat :=
  if js.length + (iv (p % 675)).s + p / 675 ≤ κ.t then
    NG w κ (js.map oj ++ (il (iv (p % 675)) ++ fl (p / 675) (κ.t - js.length - (iv (p % 675)).s - p / 675))) else 0

def vdo (w : Nat → List Cc → Nat) (js : List Cc) (o : Option Ky) (p : Nat) : Nat := match o with | none => 0 | some κ => vd w js κ p

/-- What the table of the letters of `M` has to satisfy: no order, and a size that keeps the digits small. -/
structure Wt (w : Nat → List Cc → Nat) (T : Nat) : Prop where
  perm : ∀ E {X X' : List Cc}, X.Perm X' → w E X = w E X'
  bd : ∃ K, K * 8 ^ T < 2 ^ 79 ∧ ∀ E X, w E X ≤ K * 4 ^ X.length

theorem S_spl_one {α : Type} (l : List α) : S (spl l) (fun _ => 1) = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [S_spl_cons x l fun _ _ => 1, S_add, ih, List.length_cons, Nat.pow_succ]; omega

theorem NG_le {w : Nat → List Cc → Nat} {K : Nat} (h : ∀ E X, w E X ≤ K * 4 ^ X.length) (κ : Ky) (L : List Of) : NG w κ L ≤ K * 8 ^ L.length := by
  have h1 : NG w κ L ≤ S (spl L) fun _ => K * 4 ^ L.length := by
    unfold NG bs
    apply S_mono; intro p hp
    have h2 := spl_length hp
    refine Nat.le_trans (S_mono (g := fun _ => K * 4 ^ p.1.length) fun v _ => ?_) ?_
    · split
      · have := h (min κ.A (κ.C - exS κ.q κ.r κ.n κ.d κ.l ((p.2.map cm).zip v))) (p.1.map cd)
        rwa [List.length_map] at this
      · exact Nat.zero_le _
    · have : S (pi ((p.2.map cm).map fun _ => K4)) (fun _ => K * 4 ^ p.1.length) =
          K * 4 ^ p.1.length * S (pi ((p.2.map cm).map fun _ => K4)) (fun _ => 1) := by
        rw [← S_mul_left]; apply S_congr; intro _ _; rw [Nat.mul_one]
      rw [this, S_pi_K4, List.length_map, Nat.mul_assoc, ← Nat.pow_add, h2]
      exact Nat.le_refl _
  refine Nat.le_trans h1 (Nat.le_of_eq ?_)
  have : S (spl L) (fun _ => K * 4 ^ L.length) = K * 4 ^ L.length * S (spl L) (fun _ => 1) := by
    rw [← S_mul_left]; apply S_congr; intro _ _; rw [Nat.mul_one]
  rw [this, S_spl_one, Nat.mul_assoc, ← Nat.mul_pow]

theorem il_len (i : Iv) : (il i).length = i.s := by unfold il Iv.s; simp; omega
theorem fl_len (a b : Nat) : (fl a b).length = a + b := by unfold fl; simp

theorem vd_lt' {w : Nat → List Cc → Nat} {T : Nat} (hw : Wt w T) (js : List Cc) (κ : Ky) (hT : κ.t ≤ T) (p : Nat) : vd w js κ p < 2 ^ 79 := by
  obtain ⟨K, h1, h2⟩ := hw.bd
  unfold vd
  split
  · rename_i h
    refine Nat.lt_of_le_of_lt (NG_le h2 _ _) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)) h1)
    rw [List.length_append, List.length_append, List.length_map, il_len, fl_len]; omega
  · decide

theorem vd_lt {w : Nat → List Cc → Nat} {T : Nat} (hw : Wt w T) (js : List Cc) (κ : Ky) (hT : κ.t ≤ T) (p : Nat) : vd w js κ p < Bx :=
  Nat.lt_trans (vd_lt' hw js κ hT p) (by decide)

/-! ## Correct tables -/

inductive McOk : Mc → Nat → Prop
  | nil (μ : Nat) (h : 27 ≤ μ) : McOk .nil μ
  | cons {mk : Nat} {nx : Mc} (μ : Nat) (h : mk = Vs fun p => if Nat.ble ((iv (p % 675)).s + p / 675) μ = true then Bx - 1 else 0)
      (hn : McOk nx (μ + 1)) : McOk (.cons mk nx) μ

inductive KtOk (w : Nat → List Cc → Nat) (T : Nat) : Kt → Option Ky → Prop
  | dead : KtOk w T .dead none
  | zero (κ : Ky) (h : ∀ L : List Of, L.length = κ.t → NG w κ L = 0) : KtOk w T .dead (some κ)
  | node {u : Nat} {r q n b0 b1 : Kt} (κ : Ky) (h : u = Vs (vd w [] κ)) (hκ : κ.ok) (hT : κ.t ≤ T)
      (hr : KtOk w T r (κ.add .rook true)) (hq : KtOk w T q (κ.add .queen true)) (hn : KtOk w T n (κ.add .knight true))
      (h0 : KtOk w T b0 (κ.add .bishop true)) (h1 : KtOk w T b1 (κ.add .bishop false)) : KtOk w T (.node u r q n b0 b1) (some κ)
  | norm {k : Kt} (κ κ' : Ky) (ht : κ'.t = κ.t) (h : ∀ L, NG w κ L = NG w κ' L) (hk : KtOk w T k (some κ')) : KtOk w T k (some κ)

theorem add_t {κ κ' : Ky} {k : Kind} {c : Bool} (h : κ.add k c = some κ') : κ'.t = κ.t - 1 := by
  unfold Ky.add at h
  repeat' split at h
  all_goals first | cases h; rfl | cases h

theorem add_rook (κ : Ky) (c : Bool) : κ.add .rook c = κ.add .rook true := rfl
theorem add_queen (κ : Ky) (c : Bool) : κ.add .queen c = κ.add .queen true := rfl
theorem add_knight (κ : Ky) (c : Bool) : κ.add .knight c = κ.add .knight true := rfl

/-- The recursion for one digit. -/
theorem vd_rec {w : Nat → List Cc → Nat} {T : Nat} (hw : Wt w T) (κ : Ky) (hκ : κ.ok) (hT : κ.t ≤ T) (hT' : T ≤ 26) (x : Cc) (js : List Cc)
    (hl : js.length + 1 ≤ κ.t) (p : Nat) (hp : p < PP) :
    vd w (x :: js) κ p + hitS x.1 (fun k => vdo w js (κ.add k x.2) p) =
      if x.2 = true then (if p + 675 < PP then vd w js κ (p + 675) else 0)
      else if Nat.ble ((iv (p % 675)).s + p / 675) (κ.t - (js.length + 1)) = true then vd w js κ p else 0 := by
  obtain ⟨f, c⟩ := x
  simp only
  have hz : ∀ k, ¬ (js.length + 1 + (iv (p % 675)).s + p / 675 ≤ κ.t) → vdo w js (κ.add k c) p = 0 := by
    intro k h
    cases hk : κ.add k c with
    | none => rfl
    | some κ' =>
      show vd w js κ' p = 0
      unfold vd; rw [add_t hk, ite_eq_right (by omega)]
  have e1 : (p + 675) / 675 = p / 675 + 1 := by omega
  have e2 : (p + 675) % 675 = p % 675 := by omega
  have hP : p < 18225 := hp
  by_cases hv : js.length + 1 + (iv (p % 675)).s + p / 675 ≤ κ.t
  · let F1 := κ.t - (js.length + 1) - (iv (p % 675)).s - p / 675
    let L := js.map oj ++ (il (iv (p % 675)) ++ fl (p / 675) F1)
    have a1 : vd w ((f, c) :: js) κ p = NG w κ (⟨f, .n, c⟩ :: L) := by
      unfold vd; rw [List.length_cons, ite_eq_left hv]; rfl
    have a2 : ∀ k, vdo w js (κ.add k c) p = NGo w (κ.add k c) L := by
      intro k
      cases hk : κ.add k c with
      | none => rfl
      | some κ' =>
        show vd w js κ' p = NG w κ' L
        unfold vd; rw [add_t hk, ite_eq_left (by omega)]
        simp only [L, F1]
        rw [show κ.t - 1 - js.length - (iv (p % 675)).s - p / 675 = κ.t - (js.length + 1) - (iv (p % 675)).s - p / 675 by omega]
    have a3 : hitS f (fun k => vdo w js (κ.add k c) p) = hitS f (fun k => NGo w (κ.add k c) L) := by simp only [a2]
    rw [a1, a3, NG_rec w κ hκ f c L]
    have hpm : ∀ {L L' : List Of}, L.Perm L' → NG w κ L = NG w κ L' := fun h =>
      S_spl_perm h (fun X Y => bs κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (X.map cd)) (Y.map cm)) fun X X' Y Y' h1 h2 => by
        rw [bs_perm _ _ _ _ _ _ _ (h2.map cm)]; congr 1; funext e; exact hw.perm _ (h1.map cd)
    cases c with
    | true =>
      rw [ite_eq_left rfl, ite_eq_left (show p + 675 < PP by show p + 675 < 18225; omega)]
      unfold vd
      rw [e1, e2, ite_eq_left (by omega)]
      rw [show κ.t - js.length - (iv (p % 675)).s - (p / 675 + 1) = F1 by simp only [F1]; omega]
      apply hpm
      simp only [L, fl, List.replicate_succ, List.cons_append]
      exact (List.perm_middle.symm.trans ((List.perm_middle.symm).append_left _))
    | false =>
      rw [ite_eq_right (by decide), ite_eq_left (Nat.ble_eq_true_of_le (by omega))]
      unfold vd
      rw [ite_eq_left (by omega)]
      rw [show κ.t - js.length - (iv (p % 675)).s - p / 675 = F1 + 1 by simp only [F1]; omega]
      apply hpm
      simp only [L, fl, List.replicate_succ]
      refine List.perm_middle.symm.trans (List.Perm.append_left _ ?_)
      exact List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)
  · have a1 : vd w ((f, c) :: js) κ p = 0 := by unfold vd; rw [List.length_cons]; exact ite_eq_right (by omega)
    have a3 : hitS f (fun k => vdo w js (κ.add k c) p) = 0 := by
      cases f <;> simp only [hitS, hz _ hv]
    rw [a1, a3]
    symm
    split
    · split
      · unfold vd; rw [e1, e2]; exact ite_eq_right (by omega)
      · rfl
    · exact ite_eq_right fun h => hv (by have := Nat.le_of_ble_eq_true h; omega)

/-! ## Soundness of the recursion -/

theorem RR_dead (js : List Cc) (m : Mc) : RR js .dead m = 0 := by cases js <;> rfl

theorem RR_cons (x : Cc) (js : List Cc) (u : Nat) (r q n b0 b1 : Kt) (mk : Nat) (nx : Mc) :
    RR (x :: js) (.node u r q n b0 b1) (.cons mk nx) = Nat.sub
      (Bool.rec (Nat.land (RR js (.node u r q n b0 b1) nx) mk) (Nat.shiftRight (RR js (.node u r q n b0 b1) nx) sh) x.2)
      (Fl.rec (motive := fun _ => Nat) 0 (Nat.add (RR js r (.cons mk nx)) (RR js q (.cons mk nx)))
        (Nat.add (RR js (Bool.rec b1 b0 x.2) (.cons mk nx)) (RR js q (.cons mk nx))) (RR js n (.cons mk nx)) x.1) := rfl

theorem RR_ok {w : Nat → List Cc → Nat} {T : Nat} (hw : Wt w T) (hT' : T ≤ 26) (js : List Cc) : ∀ {k : Kt} {o : Option Ky}, KtOk w T k o →
    ∀ m : Mc, (∀ κ, o = some κ → js.length ≤ κ.t ∧ McOk m (κ.t - js.length)) → RR js k m = Vs (vdo w js o) := by
  have zero : Vs (fun _ => 0) = 0 := by unfold Vs; simp only [Nat.zero_mul, S_zero]
  induction js with
  | nil =>
    intro k o hk
    induction hk with
    | dead => intro m _; exact zero.symm
    | zero κ h =>
      intro m _
      symm
      refine (Vs_congr fun p _ => ?_).trans zero
      show vd w [] κ p = 0
      unfold vd; split
      · apply h; rw [List.length_append, List.length_append, List.length_map, il_len, fl_len]; simp only [List.length_nil]
        rename_i h; simp only [List.length_nil] at h; omega
      · rfl
    | node κ h => intro m _; exact h
    | norm κ κ' ht h _ ih =>
      intro m hm
      rw [ih m fun κ₁ e => by cases e; rw [ht]; exact hm κ rfl]
      apply Vs_congr; intro p _
      show vd w [] κ' p = vd w [] κ p
      unfold vd; simp only [ht, h]
  | cons x js ihj =>
    intro k o hk
    induction hk with
    | dead => intro m _; exact zero.symm
    | zero κ h =>
      intro m _
      symm
      refine (Vs_congr fun p _ => ?_).trans zero
      show vd w (x :: js) κ p = 0
      unfold vd; split
      · apply h; rw [List.length_append, List.length_append, List.length_map, il_len, fl_len]; omega
      · rfl
    | norm κ κ' ht h _ ih =>
      intro m hm
      rw [ih m fun κ₁ e => by cases e; rw [ht]; exact hm κ rfl]
      apply Vs_congr; intro p _
      show vd w (x :: js) κ' p = vd w (x :: js) κ p
      unfold vd; simp only [ht, h]
    | @node u r q n b0 b1 κ h hκ hT hr hq hn h0 h1 =>
      intro m hm
      obtain ⟨hl, hmo⟩ := hm κ rfl
      rw [List.length_cons] at hl hmo
      cases hmo with
      | nil h => omega
      | @cons mk nx _ hmk hnx =>
        have main := ihj (KtOk.node κ h hκ hT hr hq hn h0 h1) nx fun κ₁ e => by
          cases e; exact ⟨by omega, by rw [show κ.t - js.length = κ.t - (js.length + 1) + 1 by omega]; exact hnx⟩
        have ch : ∀ {k' : Kt} {kd : Kind} {c : Bool}, KtOk w T k' (κ.add kd c) → RR js k' (.cons mk nx) = Vs (vdo w js (κ.add kd c)) := by
          intro k' kd c hk'
          refine ihj hk' _ fun κ₁ e => ?_
          rw [add_t e]
          exact ⟨by omega, by rw [show κ.t - 1 - js.length = κ.t - (js.length + 1) by omega]; exact McOk.cons _ hmk hnx⟩
        have hb : ∀ p, vdo w js (some κ) p < Bx := vd_lt hw js κ hT
        have hA : (Bool.rec (Nat.land (RR js (.node u r q n b0 b1) nx) mk) (Nat.shiftRight (RR js (.node u r q n b0 b1) nx) sh) x.2 : Nat) =
            Vs fun p => if x.2 = true then (if p + 675 < PP then vd w js κ (p + 675) else 0)
              else if Nat.ble ((iv (p % 675)).s + p / 675) (κ.t - (js.length + 1)) = true then vd w js κ p else 0 := by
          rw [main]
          obtain ⟨f, c⟩ := x
          cases c with
          | true => show Nat.shiftRight _ sh = _; rw [Vs_shift hb]; rfl
          | false => show Nat.land _ mk = _; rw [hmk, Vs_mask hb fun p => Nat.ble ((iv (p % 675)).s + p / 675) (κ.t - (js.length + 1))]; rfl
        have hC : (Fl.rec (motive := fun _ => Nat) 0 (Nat.add (RR js r (.cons mk nx)) (RR js q (.cons mk nx)))
            (Nat.add (RR js (Bool.rec b1 b0 x.2) (.cons mk nx)) (RR js q (.cons mk nx))) (RR js n (.cons mk nx)) x.1 : Nat) =
            Vs fun p => hitS x.1 fun k => vdo w js (κ.add k x.2) p := by
          obtain ⟨f, c⟩ := x
          cases f with
          | n => exact zero.symm
          | o => show RR js r _ + RR js q _ = _; rw [ch hr, ch hq, Vs_add]; rfl
          | g =>
            show RR js _ _ + RR js q _ = _
            cases c with
            | true => rw [ch h0, ch hq, Vs_add]; rfl
            | false => rw [ch h1, ch hq, Vs_add]; rfl
          | h => show RR js n _ = _; rw [ch hn]; rfl
        refine Eq.trans (RR_cons x js u r q n b0 b1 mk nx) ?_
        rw [hA, hC]
        have hsum : Vs (vdo w (x :: js) (some κ)) + Vs (fun p => hitS x.1 fun k => vdo w js (κ.add k x.2) p) =
            Vs fun p => if x.2 = true then (if p + 675 < PP then vd w js κ (p + 675) else 0)
              else if Nat.ble ((iv (p % 675)).s + p / 675) (κ.t - (js.length + 1)) = true then vd w js κ p else 0 := by
          rw [Vs_add]; exact Vs_congr fun p hp => vd_rec hw κ hκ hT hT' x js hl p hp
        rw [← hsum]
        exact Nat.add_sub_cancel _ _

end Chess.R5.T.Ex
