import ChessBound.R5File
/-!
# Vectors of packed numbers, rounding, and one step of the evaluation

A vector is a balanced binary tree of pairs. `leafV` computes the entry of one pawn state from the vector behind the file.
-/

namespace Chess.R5
open Count

/-! ## Trees -/

def P (α : Type) : Nat → Type
  | 0 => α
  | n + 1 => P α n × P α n

/-- Entry `i`; the lowest bit of `i` decides at the root. -/
def P.get {α : Type} : {n : Nat} → P α n → Nat → α
  | 0, a, _ => a
  | _ + 1, p, i => if i % 2 = 0 then P.get p.1 (i / 2) else P.get p.2 (i / 2)

def P.map {α β : Type} (f : α → β) : {n : Nat} → P α n → P β n
  | 0, a => f a
  | _ + 1, p => (P.map f p.1, P.map f p.2)

theorem P.get_map {α β : Type} (f : α → β) {n : Nat} (p : P α n) (i : Nat) :
    (P.map f p).get i = f (p.get i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [P.map, P.get]
    split
    · exact ih _ _
    · exact ih _ _

/-! ## Rounding -/

/-- One in each of the digits below `n`. -/
def rep (n : Nat) : Nat := S (List.range n) fun j => 1 * (2 ^ W) ^ j

theorem rep_dg (n c : Nat) (hc : c < 2 ^ W) : Dg W (Nat.mul (rep n) c) fun i => if i < n then c else 0 := by
  have h1 : Dg W (rep n) fun i => if i < n then 1 else 0 := by
    have := Dg.of_sum (β := W) (n := n) (fun i => if i < n then 1 else 0)
      (fun i => by have := two_le_pow W_pos; split <;> omega) (fun i hi => ite_eq_right (by omega))
    have e : rep n = S (List.range n) fun j => (if j < n then 1 else 0) * (2 ^ W) ^ j := by
      unfold rep; apply S_congr; intro j hj; rw [ite_eq_left (List.mem_range.1 hj)]
    rw [e]; exact this
  refine (h1.mul W_pos c fun i => ?_).congr fun i => ?_
  · split
    · rwa [Nat.one_mul]
    · rw [Nat.zero_mul]; exact Nat.two_pow_pos _
  · split
    · rw [Nat.one_mul]
    · rw [Nat.zero_mul]

/-- Division by `2 ^ s`, rounded up in the rows below `r`. -/
def rnd (s rp x : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add x (Nat.mul rp (2 ^ s - 1))) s) (Nat.mul (rep Ln) (2 ^ (W - s) - 1))

theorem rnd_bd {r s x A p : Nat} {g : Nat → Nat} (hs : s ≤ W) (hx : Bd r x g A)
    (h : A + 2 ^ s ≤ 2 ^ W) (hp : A + 2 ^ s ≤ 2 ^ s * (p + 1)) :
    ∃ g', Bd r (rnd s (rep (8 * r)) x) g' p ∧ ∀ i, g i ≤ 2 ^ s * g' i := by
  have hs0 := Nat.two_pow_pos s
  have hr := hx.hr
  have h1 := rep_dg (8 * r) (2 ^ s - 1) (by omega)
  have h2 := rep_dg Ln (2 ^ (W - s) - 1) (by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le W s)
    have := Nat.two_pow_pos (W - s); omega)
  have h3 := hx.dg.add W_pos h1 fun i => by
    have := hx.le i
    split <;> omega
  refine ⟨_, ⟨h3.sdiv hs h2, fun i => ?_, fun i hi => ?_, hr⟩, fun i => ?_⟩
  · split
    · have hle := hx.le i
      apply Nat.le_of_lt_succ
      apply Nat.div_lt_of_lt_mul
      refine Nat.lt_of_lt_of_le ?_ hp
      split <;> omega
    · exact Nat.zero_le _
  · rw [hx.z i hi, ite_eq_right (by omega : ¬ i < 8 * r)]
    simp
  · by_cases hi : i < 8 * r
    · rw [ite_eq_left (by omega : i < Ln), ite_eq_left hi]
      have := Nat.div_add_mod (g i + (2 ^ s - 1)) (2 ^ s)
      have := Nat.mod_lt (g i + (2 ^ s - 1)) hs0
      omega
    · rw [hx.z i (by omega)]; exact Nat.zero_le _

/-! ## Sums of vector entries -/

/-- One summand: factor and position. -/
def tm {n : Nat} (V : P Nat n) (y : Nat × Nat) : Nat :=
  if y.1 = 1 then V.get y.2 else Nat.mul y.1 (V.get y.2)

def sm {n : Nat} (V : P Nat n) : List (Nat × Nat) → Nat
  | [] => 0
  | y :: l => l.foldl (fun s y => Nat.add s (tm V y)) (tm V y)

theorem sm_eq {n : Nat} (V : P Nat n) (l : List (Nat × Nat)) :
    sm V l = S l fun y => y.1 * V.get y.2 := by
  have h1 : ∀ y, tm V y = y.1 * V.get y.2 := by
    intro y; unfold tm; split
    · rename_i h; rw [h, Nat.one_mul]
    · rfl
  have h2 : ∀ (l : List (Nat × Nat)) a, l.foldl (fun s y => Nat.add s (tm V y)) a =
      a + S l fun y => y.1 * V.get y.2 := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons y l ih =>
      intro a
      rw [List.foldl_cons, ih, S_cons, h1]
      show a + _ + _ = _
      omega
  cases l with
  | nil => rfl
  | cons y l => rw [sm, h2, h1, S_cons]

/-- Data of a pawn state: rows used, targets for the numbers of pawns, targets for the files with a white pawn after `j`
others. -/
structure Row where
  r : Nat
  N : List (List (Nat × Nat))
  X : List (List (List (Nat × Nat)))

/-- Digits of a sum. -/
def smG (G : Nat → Nat → Nat) (l : List (Nat × Nat)) (i : Nat) : Nat := S l fun y => y.1 * G y.2 i

theorem Bd.rows {r r' x p : Nat} {g : Nat → Nat} (h : Bd r' x g p) (h1 : r' ≤ r) (h2 : r ≤ 39) :
    Bd r x g p := ⟨h.dg, h.le, fun i hi => h.z i (by omega), h2⟩

theorem sm_bd {n r p c : Nat} (hr : r ≤ 39) (V : P Nat n) (G : Nat → Nat → Nat) (l : List (Nat × Nat))
    (h : ∀ y ∈ l, ∃ r' ≤ r, Bd r' (V.get y.2) (G y.2) p) (hc : S l (fun y => y.1) ≤ c)
    (hb : c * p < 2 ^ W) : Bd r (sm V l) (smG G l) (c * p) := by
  rw [sm_eq]
  refine Bd.mono ?_ (Nat.mul_le_mul_right _ hc)
  have hb := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p hc) hb
  clear hc
  induction l with
  | nil => simp only [S_nil, Nat.zero_mul]; exact (Bd.zero hr 0).digits fun _ => rfl
  | cons y l ih =>
    simp only [S_cons, Nat.add_mul] at hb ⊢
    obtain ⟨r', h1, h2⟩ := h y List.mem_cons_self
    exact (((h2.rows h1 hr).mul y.1 (by omega)).add
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (by omega)) hb).digits fun _ => rfl

end Chess.R5
