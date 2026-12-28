import ChessBound.R7Fast
import ChessBound.R7Geo
/-!
# One step for the lines of the king, and the values at the end
-/

namespace Chess.R7
open Count R5 R6

/-- What the kernel has checked for the table of file `d`. -/
structure T7 {n n' : Nat} (B : Mch) (sb d m m' : Nat) (rows : P BR n) (StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n)
    (Z : ZT n) : Prop where
  A : AOK sb rows StA
  Z : ZOK Z
  B : ∀ t, B d t = fun τ => (rows.get t).2.getD τ []
  R : ∀ t < m, szB7 sb m' (rows.get t).2 = true
  s : Nat.ble sb 40 = true

/-- The values of the states of one tree. -/
abbrev V8 {n : Nat} (Q : P (P Nat 3) n) (j t : Nat) : Nat := (Q.get t).get j

/-- The vector before a file, all states in one tree. -/
abbrev nxt {n n' : Nat} (StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n) (Z : ZT n) (G : P (P Nat 4) 3 → P Nat 3)
    (Q : P (P Nat 3) n') : P (P Nat 3) n :=
  Z G (StA (fun y => y.1.1.1) Q) (StA (fun y => y.2.1.1) Q) (StA (fun y => y.1.2.1) Q) (StA (fun y => y.2.2.1) Q)
    (StA (fun y => y.1.1.2) Q) (StA (fun y => y.2.1.2) Q) (StA (fun y => y.1.2.2) Q) (StA (fun y => y.2.2.2) Q)

def lsB (L : List Nat) (Lo : List (Option Nat)) (L' : List Nat) : Bool :=
  (L.all fun j => Nat.blt j 8 && decide (Lo.getD j none = some j)) && L'.all fun j => Nat.blt j 8

theorem T7.step {n n' : Nat} {B : Mch} {sb m m' : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n}
    {Z : ZT n} (k : Nat) (hT : T7 B sb (7 - k) m m' rows StA Z) {top : Nat → Nat → Nat} {fl : Nat → Fr} {f : Fr} (hfl : fl (7 - k) = f)
    {L L' : List Nat} {Lo : List (Option Nat)} {s e : Nat} {G : P (P Nat 4) 3 → P Nat 3} {Q : P (P Nat 3) n'}
    (hV : VecS m' L' (V8 Q) (HC7 B top fl k) e) (hG : GOK f s 3 3 (fun j => j) Lo G) (hf : frB f s L' = true)
    (hL : lsB L Lo L' = true) : VecS m L (V8 (nxt StA Z G Q)) (HC7 B top fl (k + 1)) (e * 2 ^ (sb + s)) := by
  subst hfl
  rw [lsB, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hL
  have hst : ∀ j, (fl (7 - k)).st j → j < 8 := by
    intro j ⟨s, hs⟩
    simp only [frB, Bool.and_eq_true, List.all_eq_true] at hf
    rw [List.getD_eq_getElem?_getD] at hs
    cases h : (fl (7 - k)).out[s]? with
    | none => rw [h] at hs; cases hs
    | some o =>
      rw [h] at hs
      have := hf.1.1.2 _ (List.mem_of_getElem? h)
      rw [show o = some j from hs] at this
      exact Nat.le_of_ble_eq_true (hL.2 j (List.contains_iff_mem.1 this))
  refine VecS.step (rows := fun t => (rows.get t).2) MM_ok (fun t _ => hT.B t) hT.R hT.s hf hV fun t _ j hj => ?_
  have h := hL.1 j hj
  rw [Bool.and_eq_true] at h
  have hj8 := Nat.le_of_ble_eq_true h.1
  refine blk hT.A hT.Z hG (fun j hj t => ?_) hst t j j hj8 (of_decide_eq_true h.2)
  have := hst j hj
  show (Q.get t).get j = _
  match j, this with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl

/-- Replaces a vector by an equal one (comparison of the entry `0` only: the other states are not used). -/
def eq0 : {n : Nat} → P (P Nat 3) n → P (P Nat 3) n → Bool
  | 0, a, b => Nat.beq a.1.1.1 b.1.1.1
  | _ + 1, a, b => match eq0 a.1 b.1 with | true => eq0 a.2 b.2 | false => false

theorem eq0_get {n : Nat} {a b : P (P Nat 3) n} (h : eq0 a b = true) (t : Nat) : V8 a 0 t = V8 b 0 t := by
  induction n generalizing t with
  | zero => exact Nat.eq_of_beq_eq_true h
  | succ n ih =>
    have h1 : eq0 a.1 b.1 = true ∧ eq0 a.2 b.2 = true := by
      unfold eq0 at h
      cases h2 : eq0 a.1 b.1 with
      | false => rw [h2] at h; cases h
      | true => rw [h2] at h; exact ⟨rfl, h⟩
    simp only [V8, P.get]
    split
    · exact ih h1.1 _
    · exact ih h1.2 _

theorem VecS.eq0 {n m : Nat} {Q Q' : P (P Nat 3) n} {H : Nat → Fn} {e e' : Nat} (h : VecS m [0] (V8 Q) H e) (hq : eq0 Q Q' = true)
    (he : Nat.beq e e' = true) : VecS m [0] (V8 Q') H e' := by
  rw [← Nat.eq_of_beq_eq_true he]
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun t ht j hj => ?_⟩
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  rw [← eq0_get hq t]
  exact hG t ht 0 hj

/-! ## Values at the end -/

/-- Values at the end from a table: `n` officers, any lines. -/
def topG {n : Nat} (T : P (P Nat 5) n) (t i : Nat) : Nat := if i < 224 then (T.get t).get (i / 8) else 0

def topB7 (v : P Nat 5) (V : Nat) : Bool :=
  ((List.range 28).all fun n => Nat.ble (v.get n) (2 ^ Pb7)) &&
    Nat.beq V (S (List.range 28) fun n => v.get n * rep 8 * (2 ^ W) ^ (8 * n))

theorem VecS.top {n m : Nat} {B : Mch} {fl : Nat → Fr} {T : P (P Nat 5) n} {Q : P (P Nat 3) n}
    (h : ∀ t < m, topB7 (T.get t) (Q.get t).1.1.1 = true) : VecS m [0] (V8 Q) (HC7 B (topG T) fl 0) 1 := by
  refine ⟨fun t _ i => topG T t i, fun t ht j hj => ?_⟩
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  have h : (((List.range 28).all fun n => Nat.ble ((T.get t).get n) (2 ^ Pb7)) &&
    Nat.beq (Q.get t).1.1.1 (S (List.range 28) fun n => (T.get t).get n * rep 8 * (2 ^ W) ^ (8 * n))) = true := h t ht
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 : ∀ i, topG T t i ≤ 2 ^ Pb7 := by
    intro i; unfold topG; split
    · exact Nat.le_of_ble_eq_true (h.1 _ (List.mem_range.2 (by omega)))
    · exact Nat.zero_le _
  refine ⟨⟨?_, h1, fun i hi => ite_eq_right (by omega), by decide⟩, fun i => by rw [Nat.one_mul]; exact Nat.le_refl _⟩
  have e : V8 Q 0 t = S (List.range 224) fun i => topG T t i * (2 ^ W) ^ i := by
    show (Q.get t).1.1.1 = _
    rw [Nat.eq_of_beq_eq_true h.2, show 224 = 8 * 28 from rfl, S_blocks]
    apply S_congr; intro n hn
    have hn := List.mem_range.1 hn
    unfold rep
    rw [Nat.mul_right_comm, ← S_mul_left]
    apply S_congr; intro i hi
    have hi := List.mem_range.1 hi
    unfold topG
    rw [ite_eq_left (by omega), show (8 * n + i) / 8 = n by omega, Nat.pow_add, Nat.one_mul]
    ac_rfl
  rw [e]
  refine Dg.of_sum _ (fun i => Nat.lt_of_le_of_lt (h1 i) (Nat.pow_lt_pow_right (by decide) (by unfold Pb7 W; decide))) (fun i hi => ite_eq_right (by omega))

end Chess.R7
