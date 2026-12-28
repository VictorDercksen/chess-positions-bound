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

def lsB (L : List Nat) (Lo : List (Option Nat)) : Bool :=
  L.all fun j => Nat.blt j 8 && decide (Lo.getD j none = some j)

theorem T7.step {n n' : Nat} {B : Mch} {sb m m' : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n}
    {Z : ZT n} (k : Nat) (hT : T7 B sb (7 - k) m m' rows StA Z) {top : Nat → Nat → Nat} {fl : Nat → Fr} {f : Fr} (hfl : fl (7 - k) = f)
    {L L' : List Nat} {Lo : List (Option Nat)} {s e : Nat} {G : P (P Nat 4) 3 → P Nat 3} {Q : P (P Nat 3) n'}
    (hV : VecS m' L' (V8 Q) (HC7 B top fl k) e) (hG : GOK f s 3 3 (fun j => j) Lo G) (hf : frB f s 0 L' = true)
    (hL : lsB L Lo = true) (hB : blB f [0, 1, 2, 3, 4, 5, 6, 7] Lo (fun j => j) [0, 1, 2, 3, 4, 5, 6, 7] = true) :
    VecS m L (V8 (nxt StA Z G Q)) (HC7 B top fl (k + 1)) (e * 2 ^ (sb + s)) := by
  subst hfl
  rw [lsB, List.all_eq_true] at hL
  have hm : (fl (7 - k)).mx = [] := by
    simp only [frB, Bool.and_eq_true] at hf; exact List.isEmpty_iff.1 hf.1.1.1.1.1
  have hb : (fl (7 - k)).base = fl (7 - k) := by
    unfold Fr.base; rw [← hm]
  refine VecS.step (δ := 0) (rows := fun t => (rows.get t).2) MM_ok (fun t _ => hT.B t) hT.R hT.s (by rw [hb]; exact hf) (by rw [hm]; exact hV)
    fun t _ j hj => ?_
  have h := hL j hj
  rw [Bool.and_eq_true] at h
  rw [hb]
  exact blk hT.A hT.Z hG (fun t => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hB t j j (Nat.le_of_ble_eq_true h.1) (of_decide_eq_true h.2)

/-! ## Many states: blocks of eight -/

/-- A tree of zeros. -/
def zP : (n : Nat) → P (P Nat 3) n
  | 0 => mk8 0 0 0 0 0 0 0 0
  | n + 1 => (zP n, zP n)

/-- The values of the states in blocks of eight. -/
def VB {n : Nat} (Qs : List (P (P Nat 3) n)) (j t : Nat) : Nat := ((Qs.getD (j / 8) (zP n)).get t).get (j % 8)

def lbB (b : Nat) (L : List Nat) (Lo : List (Option Nat)) : Bool :=
  L.all fun j => Nat.beq (j / 8) b && decide (Lo.getD (j % 8) none = some j)

/-- One block of a file; `V` are the values of the combinations behind the file. -/
theorem T7.blk {n n' : Nat} {B : Mch} {sb m m' : Nat} {rows : P BR n} {StA : (P Nat 3 → Nat) → P (P Nat 3) n' → P (P Nat 4) n}
    {Z : ZT n} (k : Nat) (hT : T7 B sb (7 - k) m m' rows StA Z) {top : Nat → Nat → Nat} {fl : Nat → Fr} {f : Fr}
    (hfl : (fl (7 - k)).base = f) {mx : List (List (Nat × Nat))} (hmx : (fl (7 - k)).mx = mx)
    {L L' : List Nat} {Lo : List (Option Nat)} {s δ e : Nat} {G : P (P Nat 4) 3 → P Nat 3} {V : Nat → Nat → Nat}
    (hV : VecS m' L' V (fun t => mixF mx (HC7 B top fl k t)) e) {σ : Nat → Nat} (hG : GOK f s 3 3 σ Lo G) (hf : frB f s δ L' = true)
    {g0 g1 g2 g3 g4 g5 g6 g7 : P Nat 3 → Nat} {Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 : P (P Nat 3) n'} {c0 c1 c2 c3 c4 c5 c6 c7 : Nat}
    (hS : ∀ t, V c0 t = g0 (Q0.get t) ∧ V c1 t = g1 (Q1.get t) ∧ V c2 t = g2 (Q2.get t) ∧ V c3 t = g3 (Q3.get t) ∧
      V c4 t = g4 (Q4.get t) ∧ V c5 t = g5 (Q5.get t) ∧ V c6 t = g6 (Q6.get t) ∧ V c7 t = g7 (Q7.get t))
    {T : List Nat} (hB : blB f T Lo σ [c0, c1, c2, c3, c4, c5, c6, c7] = true) {Qs : List (P (P Nat 3) n)} (b : Nat)
    (hQ : Qs.getD b (zP n) = Z G (StA g0 Q0) (StA g1 Q1) (StA g2 Q2) (StA g3 Q3) (StA g4 Q4) (StA g5 Q5) (StA g6 Q6) (StA g7 Q7))
    (hL : lbB b L Lo = true) : VecP (Pb7 + δ) m L (VB Qs) (HC7 B top fl (k + 1)) (e * 2 ^ (sb + s)) := by
  subst hfl hmx
  rw [lbB, List.all_eq_true] at hL
  refine VecS.step (rows := fun t => (rows.get t).2) MM_ok (fun t _ => hT.B t) hT.R hT.s hf hV fun t _ j hj => ?_
  have h := hL j hj
  rw [Bool.and_eq_true] at h
  unfold VB
  rw [Nat.eq_of_beq_eq_true h.1, hQ]
  exact Chess.R7.blk hT.A hT.Z hG hS hB t (j % 8) j (by omega) (of_decide_eq_true h.2)

/-- One block of combinations. -/
theorem mixBlk {n m s e : Nat} {L L' : List Nat} {H : Nat → Fn} {mx : List (List (Nat × Nat))} {Y : YT n} (hY : YOK Y)
    {F : P (P Nat 3) 3 → P Nat 3} {Lo : List (Option Nat)} (hF : XOK s mx Lo F) {Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 : P (P Nat 3) n}
    (hV : VecS m L (VB [Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7]) H e) (hs : Nat.ble s 40 = true) (hne : mx.isEmpty = false)
    (hm : (L'.all fun j => Nat.ble (S (mx.getD j []) fun y => y.1) (2 ^ s) && (mx.getD j []).all fun y => L.contains y.2) = true)
    {Qs : List (P (P Nat 3) n)} (b : Nat) (hQ : Qs.getD b (zP n) = Y F Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7) (hl : (L.all fun j => Nat.blt j 64) = true)
    (hL : lbB b L' Lo = true) : VecS m L' (VB Qs) (fun t => mixF mx (H t)) (e * 2 ^ s) := by
  rw [lbB, List.all_eq_true] at hL
  refine VecS.mix hs hV (fun h => by rw [h] at hne; cases hne) hm fun t _ j hj => ?_
  have h := hL j hj
  rw [Bool.and_eq_true] at h
  have hl' := List.all_eq_true.1 hm j hj
  rw [Bool.and_eq_true] at hl'
  unfold VB
  rw [Nat.eq_of_beq_eq_true h.1, hQ, hY, zip8_get, hF _ (j % 8) (by omega) j (of_decide_eq_true h.2)]
  congr 1
  rw [sm7_eq, sm7_eq]
  apply S_congr; intro y hy
  have h1 := List.contains_iff_mem.1 (List.all_eq_true.1 hl'.2 y hy)
  have h2 : y.2 / 8 < 8 := by
    have := Nat.le_of_ble_eq_true (List.all_eq_true.1 hl y.2 h1); omega
  congr 2
  generalize y.2 / 8 = q at h2 ⊢
  match q, h2 with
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

theorem VecS.congrB {p m : Nat} {L : List Nat} {V : Nat → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl fl' : Nat → Fr} {k e : Nat}
    (h : VecP p m L V (HC7 B top fl k) e) (hf : ((List.range k).all fun d => decide (fl (7 - d) = fl' (7 - d))) = true) :
    VecP p m L V (HC7 B top fl' k) e := by
  rwa [← HC7_congr B top fl fl' k fun d hd => of_decide_eq_true (List.all_eq_true.1 hf d (List.mem_range.2 hd))]

/-- Comparison of all entries. -/
def eq8 : {n : Nat} → P (P Nat 3) n → P (P Nat 3) n → Bool
  | 0, a, b => match Nat.beq a.1.1.1 b.1.1.1, Nat.beq a.1.1.2 b.1.1.2, Nat.beq a.1.2.1 b.1.2.1, Nat.beq a.1.2.2 b.1.2.2,
      Nat.beq a.2.1.1 b.2.1.1, Nat.beq a.2.1.2 b.2.1.2, Nat.beq a.2.2.1 b.2.2.1, Nat.beq a.2.2.2 b.2.2.2 with
    | true, true, true, true, true, true, true, true => true
    | _, _, _, _, _, _, _, _ => false
  | _ + 1, a, b => match eq8 a.1 b.1 with | true => eq8 a.2 b.2 | false => false

theorem eq8_eq {n : Nat} {a b : P (P Nat 3) n} (h : eq8 a b = true) : a = b := by
  induction n with
  | zero =>
    unfold eq8 at h
    split at h
    · rename_i h0 h1 h2 h3 h4 h5 h6 h7
      exact Prod.ext (Prod.ext (Prod.ext (Nat.eq_of_beq_eq_true h0) (Nat.eq_of_beq_eq_true h1)) (Prod.ext (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3)))
        (Prod.ext (Prod.ext (Nat.eq_of_beq_eq_true h4) (Nat.eq_of_beq_eq_true h5)) (Prod.ext (Nat.eq_of_beq_eq_true h6) (Nat.eq_of_beq_eq_true h7)))
    · cases h
  | succ n ih =>
    unfold eq8 at h
    cases h2 : eq8 a.1 b.1 with
    | false => rw [h2] at h; cases h
    | true => rw [h2] at h; exact Prod.ext (ih h2) (ih h)

theorem VecS.eq8 {n m : Nat} {L : List Nat} {Q Q' : P (P Nat 3) n} {H : Nat → Fn} {e e' : Nat} (h : VecS m L (V8 Q) H e) (hq : eq8 Q Q' = true)
    (he : Nat.beq e e' = true) : VecS m L (V8 Q') H e' := by
  rw [← Nat.eq_of_beq_eq_true he, ← eq8_eq hq]; exact h

theorem Qs_nil {n : Nat} : ([] : List (P (P Nat 3) n)) = [] := rfl
theorem Qs_cons {n : Nat} {Q Q' : P (P Nat 3) n} {l l' : List (P (P Nat 3) n)} (hq : eq8 Q Q' = true) (h : l = l') : Q :: l = Q' :: l' := by
  rw [eq8_eq hq, h]

/-- No digit of an entry has a bit from `Pb7` on. -/
def lo8 : {n : Nat} → P (P Nat 3) n → Bool
  | 0, a => match loB a.1.1.1, loB a.1.1.2, loB a.1.2.1, loB a.1.2.2, loB a.2.1.1, loB a.2.1.2, loB a.2.2.1, loB a.2.2.2 with
    | true, true, true, true, true, true, true, true => true
    | _, _, _, _, _, _, _, _ => false
  | _ + 1, a => match lo8 a.1 with | true => lo8 a.2 | false => false

theorem lo8_get {n : Nat} {a : P (P Nat 3) n} (h : lo8 a = true) (t j : Nat) (hj : j < 8) : loB ((a.get t).get j) = true := by
  induction n generalizing t with
  | zero =>
    unfold lo8 at h
    split at h
    · rename_i h0 h1 h2 h3 h4 h5 h6 h7
      match j, hj with
      | 0, _ => exact h0 | 1, _ => exact h4 | 2, _ => exact h2 | 3, _ => exact h6 | 4, _ => exact h1 | 5, _ => exact h5 | 6, _ => exact h3
      | 7, _ => exact h7
    · cases h
  | succ n ih =>
    have h1 : lo8 a.1 = true ∧ lo8 a.2 = true := by
      unfold lo8 at h
      cases h2 : lo8 a.1 with
      | false => rw [h2] at h; cases h
      | true => rw [h2] at h; exact ⟨rfl, h⟩
    show loB ((match Nat.beq (Nat.mod t 2) 0 with | true => P.get a.1 (Nat.div t 2) | false => P.get a.2 (Nat.div t 2) : P Nat 3).get j) = true
    split
    · exact ih h1.1 _
    · exact ih h1.2 _

theorem VecP.eqs {p n m : Nat} {L : List Nat} {Qs Qs' : List (P (P Nat 3) n)} {H : Nat → Fn} {e e' : Nat} (h : VecP p m L (VB Qs) H e)
    (hq : Qs = Qs') (hl : Qs'.all lo8 = true) (hL : (L.all fun j => Nat.blt (j / 8) Qs'.length) = true) (he : Nat.beq e e' = true) :
    VecS m L (VB Qs') H e' := by
  rw [← Nat.eq_of_beq_eq_true he]
  subst hq
  refine h.low fun t _ j hj => ?_
  have h1 := Nat.le_of_ble_eq_true (List.all_eq_true.1 hL j hj)
  unfold VB
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  exact lo8_get (List.all_eq_true.1 hl _ (List.getElem_mem h1)) t (j % 8) (by omega)

theorem VecS.eqs {n m : Nat} {L : List Nat} {Qs Qs' : List (P (P Nat 3) n)} {H : Nat → Fn} {e e' : Nat} (h : VecS m L (VB Qs) H e)
    (hq : Qs = Qs') (he : Nat.beq e e' = true) : VecS m L (VB Qs') H e' := by
  rw [← Nat.eq_of_beq_eq_true he, ← hq]; exact h

theorem VecS.pad {n m : Nat} {L : List Nat} {Qs r : List (P (P Nat 3) n)} {H : Nat → Fn} {e : Nat} (h : VecS m L (VB Qs) H e)
    (hl : (L.all fun j => Nat.blt (j / 8) Qs.length) = true) : VecS m L (VB (Qs ++ r)) H e := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun t ht j hj => ?_⟩
  have h1 := Nat.le_of_ble_eq_true (List.all_eq_true.1 hl j hj)
  have : VB (Qs ++ r) j t = VB Qs j t := by
    unfold VB
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  rw [this]
  exact hG t ht j hj

/-- From one tree to blocks. -/
theorem VecS.toB {n m e : Nat} {Q : P (P Nat 3) n} {H : Nat → Fn} (h : VecS m [0] (V8 Q) H e) : VecS m [0] (VB [Q]) H e := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun t ht j hj => ?_⟩
  have hj0 : j = 0 := by simpa using hj
  subst hj0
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
