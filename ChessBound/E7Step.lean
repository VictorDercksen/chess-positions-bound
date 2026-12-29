import ChessBound.R7Store
import ChessBound.R7Feq
import ChessBound.E7Lump
/-!
# One file of the evaluation, forced pawns also on the file of `M`'s king

`R7Step` for the functions of `E7Lump`, with the same names.
-/

namespace Chess.R7.Ep
open Count R5 R6

/-- Packed form of `ET7`; `A τ j` is the argument of type `τ` in state `j` behind the file. -/
def uIn (M : Nat → Nat) (f : Fr) (A : Nat → Nat → Nat) (s : Nat) : Nat :=
  match f.kg with
  | true => pOut M (uG M f.cs (fun t s => pIn M (match Nat.blt t 7 with | true => uo f (A t) s | false => 0))
      (fun k t s => pIn M (match f.cs.any Cl.sp && Nat.ble (k + t) 5 with | true => uo f (A (xt k t)) s | false => 0)) s)
  | false => uG M f.cs (fun t s => match Nat.blt t 7 with | true => uo f (A t) s | false => 0)
      (fun k t s => match f.cs.any Cl.sp && Nat.ble (k + t) 5 with | true => uo f (A (xt k t)) s | false => 0) s

def uET (M : Nat → Nat) (f : Fr) (A : Nat → Nat → Nat) (j : Nat) : Nat :=
  match f.inn.getD j [] with
  | [] => 0
  | s :: l => l.foldl (fun a s => Nat.add a (uIn M f A s)) (uIn M f A s)

theorem uET_eq (M : Nat → Nat) (f : Fr) (A : Nat → Nat → Nat) (j : Nat) :
    uET M f A j = S (f.inn.getD j []) (uIn M f A) := by
  have : ∀ (l : List Nat) a, l.foldl (fun a s => Nat.add a (uIn M f A s)) a = a + S l (uIn M f A) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons s l ih => intro a; rw [List.foldl_cons, ih, S_cons]; show a + _ + _ = _; omega
  unfold uET
  cases f.inn.getD j [] with
  | nil => rfl
  | cons s l => exact this l _

theorem uIn_bd {M : Nat → Nat} (hM : MaskOK M) {r : Nat} (hr : r ≤ 39) {f : Fr} (hm : f.mx = []) (hc : ∀ c ∈ f.cs, c.ok = true)
    {A : Nat → Nat → Nat} {A' : Nat → Fn} {m : Nat} (hA : ∀ τ < 10, ∀ j, f.so j → Bd r (A τ j) (A' τ j) (2 ^ lenT τ * m))
    (h : (if f.kg then 2 else 1) * grs7 f.cs * m < 2 ^ W) (s : Nat) :
    Bd r (uIn M f A s) (fun i => if f.kg then dOut (gG f.cs (fun t s => dIn (f.o (fun j i => if t < 7 then A' t j i else 0) s))
        (fun k t s => dIn (f.o (fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then A' (xt k t) j i else 0) s)) s) i
      else gG f.cs (fun t => f.o fun j i => if t < 7 then A' t j i else 0)
        (fun k t => f.o fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then A' (xt k t) j i else 0) s i)
      ((if f.kg then 2 else 1) * grs7 f.cs * m) := by
  have hN : ∀ t s, Bd r (match Nat.blt t 7 with | true => uo f (A t) s | false => 0) (f.o (fun j i => if t < 7 then A' t j i else 0) s)
      (2 ^ t * m) := by
    intro t s
    by_cases ht : t < 7
    · rw [show Nat.blt t 7 = true from Nat.ble_eq_true_of_le ht]
      simp only [ht, ite_true]
      refine uo_bd hr f hm (fun j hj => ?_) s
      have := hA t (by omega) j hj
      rwa [show lenT t = t by unfold lenT; exact ite_eq_left ht] at this
    · rw [show Nat.blt t 7 = false from Bool.eq_false_iff.2 fun h => ht (Nat.le_of_ble_eq_true h)]
      simp only [ht, ite_false]
      refine (Bd.zero hr _).digits fun i => ?_
      unfold Fr.o; rw [hm]; split <;> rfl
  have hX : ∀ k t s, Bd r (match f.cs.any Cl.sp && Nat.ble (k + t) 5 with | true => uo f (A (xt k t)) s | false => 0)
      (f.o (fun j i => if f.cs.any Cl.sp = true ∧ k + t ≤ 5 then A' (xt k t) j i else 0) s) (2 ^ (k + t + 1) * m) := by
    intro k t s
    by_cases ht : f.cs.any Cl.sp = true ∧ k + t ≤ 5
    · rw [show (f.cs.any Cl.sp && Nat.ble (k + t) 5) = true by rw [ht.1, Nat.ble_eq_true_of_le ht.2]; rfl]
      simp only [ht, and_self, ite_true]
      refine uo_bd hr f hm (fun j hj => ?_) s
      have := hA _ (xt_lt ht.2) j hj
      rwa [lenT_xt ht.2] at this
    · rw [show (f.cs.any Cl.sp && Nat.ble (k + t) 5) = false from Bool.eq_false_iff.2 fun h => ht (by
        rw [Bool.and_eq_true] at h; exact ⟨h.1, Nat.le_of_ble_eq_true h.2⟩)]
      simp only [ht, ite_false]
      refine (Bd.zero hr _).digits fun i => ?_
      unfold Fr.o; rw [hm]; split <;> rfl
  unfold uIn
  cases hk : f.kg with
  | false =>
    simp only [hk, Bool.false_eq_true, ite_false, Nat.one_mul] at h ⊢
    exact uG_bd hM hr f.cs hc _ _ _ _ m hN hX h s
  | true =>
    simp only [hk, ite_true] at h ⊢
    have e : 2 * grs7 f.cs * m = grs7 f.cs * m + grs7 f.cs * m := by rw [Nat.mul_assoc, Nat.two_mul]
    rw [e] at h ⊢
    exact pOut_bd hM (uG_bd hM hr f.cs hc _ _ _ _ m (fun t s => pIn_bd hM (hN t s)) (fun k t s => pIn_bd hM (hX k t s)) (by omega) s) h

theorem uET_bd {M : Nat → Nat} (hM : MaskOK M) {r : Nat} (hr : r ≤ 39) {f : Fr} (hm : f.mx = []) (hc : ∀ c ∈ f.cs, c.ok = true)
    {A : Nat → Nat → Nat} {A' : Nat → Fn} {m : Nat} (hA : ∀ τ < 10, ∀ j, f.so j → Bd r (A τ j) (A' τ j) (2 ^ lenT τ * m))
    (h : f.gr * m < 2 ^ W) (j : Nat) : Bd r (uET M f A j) (ET7 f A' j) (f.gr * m) := by
  obtain ⟨g1, g2⟩ := f.gr_ge j
  rw [uET_eq]
  refine Bd.mono ?_ (Nat.mul_le_mul_right m g1)
  have h0 : (if f.kg then 2 else 1) * grs7 f.cs * m < 2 ^ W := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ g2) h
  have h1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m g1) h
  have key := uIn_bd hM hr hm hc hA h0
  unfold ET7
  generalize f.inn.getD j [] = l at h1
  clear g1 g2
  induction l with
  | nil => simp only [S_nil, List.length_nil, Nat.zero_mul]; exact (Bd.zero hr 0).digits fun _ => rfl
  | cons s l ih =>
    simp only [S_cons, List.length_cons, Nat.succ_mul, Nat.add_mul] at h1 ⊢
    rw [Nat.add_comm (l.length * _ * m)] at h1 ⊢
    exact (key s).add (ih (by omega)) h1

/-- Entry of the function with the data `R` in state `j`. -/
def leaf7 (M : Nat → Nat) (sb s : Nat) (f : Fr) (V : Nat → Nat → Nat) (R : List (List (Nat × Nat))) (j : Nat) : Nat :=
  rnd7 s (uET M f (arg7 sb V R) j)

/-- Conditions on a file: well formed, states behind it in `L'`, growth at most `2 ^ (s + δ)`. -/
def frB (f : Fr) (s δ : Nat) (L' : List Nat) : Bool :=
  f.mx.isEmpty && okF f && f.cs.all Cl.ok && f.out.all (fun o => match o with | some j => L'.contains j | none => true) && Nat.ble (f.gr + 1) (2 ^ (s + δ)) &&
    Nat.ble (s + δ) 70

theorem leaf7_ok {M : Nat → Nat} (hM : MaskOK M) {f : Fr} {s δ sb m' : Nat} {L' : List Nat} (hf : frB f s δ L' = true) (hsb : sb ≤ 40)
    {V : Nat → Nat → Nat} {G : Nat → Fn} {R : List (List (Nat × Nat))} (hR : szB7 sb m' R = true)
    (hV : ∀ t < m', ∀ j ∈ L', Bd 28 (V j t) (G t j) (2 ^ Pb7)) (j : Nat) :
    ∃ g, Bd 28 (leaf7 M sb s f V R j) g (2 ^ (Pb7 + δ)) ∧
      ∀ i, ET7 f (fun τ j => smG (fun t => G t j) (R.getD τ [])) j i ≤ 2 ^ (sb + s) * g i := by
  simp only [frB, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨h0, _⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hf
  have hm : f.mx = [] := List.isEmpty_iff.1 h0
  have h4 := Nat.le_of_ble_eq_true h4
  have h5 := Nat.le_of_ble_eq_true h5
  have hst : ∀ j, f.so j → j ∈ L' := by
    intro j ⟨s, hs⟩
    rw [List.getD_eq_getElem?_getD] at hs
    cases h : f.out[s]? with
    | none => rw [h] at hs; cases hs
    | some o =>
      rw [h] at hs
      have := h3 _ (List.mem_of_getElem? h)
      rw [show o = some j from hs] at this
      exact List.contains_iff_mem.1 this
  classical
  have hA : ∃ A : Nat → Fn, ∀ τ < 10, ∀ j, f.so j → Bd 28 (arg7 sb V R τ j) (A τ j) (2 ^ lenT τ * 2 ^ Pb7) ∧
      ∀ i, smG (fun t => G t j) (R.getD τ []) i ≤ 2 ^ sb * A τ j i := by
    have key := fun τ (h : τ < 10) j (hj : f.so j) => arg7_ok hsb hR (fun t ht => hV t ht j (hst j hj)) h
    refine ⟨fun τ j => if h : τ < 10 ∧ f.so j then (key τ h.1 j h.2).choose else fun _ => 0, fun τ h j hj => ?_⟩
    simp only [h, hj, and_self, dite_true]
    exact (key τ h j hj).choose_spec
  obtain ⟨A, hA⟩ := hA
  have hE : ∀ i, ET7 f (fun τ j => smG (fun t => G t j) (R.getD τ [])) j i ≤ 2 ^ sb * ET7 f A j i := by
    intro i
    rw [← ET7_smul]
    exact ET7_mono _ (fun τ hτ j hj i => (hA τ (by rcases hτ with h | ⟨_, h, _⟩ <;> omega) j (f.so_of hm hj)).2 i) j i
  have hW : (2 : Nat) ^ W = 2 ^ 70 * 2 ^ Pb7 * 2 := by
    rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; unfold W Pb7; rfl
  have hs70 : (2 : Nat) ^ (s + δ) ≤ 2 ^ 70 := Nat.pow_le_pow_right (by decide) h5
  have hsd : (2 : Nat) ^ s ≤ 2 ^ 70 := Nat.pow_le_pow_right (by decide) (by omega)
  have hP : 1 ≤ 2 ^ Pb7 := Nat.two_pow_pos _
  have h70 : 2 ^ 70 ≤ 2 ^ 70 * 2 ^ Pb7 := Nat.le_mul_of_pos_right _ hP
  have h6 : f.gr * 2 ^ Pb7 ≤ 2 ^ (s + δ) * 2 ^ Pb7 := Nat.mul_le_mul_right _ (by omega)
  have h7 : 2 ^ (s + δ) * 2 ^ Pb7 ≤ 2 ^ 70 * 2 ^ Pb7 := Nat.mul_le_mul_right _ hs70
  have h10 : 2 ^ (s + δ) * 2 ^ Pb7 = 2 ^ s * 2 ^ (Pb7 + δ) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hb := uET_bd hM (by decide : 28 ≤ 39) hm h2 (fun τ h j hj => (hA τ h j hj).1) (by omega) j
  obtain ⟨g, h8, h9⟩ := rnd_bd (s := s) (p := 2 ^ (Pb7 + δ)) (by unfold W; omega) hb (by omega) (by
    rw [Nat.mul_add, Nat.mul_one]; omega)
  refine ⟨g, h8, fun i => Nat.le_trans (hE i) ?_⟩
  rw [Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h9 i)

/-- One step. `rows t` are the data of function `t` before the file, `V'` its values. -/
theorem VecS.ET {M : Nat → Nat} (hM : MaskOK M) {sb s δ m m' e : Nat} {L L' : List Nat} {H : Nat → Fn}
    {f : Fr} {rows : Nat → List (List (Nat × Nat))} {V V' : Nat → Nat → Nat}
    (hR : ∀ t < m, szB7 sb m' (rows t) = true) (hsb : Nat.ble sb 40 = true) (hf : frB f s δ L' = true) (hV : VecS m' L' V H e)
    (hV' : ∀ t < m, ∀ j ∈ L, V' j t = leaf7 M sb s f V (rows t) j) :
    VecP (Pb7 + δ) m L V' (fun t j i => ET7 f (fun τ j i => S ((rows t).getD τ []) fun z => z.1 * H z.2 j i) j i) (e * 2 ^ (sb + s)) := by
  obtain ⟨G, hG⟩ := hV
  have hsb := Nat.le_of_ble_eq_true hsb
  have key : ∀ t < m, ∀ j ∈ L, ∃ g, Bd 28 (V' j t) g (2 ^ (Pb7 + δ)) ∧
      ∀ i, ET7 f (fun τ j i => S ((rows t).getD τ []) fun z => z.1 * H z.2 j i) j i ≤ e * 2 ^ (sb + s) * g i := by
    intro t ht j hj
    obtain ⟨g, g1, g2⟩ := leaf7_ok hM hf hsb (hR t ht) (fun t ht j hj => (hG t ht j hj).1) j
    refine ⟨g, by rw [hV' t ht j hj]; exact g1, fun i => ?_⟩
    rw [Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left e (g2 i))
    rw [← ET7_smul]
    have hst : ∀ j, f.st j → j ∈ L' := by
      intro j hj
      simp only [frB, Bool.and_eq_true, List.all_eq_true] at hf
      obtain ⟨s, hs⟩ := f.so_of (List.isEmpty_iff.1 hf.1.1.1.1.1) hj
      rw [List.getD_eq_getElem?_getD] at hs
      cases h : f.out[s]? with
      | none => rw [h] at hs; cases hs
      | some o =>
        rw [h] at hs
        have := hf.1.1.2 _ (List.mem_of_getElem? h)
        rw [show o = some j from hs] at this
        exact List.contains_iff_mem.1 this
    refine ET7_mono _ (fun τ hτ j hj i => ?_) j i
    unfold smG
    rw [← S_mul_left]
    refine S_mono fun y hy => ?_
    have h7 := List.all_eq_true.1 (hR t ht) τ (List.mem_range.2 (by rcases hτ with h | ⟨_, h, _⟩ <;> omega))
    rw [Bool.and_eq_true, List.all_eq_true] at h7
    have h8 := Nat.le_of_ble_eq_true (h7.2 y hy)
    calc y.1 * H y.2 j i ≤ y.1 * (e * G y.2 j i) := Nat.mul_le_mul_left _ ((hG y.2 h8 j (hst j hj)).2 i)
      _ = e * (y.1 * G y.2 j i) := by ac_rfl
  classical
  refine ⟨fun t j => if h : t < m ∧ j ∈ L then (key t h.1 j h.2).choose else fun _ => 0, fun t ht j hj => ?_⟩
  simp only [ht, hj, and_self, dite_true]
  exact (key t ht j hj).choose_spec

theorem HC7_succ (B : Mch) (top : Nat → Nat → Nat) (fl : Nat → Fr) (k t j i : Nat) :
    HC7 B top fl (k + 1) t j i = ET7 (fl (7 - k)).base (fun τ j i => S (B (7 - k) t τ) fun z =>
      z.1 * mixF (fl (7 - k)).mx (HC7 B top fl k z.2) j i) j i := by
  show ET7 _ _ j i = _
  rw [ET7_mix]
  show ET7 (fl (7 - k)).base _ j i = _
  congr 1
  funext τ j i
  rw [← S_mixF]
  apply S_congr; intro z _
  have := S_mixF (List.replicate z.1 ()) (fl (7 - k)).mx (fun _ => HC7 B top fl k z.2) j i
  simp only [S_replicate] at this
  exact this.symm

/-- One file; `V` are the values of the combinations. -/
theorem VecS.step {M : Nat → Nat} (hM : MaskOK M) {sb s δ k m m' e : Nat} {L L' : List Nat} {B : Mch} {top : Nat → Nat → Nat}
    {fl : Nat → Fr} {rows : Nat → List (List (Nat × Nat))} {V V' : Nat → Nat → Nat}
    (hB : ∀ t < m, B (7 - k) t = fun τ => (rows t).getD τ []) (hR : ∀ t < m, szB7 sb m' (rows t) = true) (hsb : Nat.ble sb 40 = true)
    (hf : frB (fl (7 - k)).base s δ L' = true) (hV : VecS m' L' V (fun t => mixF (fl (7 - k)).mx (HC7 B top fl k t)) e)
    (hV' : ∀ t < m, ∀ j ∈ L, V' j t = leaf7 M sb s (fl (7 - k)).base V (rows t) j) :
    VecP (Pb7 + δ) m L V' (HC7 B top fl (k + 1)) (e * 2 ^ (sb + s)) := by
  obtain ⟨G, hG⟩ := VecS.ET hM hR hsb hf hV hV'
  refine ⟨G, fun t ht j hj => ⟨(hG t ht j hj).1, fun i => ?_⟩⟩
  rw [HC7_succ, hB t ht]
  exact (hG t ht j hj).2 i

end Chess.R7.Ep
