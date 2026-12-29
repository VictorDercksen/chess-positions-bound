import ChessBound.R7Gen
import ChessBound.R8Iface
/-!
# Own table for two checkers: the form for the runs

`d2E`, `d2I`: constants of the two new machines. The surplus of the shapes that are bad in one color and the old term are evaluated with the smallest machines for
the constants `c7E`, `c7I`; `sY`, `sU` are the factors for that: `d2E ≤ rE n / 2 ^ 20 * c7E`, in the same way for `I`.
-/

namespace Chess.R8
open Count R5 T R6 R7

def d2E : Nat → Nat → Nat → Nat → Nat := d2N 0
def d2I : Nat → Nat → Nat → Nat → Nat := d2N 3
theorem d2N_E {td : Nat} (h : td < 3) : d2N td = d2E := by funext n a b f; unfold d2E d2N; rw [ite_eq_left h, ite_eq_left (by decide)]
theorem d2N_I {td : Nat} (h : 3 ≤ td) : d2N td = d2I := by funext n a b f; unfold d2I d2N; rw [ite_eq_right (by omega), ite_eq_right (by decide)]

theorem tab8E (h : TableS2M 0 3) : Tab2 0 3 gX gXB d2E := fun tm htm td _ htd ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd (Nat.zero_le _) ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7
  rw [d2N_E htd] at this; exact this
theorem tab8I (h : TableS2M 3 6) : Tab2 3 6 gX gXB d2I := fun tm htm td h0 htd ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd h0 ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7
  rw [d2N_I h0] at this; exact this

/-! ## The factors for the smallest machines -/

def cdv (a b : Nat) : Nat := (a + b - 1) / b
/-- Largest ratio of the constants, times `2 ^ 20`. -/
def ratio (d c : Nat → Nat → Nat → Nat → Nat) (n : Nat) : Nat :=
  (List.range 9).foldl (fun m a => (List.range 9).foldl (fun m b => (List.range 9).foldl (fun m f => max m (cdv (d n a b f * 2 ^ 20) (max 1 (c n a b f)))) m) m) 0

open Lean Elab Command Chess.R7.Gen Chess.R5.Gen Chess.R6.Gen in
elab "r8_factors" : command => do
  let nm := fun (s : String) => `Chess.R8 ++ Name.mkSimple s
  let r := fun (d c : Nat → Nat → Nat → Nat → Nat) => (List.range 28).map (ratio d c)
  let rE := r d2E c7E; let rI := r d2I c7I
  addE (nm "rE") (lT natT) (lnE rE)
  addE (nm "rI") (lT natT) (lnE rI)
  let tab := fun (φ : Nat → Nat → Nat → Nat) => (List.range 3).map fun g => (List.range 6).map fun td => (List.range 28).map fun n =>
    cdv (φ g td n * (if td < 3 then rE else rI).getD n 0) (2 ^ 20)
  let l3 := fun (L : List (List (List Nat))) => listE (lT (lT natT)) (L.map llE)
  addE (nm "sY") (lT (lT (lT natT))) (l3 (tab (surL gX gXB)))
  addE (nm "sU") (lT (lT (lT natT))) (l3 (tab (facL gXB)))
  liftCoreM <| compileDecls #[nm "rE", nm "rI", nm "sY", nm "sU"]
r8_factors

/-- Values outside of the lists are zero. -/
theorem getD4_zero {L : List (List (List (List Nat)))}
    (h : (Nat.ble L.length 28 && L.all fun x => Nat.ble x.length 9 && x.all fun y => Nat.ble y.length 9 && y.all fun z => Nat.ble z.length 9) = true) {n a b f : Nat}
    (ho : ¬(n < 28 ∧ a < 9 ∧ b < 9 ∧ f < 9)) : (((L.getD n []).getD a []).getD b []).getD f 0 = 0 := by
  have big : ∀ {α : Type} (l : List α) (d : α) (i : Nat), l.length ≤ i → l.getD i d = d := fun l d i h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
  have mem : ∀ {α : Type} (l : List α) (d : α) (i : Nat), l.getD i d = d ∨ l.getD i d ∈ l := fun l d i => by
    rcases Nat.lt_or_ge i l.length with h | h
    · right; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
    · left; exact big l d i h
  rw [Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := List.all_eq_true.1 h.2
  rcases mem L [] n with e | e
  · rw [e]; simp
  have h2 := h2 _ e
  rw [Bool.and_eq_true] at h2
  have h3 := Nat.le_of_ble_eq_true h2.1
  rcases mem (L.getD n []) [] a with e | e
  · rw [e]; simp
  have h4 := List.all_eq_true.1 h2.2 _ e
  rw [Bool.and_eq_true] at h4
  have h5 := Nat.le_of_ble_eq_true h4.1
  rcases mem ((L.getD n []).getD a []) [] b with e | e
  · rw [e]; simp
  have h6 := Nat.le_of_ble_eq_true (List.all_eq_true.1 h4.2 _ e)
  rcases Nat.lt_or_ge n 28 with a1 | a1
  · rcases Nat.lt_or_ge a 9 with a2 | a2
    · rcases Nat.lt_or_ge b 9 with a3 | a3
      · exact big _ _ _ (by omega)
      · rw [big ((L.getD n []).getD a []) _ _ (by omega)]; rfl
    · rw [big (L.getD n []) _ _ (by omega)]; rfl
  · rw [big L _ _ (by omega)]; rfl

def chkR (r : List Nat) (d c : Nat → Nat → Nat → Nat → Nat) (n : Nat) : Bool := (List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun f =>
  Nat.ble (d n a b f * 2 ^ 20) (r.getD n 0 * c n a b f)

theorem rE_ok : (List.range 28).all (chkR rE d2E c7E) = true := by decide +kernel
theorem rI_ok : (List.range 28).all (chkR rI d2I c7I) = true := by decide +kernel

theorem dXE_len : (Nat.ble dXE.length 28 && dXE.all fun x => Nat.ble x.length 9 && x.all fun y => Nat.ble y.length 9 && y.all fun z => Nat.ble z.length 9) = true := by decide +kernel
theorem dXI_len : (Nat.ble dXI.length 28 && dXI.all fun x => Nat.ble x.length 9 && x.all fun y => Nat.ble y.length 9 && y.all fun z => Nat.ble z.length 9) = true := by decide +kernel

theorem ratio_ok {r : List Nat} {d c : Nat → Nat → Nat → Nat → Nat} (h : (List.range 28).all (chkR r d c) = true)
    (h0 : ∀ n a b f, ¬(n < 28 ∧ a < 9 ∧ b < 9 ∧ f < 9) → d n a b f = 0) (n a b f : Nat) : d n a b f * 2 ^ 20 ≤ r.getD n 0 * c n a b f := by
  by_cases hh : n < 28 ∧ a < 9 ∧ b < 9 ∧ f < 9
  · have h1 := List.all_eq_true.1 h n (List.mem_range.2 hh.1)
    unfold chkR at h1
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h1 a (List.mem_range.2 hh.2.1)) b (List.mem_range.2 hh.2.2.1)) f
      (List.mem_range.2 hh.2.2.2))
  · rw [h0 n a b f hh, Nat.zero_mul]; exact Nat.zero_le _

theorem ratioE : ∀ n a b f, d2E n a b f * 2 ^ 20 ≤ rE.getD n 0 * c7E n a b f :=
  ratio_ok rE_ok fun n a b f h => by unfold d2E d2N; rw [ite_eq_left (by decide)]; exact getD4_zero dXE_len h
theorem ratioI : ∀ n a b f, d2I n a b f * 2 ^ 20 ≤ rI.getD n 0 * c7I n a b f :=
  ratio_ok rI_ok fun n a b f h => by unfold d2I d2N; rw [ite_eq_right (by decide)]; exact getD4_zero dXI_len h

/-- The factors contain the ratios. -/
theorem s_ok : ((List.range 3).all fun g => (List.range 6).all fun td => (List.range 28).all fun n =>
    Nat.ble (surL gX gXB g td n * (if td < 3 then rE else rI).getD n 0) (facL sY g td n * 2 ^ 20) &&
    Nat.ble (facL gXB g td n * (if td < 3 then rE else rI).getD n 0) (facL sU g td n * 2 ^ 20)) = true := by decide +kernel
theorem g_len : (gX.all fun x => x.all fun y => Nat.ble y.length 28) = true ∧ (gXB.all fun x => x.all fun y => Nat.ble y.length 28) = true := by decide +kernel
theorem g_le : ((List.range 3).all fun g => (List.range 6).all fun td => (List.range 28).all fun n => Nat.ble (facL gX g td n) (facL gXB g td n)) = true := by decide +kernel

theorem grp_lt (tm : Nat) : grp6 tm < 3 := by unfold grp6; split; (exact Nat.zero_lt_succ _); (split <;> omega)

theorem gX_le {tm td : Nat} (hd : td < 6) (n : Nat) : facL gX (grp6 tm) td n ≤ facL gXB (grp6 tm) td n := by
  rcases Nat.lt_or_ge n 28 with h | h
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 g_le _ (List.mem_range.2 (grp_lt tm))) td (List.mem_range.2 hd)) n (List.mem_range.2 h))
  · rw [facL_big g_len.1 _ _ _ h]; exact Nat.zero_le _

theorem s_le {tm td : Nat} (hd : td < 6) (n : Nat) :
    surL gX gXB (grp6 tm) td n * (if td < 3 then rE else rI).getD n 0 ≤ facL sY (grp6 tm) td n * 2 ^ 20 ∧
    facL gXB (grp6 tm) td n * (if td < 3 then rE else rI).getD n 0 ≤ facL sU (grp6 tm) td n * 2 ^ 20 := by
  rcases Nat.lt_or_ge n 28 with h | h
  · have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 s_ok _ (List.mem_range.2 (grp_lt tm))) td (List.mem_range.2 hd)) n (List.mem_range.2 h)
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  · rw [surL_big g_len.2 _ _ _ h, facL_big g_len.2 _ _ _ h, Nat.zero_mul]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem mul_ratio {φ φ' r d c : Nat} (h1 : φ * r ≤ φ' * 2 ^ 20) (h2 : d * 2 ^ 20 ≤ r * c) : φ * d ≤ φ' * c := by
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ 20) _ (by decide)
  calc φ * d * 2 ^ 20 = φ * (d * 2 ^ 20) := by ac_rfl
    _ ≤ φ * (r * c) := Nat.mul_le_mul_left _ h2
    _ = φ * r * c := by ac_rfl
    _ ≤ φ' * 2 ^ 20 * c := Nat.mul_le_mul_right _ h1
    _ = φ' * c * 2 ^ 20 := by ac_rfl

/-- The hypotheses of `V3_pair`, `V2_pair` for one pair of types. -/
theorem yE (tm : Nat) {td : Nat} (h : Nat.blt td 3 = true) (n a b f : Nat) : (facL gXB (grp6 tm) td n - facL gX (grp6 tm) td n) * d2E n a b f ≤ facL sY (grp6 tm) td n * c7E n a b f := by
  have ht := Nat.le_of_ble_eq_true h
  have := (s_le (tm := tm) (td := td) (by omega) n).1; rw [ite_eq_left (by omega)] at this
  exact mul_ratio this (ratioE n a b f)
theorem uE (tm : Nat) {td : Nat} (h : Nat.blt td 3 = true) (n a b f : Nat) : facL gXB (grp6 tm) td n * d2E n a b f ≤ facL sU (grp6 tm) td n * c7E n a b f := by
  have ht := Nat.le_of_ble_eq_true h
  have := (s_le (tm := tm) (td := td) (by omega) n).2; rw [ite_eq_left (by omega)] at this
  exact mul_ratio this (ratioE n a b f)
theorem yI (tm : Nat) {td : Nat} (h : (Nat.ble 3 td && Nat.blt td 6) = true) (n a b f : Nat) :
    (facL gXB (grp6 tm) td n - facL gX (grp6 tm) td n) * d2I n a b f ≤ facL sY (grp6 tm) td n * c7I n a b f := by
  rw [Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1; have h2 := Nat.le_of_ble_eq_true h.2
  have := (s_le (tm := tm) (td := td) (by omega) n).1; rw [ite_eq_right (by omega)] at this
  exact mul_ratio this (ratioI n a b f)
theorem uI (tm : Nat) {td : Nat} (h : (Nat.ble 3 td && Nat.blt td 6) = true) (n a b f : Nat) : facL gXB (grp6 tm) td n * d2I n a b f ≤ facL sU (grp6 tm) td n * c7I n a b f := by
  rw [Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1; have h2 := Nat.le_of_ble_eq_true h.2
  have := (s_le (tm := tm) (td := td) (by omega) n).2; rw [ite_eq_right (by omega)] at this
  exact mul_ratio this (ratioI n a b f)

end Chess.R8
