import ChessBound.R5SpecialPat
/-!
# Fast evaluation of the material sums that count prescribed rooks
-/

namespace Chess.Count

set_option exponentiation.threshold 1000
set_option Elab.async false

/-- Table entry: all values `AR u N j`, `j < 144`, packed in base `B1`. -/
def WNR (u N : Nat) : Nat := S (kapLR u) fun x => x.wF N * B1 ^ x.keyR u

/-- Validity of a table of packed values for all `N ≤ n`. -/
def tabOKR (u : Nat) (tab : List Nat) : Prop :=
  ∀ N < tab.length, N < 64 ∧ tab.getD N 0 = WNR u N ∧ S (kapLR u) (fun x => x.wF N) < B1

theorem Ad_eqR {u : Nat} {tab : List Nat} (ht : tabOKR u tab) {N : Nat} (hN : N < tab.length) (j : Nat) :
    Ad tab N j = AR u N j := by
  obtain ⟨h1, h2, h3⟩ := ht N hN
  unfold Ad AR WNR at *
  rw [h2, S_digit _ _ _ _ _ h3]
  apply S_congr; intro x _; rw [Kap.wF_eq h1]

section
variable (tw tb : List Nat)

/-- Both sides. -/
def PP2 (N a b : Nat) : Nat :=
  S (List.range 16) fun k => PU tw N a k * PV tb (N - k) b

theorem PP2_eq (N a b : Nat) (ha : a ≤ 8) (hb : b ≤ 8) : PP2 tw tb N a b =
    S (List.range 144) fun j => S (List.range 144) fun i =>
      (if a + j / 16 ≤ 8 ∧ b + i / 16 ≤ 8 then Ad tw N j * Ad tb (N - j % 16) i else 0) *
        B2 ^ (j % 16 + j / 16 + (i % 16 + i / 16)) := by
  have h2 : ∀ j, S (List.range 144) (fun i =>
      (if a + j / 16 ≤ 8 ∧ b + i / 16 ≤ 8 then Ad tw N j * Ad tb (N - j % 16) i else 0) *
        B2 ^ (j % 16 + j / 16 + (i % 16 + i / 16))) =
      (if a + j / 16 ≤ 8 then Ad tw N j * B2 ^ (j % 16 + j / 16) else 0) *
        PV tb (N - j % 16) b := by
    intro j
    rw [PV_eq _ _ _ hb, ← S_mul_left]
    apply S_congr; intro i _
    by_cases h1 : a + j / 16 ≤ 8 <;> by_cases h2 : b + i / 16 ≤ 8 <;>
      simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false, Nat.zero_mul,
        Nat.mul_zero, Nat.pow_add]
    ac_rfl
  simp only [h2]
  rw [show 144 = 16 * 9 from rfl, S_range_mul, S_comm]
  unfold PP2
  apply S_congr; intro k hk
  rw [List.mem_range] at hk
  rw [PU_eq _ _ _ _ ha, ← S_mul_right]
  apply S_congr; intro e _
  rw [show (16 * e + k) / 16 = e by omega, show (16 * e + k) % 16 = k by omega]

/-- Evaluation of the material sums weighted by the pawn pattern counts `c m`. -/
def matE2 (c : Nat → Nat) (a b x N : Nat) : Nat :=
  S (List.range 48) fun s => PP2 tw tb N a b / B2 ^ s % B2 * HH c a b x s

def pw2 (N a b : Nat) (y : Nat × Nat) : Nat :=
  if a + y.1 / 16 ≤ 8 ∧ b + y.2 / 16 ≤ 8 then Ad tw N y.1 * Ad tb (N - y.1 % 16) y.2 else 0

theorem pw2_lt (N a b : Nat) : S (pairs 144) (pw2 tw tb N a b) < B2 := by
  have h1 : S (pairs 144) (pw2 tw tb N a b) ≤ S (pairs 144) (fun _ => B1 * B1) := by
    apply S_mono; intro y _
    unfold pw2; split
    · exact Nat.mul_le_mul (Nat.le_of_lt (Ad_lt _ _ _)) (Nat.le_of_lt (Ad_lt _ _ _))
    · exact Nat.zero_le _
  refine Nat.lt_of_le_of_lt h1 ?_
  rw [S_pairs, S_const, S_const, List.length_range]
  decide +kernel

theorem matE2_eq1 (c : Nat → Nat) (a b x N : Nat) (ha : a ≤ 8) (hb : b ≤ 8) :
    matE2 tw tb c a b x N = S (pairs 144) (fun y => pw2 tw tb N a b y * HH c a b x (pk y)) := by
  have hPP : PP2 tw tb N a b = S (pairs 144) (fun y => pw2 tw tb N a b y * B2 ^ pk y) := by
    rw [PP2_eq _ _ _ _ _ ha hb, S_pairs]; rfl
  unfold matE2
  rw [S_group (pairs 144) (List.range 48) List.nodup_range pk (pw2 tw tb N a b) (HH c a b x)]
  · apply S_congr; intro s _
    rw [hPP, S_digit _ _ _ _ _ (pw2_lt tw tb N a b)]
  · intro y _
    by_cases h : a + y.1 / 16 ≤ 8 ∧ b + y.2 / 16 ≤ 8
    · left; rw [List.mem_range]; unfold pk; omega
    · right; unfold pw2; rw [ite_eq_right h, Nat.zero_mul]

end

theorem matE2_eq (u : Color → Nat) {tw tb : List Nat} (hw : tabOKR (u .white) tw)
    (hb : tabOKR (u .black) tb) (c : Nat → Nat) (a b x N : Nat) (ha : a ≤ 8)
    (hb8 : b ≤ 8)
    (hN : N < tw.length) (hNb : N < tb.length) :
    S (List.range 9) (fun m => c m * matSumR u a b m x N) = matE2 tw tb c a b x N := by
  rw [matE2_eq1 tw tb c a b x N ha hb8, S_pairs]
  simp only [matSumR, ← S_mul_left, HH]
  generalize List.range 144 = R
  generalize List.range 9 = M
  rw [S_comm]
  apply S_congr; intro j _
  rw [S_comm]
  apply S_congr; intro i _
  apply S_congr; intro m _
  have hj : N - j % 16 < tb.length := by omega
  simp only [pw2, Ad_eqR hw hN, Ad_eqR hb hj]
  exact matE_term a b (j / 16) (i / 16) x (j % 16) (i % 16) m (c m) _ _

/-- Evaluation of `patNR` from a material table and the pawn pattern counts. -/
def patE2 (tw tb : List Nat) (c : Nat → Nat → Nat → Nat) (nf occ kw kb : Nat) : Nat :=
  S (List.range 9) fun a => S (List.range 9) fun b =>
    kingW kw kb (64 - nf - a - b) *
      matE2 tw tb (c a b) a b (occ + kw + kb) (64 - nf - a - b - kw - kb)

theorem patE2_eq (u : Color → Nat) {tw tb : List Nat} (hw : tabOKR (u .white) tw)
    (hb : tabOKR (u .black) tb) (T : Nat) (c : Nat → Nat → Nat → Nat)
    (hc : ∀ a < 9, ∀ b < 9, ∀ m < 9, coefT T a b m = c a b m) (nf occ kw kb : Nat)
    (hN : 64 - nf - kw - kb < tw.length) (hNb : 64 - nf - kw - kb < tb.length) :
    patNR u T nf occ kw kb = patE2 tw tb c nf occ kw kb := by
  unfold patNR patE2
  apply S_congr; intro a ha
  apply S_congr; intro b hb8
  rw [List.mem_range] at ha hb8
  rw [← matE2_eq u hw hb (c a b) a b _ _ (by omega) (by omega) (by omega) (by omega), ← S_mul_left]
  apply S_congr; intro m hm
  rw [List.mem_range] at hm
  rw [hc a ha b hb8 m hm, Nat.mul_left_comm]

/-! ## The material table -/

/-- `WNR` as a nested sum that shares common factors. -/
def WFR (u N : Nat) : Nat :=
  S (List.range 11) fun b => S (if b < 2 then [0] else [0, 1]) fun s => bwF N b s *
    S (List.range 10) fun q => chF (N - b) q *
      S (List.range 11) fun r =>
        if (q - 1) + (r + u - 2) + (b - 2 + s) ≤ 8 then chF (N - b - q) r *
          S (List.range (11 - ((q - 1) + (r + u - 2) + (b - 2 + s)))) fun n =>
            chF (N - b - q - r) n * B1 ^ (16 * exk b s q (r + u) n + (b + q + r + n))
        else 0

theorem WFR_eq (u N : Nat) : WFR u N = WNR u N := by
  have h1 : WNR u N = S kapAll (fun x => if x.okR u then x.wF N * B1 ^ x.keyR u else 0) := by
    unfold WNR kapLR
    rw [S_filter_le kapAll (Kap.okR u) (fun x => if x.okR u then x.wF N * B1 ^ x.keyR u else 0)]
    · apply S_congr; intro x hx
      rw [ite_eq_left (List.mem_filter.1 hx).2]
    · intro x hx; simp [hx]
  rw [h1]
  unfold WFR kapAll
  simp only [S_flatMap, S_map]
  apply S_congr; intro b _
  have hs : ∀ f : Nat → Nat, (b < 2 → f 1 = 0) →
      S (if b < 2 then [0] else [0, 1]) f = S [0, 1] f := by
    intro f hf; split
    · rename_i h; simp [hf h]
    · rfl
  rw [hs]
  · apply S_congr; intro s hs
    have hs : s ≤ 1 := by simp at hs; omega
    simp only [← S_mul_left]
    apply S_congr; intro q _
    apply S_congr; intro r _
    by_cases hbs : s = 0 ∨ 2 ≤ b
    · split
      · rename_i he
        simp only [← S_mul_left]
        rw [← S_ite_range 11 _ (by omega)]
        apply S_congr; intro n _
        have : (Kap.okR u ⟨b, s, q, r, n⟩ = true) ↔
            n < 11 - ((q - 1) + (r + u - 2) + (b - 2 + s)) := by
          rw [Kap.okR_iff]; simp only [Kap.eR, exk]; omega
        by_cases hn : n < 11 - ((q - 1) + (r + u - 2) + (b - 2 + s))
        · rw [ite_eq_left hn, ite_eq_left (this.2 hn)]
          simp only [Kap.wF, Kap.keyR, Kap.eR, Kap.k, bwF]
          simp only [Nat.mul_assoc]
        · rw [ite_eq_right hn, ite_eq_right (fun h => hn (this.1 h))]
      · rename_i he
        rw [Nat.mul_zero, Nat.mul_zero, S_eq_zero]
        intro n _
        apply ite_eq_right
        rw [Kap.okR_iff]; simp only [Kap.eR, exk]; omega
    · have h0 : bwF N b s = 0 := by unfold bwF; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h0, Nat.zero_mul, S_eq_zero]
      intro n _
      apply ite_eq_right
      rw [Kap.okR_iff]; simp only; omega
  · intro hb
    have : bwF N b 1 = 0 := by unfold bwF; rw [ite_eq_right (by omega), ite_eq_left hb]
    rw [this, Nat.zero_mul]

theorem sum_w_ltR (u : Nat) {N : Nat} (h : N < 64) (hc : crude 63 < B1) :
    S (kapLR u) (fun x => x.wF N) < B1 := by
  refine Nat.lt_of_le_of_lt ?_ hc
  have hm : ∀ {n} k, n ≤ N → ch n k ≤ ch 63 k := fun k h' => ch_mono k (by omega)
  have h1 : S (kapLR u) (fun x => x.wF N) ≤ S kapAll (fun x =>
      ch 63 x.b * (ch 63 x.q * (ch 63 x.r * ch 63 x.n))) := by
    have : S (kapLR u) (fun x => x.wF N) = S kapAll (fun x => if x.okR u then x.wF N else 0) := by
      unfold kapLR
      rw [S_filter_le kapAll (Kap.okR u) (fun x => if x.okR u then x.wF N else 0)]
      · apply S_congr; intro x hx
        rw [ite_eq_left (List.mem_filter.1 hx).2]
      · intro x hx; simp [hx]
    rw [this]
    apply S_mono; intro x _
    split
    · rw [Kap.wF_eq h]
      unfold Kap.w
      refine Nat.mul_le_mul ?_ (Nat.mul_le_mul (hm _ (by omega)) (Nat.mul_le_mul
        (hm _ (by omega)) (hm _ (by omega))))
      refine Nat.le_trans ?_ (hm x.b (Nat.le_refl N))
      unfold bw; split
      · exact Nat.sub_le _ _
      · exact mono_le _ _
    · exact Nat.zero_le _
  refine Nat.le_trans h1 (Nat.le_of_eq ?_)
  unfold kapAll crude
  simp only [S_flatMap, S_map, S_mul_left, S_mul_right, S_cons, S_nil]
  rw [Nat.add_zero, ← Nat.two_mul]; ac_rfl

/-- Check that a table lists the values `WFR u N`, `WFR u (N + 1)`, ... -/
def chkWR (u : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | N, v :: t => Nat.beq v (WFR u N) && chkWR u (N + 1) t

theorem chkWR_getD (u : Nat) : ∀ (l : List Nat) (N : Nat), chkWR u N l = true → ∀ i < l.length,
    l.getD i 0 = WFR u (N + i)
  | [], _, _, i, h => by cases h
  | v :: t, N, h, i, hi => by
    simp only [chkWR, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using Nat.eq_of_beq_eq_true h.1
    | succ i =>
      have := chkWR_getD u t (N + 1) h.2 i (by simpa using hi)
      rw [List.getD_cons_succ, this]; congr 1; omega

theorem tabOKR_of_chk (u : Nat) {tab : List Nat} (h : chkWR u 0 tab = true) (hl : tab.length ≤ 64)
    (hc : crude 63 < B1) : tabOKR u tab := by
  intro N hN
  refine ⟨by omega, ?_, sum_w_ltR u (by omega) hc⟩
  have := chkWR_getD u tab 0 h N hN
  rw [this, Nat.zero_add, WFR_eq]

/-! ## Shared tables for the final sum -/

theorem PPF2_eq (tw tb : List Nat) (n N a b : Nat) (hN : N < n) (ha : a < 9) (hb : b < 9) :
    PPF (puT tw n) (pvT tb n) N a b = PP2 tw tb N a b := by
  unfold PPF PP2 puT pvT
  apply S_congr; intro k hk
  rw [List.mem_range] at hk
  rw [getD_map_range _ _ 0 hN, getD_map_range _ _ 0 ha, getD_map_range _ _ 0 hk,
    getD_map_range _ _ 0 (show N - k < n by omega), getD_map_range _ _ 0 hb]

theorem matF22_eq (tw tb : List Nat) (l : List Nat) (c : Nat → Nat) (a b x N : Nat)
    (h : ∀ t, l.getD t 0 = S (List.range 9) fun m => if t ≤ m then c m else 0) :
    matF2 (PP2 tw tb N a b) l (x + 2 * (a + b)) = matE2 tw tb c a b x N := by
  unfold matF2 matE2
  generalize PP2 tw tb N a b = p
  apply S_congr; intro s _
  have : l.getD (x + 2 * (a + b) + s - 40) 0 = HH c a b x s := by
    rw [h]; unfold HH
    apply S_congr; intro m _
    by_cases h : x + s + 2 * (a + b) ≤ 40 + m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [this]

theorem patF2_eq (tw tb : List Nat) (n : Nat) (cc : List (List (List Nat)))
    (c : Nat → Nat → Nat → Nat) (hc : cumOK cc c) (nf occ kw kb : Nat)
    (hn : 64 - nf - kw - kb < n) :
    patF (puT tw n) (pvT tb n) cc nf occ kw kb = patE2 tw tb c nf occ kw kb := by
  unfold patF patE2
  apply S_congr; intro a ha
  apply S_congr; intro b hb
  rw [List.mem_range] at ha hb
  rw [PPF2_eq _ _ _ _ _ _ (by omega) ha hb]
  exact congrArg _ (matF22_eq tw tb _ _ a b _ _ (hc a ha b hb))

end Chess.Count
