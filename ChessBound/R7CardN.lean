import ChessBound.R7Runs
import ChessBound.R7Card1
import ChessBound.R7Link
import ChessBound.R6IfaceE
/-!
# Tables with a surplus for shapes that are bad in one color

The tables of `R6IfaceE`: factor `F n` for good shapes, `B n` for shapes with more doubly classified than free officers in one of the colors of the squares, and
the old term `3 bad6`. The surplus `B n - F n` is counted by one run for each color with the weight `p / q > 1` for a doubly classified officer and `q / p` for a
free one; the old term by a run with the factor `z`. Every run can use the exact classes at `D`'s king or one state.
-/

namespace Chess.R7
open Count R5 R6 DC

/-! ## Bad in one color -/

def ind (X : Bool) (l : List Of) : Nat := if dblX X l ≤ freX X l then 0 else 1

def bwN (p q : Nat) : Fl → Fl → Nat | .n, .n => q * q | .n, _ => p * q | _, .n => p * q | _, _ => p * p
/-- Factor of an officer, times `p q`. -/
def betN (p q : Nat) (X : Bool) (x : Of) : Nat := if (x.dark == X) = true then bwN p q x.m x.d else p * q

theorem betN_prod (p q : Nat) (X : Bool) (l : List Of) :
    (l.map (betN p q X)).prod * (q ^ dblX X l * p ^ freX X l) = (p * q) ^ l.length * (p ^ dblX X l * q ^ freX X l) := by
  unfold freX dblX
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.countP_cons, List.countP_cons, List.length_cons]
    generalize (l.map (betN p q X)).prod = A at ih ⊢
    generalize l.countP (fun x => (x.dark == X) && (decide (x.m = .n) && decide (x.d = .n))) = f at ih ⊢
    generalize l.countP (fun x => (x.dark == X) && (decide (x.m ≠ .n) && decide (x.d ≠ .n))) = d at ih ⊢
    obtain ⟨m, e, k⟩ := x
    have a : ∀ i j, betN p q X ⟨m, e, k⟩ * A * (q ^ (d + i) * p ^ (f + j)) = betN p q X ⟨m, e, k⟩ * (q ^ i * p ^ j) * (A * (q ^ d * p ^ f)) := by
      intro i j; rw [Nat.pow_add, Nat.pow_add]; ac_rfl
    rw [a, ih]
    have b : ∀ i j, (p * q) ^ (l.length + 1) * (p ^ (d + i) * q ^ (f + j)) = (p * q) * (p ^ i * q ^ j) * ((p * q) ^ l.length * (p ^ d * q ^ f)) := by
      intro i j; rw [Nat.pow_add p, Nat.pow_add q, Nat.pow_succ]; ac_rfl
    rw [b]
    congr 1
    unfold betN
    cases k <;> cases X <;> cases m <;> cases e <;> simp [bwN] <;> ac_rfl

theorem ind_le (X : Bool) {p q : Nat} (hq : 0 < q) (hpq : q ≤ p) (l : List Of) :
    ind X l * p * (p * q) ^ l.length ≤ q * (l.map (betN p q X)).prod := by
  have h := betN_prod p q X l
  unfold ind
  split
  · simp
  · rename_i h1
    obtain ⟨e, he⟩ : ∃ e, dblX X l = freX X l + (e + 1) := ⟨dblX X l - freX X l - 1, by omega⟩
    rw [he] at h
    generalize (l.map (betN p q X)).prod = A at h ⊢
    generalize freX X l = f at h
    generalize (p * q) ^ l.length = M at h ⊢
    have hp : 0 < p := Nat.lt_of_lt_of_le hq hpq
    apply Nat.le_of_mul_le_mul_right (c := q ^ (f + (e + 1)) * p ^ f) _ (Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos hp))
    calc 1 * p * M * (q ^ (f + (e + 1)) * p ^ f) = M * (p ^ (f + 1) * q ^ (f + 1)) * q ^ e := by
          rw [Nat.one_mul, show f + (e + 1) = f + 1 + e by omega, Nat.pow_add q (f + 1) e, Nat.pow_succ p f]; ac_rfl
      _ ≤ M * (p ^ (f + 1) * q ^ (f + 1)) * p ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq e)
      _ = q * (M * (p ^ (f + (e + 1)) * q ^ f)) := by
          rw [show f + (e + 1) = f + 1 + e by omega, Nat.pow_add p (f + 1) e, Nat.pow_succ q f]; ac_rfl
      _ = q * A * (q ^ (f + (e + 1)) * p ^ f) := by rw [← h]; ac_rfl

/-- The factor for good shapes and the surplus. -/
theorem facB_le (F B : Nat) (l : List Of) : (if badC l = true then B else F) * (32 + 3 * bad6 l) ≤
    32 * F + 32 * ((B - F) * ind true l) + 32 * ((B - F) * ind false l) + 3 * (B * bad6 l) := by
  cases h : badC l with
  | false =>
    rw [ite_eq_right (by simp), bad6_zero h]; omega
  | true =>
    rw [ite_eq_left rfl]
    have h1 : 1 ≤ ind true l + ind false l := by
      unfold ind badC at *
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with h | h
      · rw [ite_eq_right h]; omega
      · rw [ite_eq_right h]; omega
    have h2 := Nat.mul_le_mul_left (B - F) h1
    rw [Nat.mul_add] at h2
    have h3 : B * (32 + 3 * bad6 l) = 32 * B + 3 * (B * bad6 l) := by
      rw [Nat.mul_add, Nat.mul_comm B 32, Nat.mul_left_comm]
    rw [h3]; omega

/-! ## Weights from a value of an officer -/

/-- Conditions on a value: an officer on a line has one value. -/
structure ValOK (val : Of → Nat) : Prop where
  m : ∀ d k, val ⟨.g, d, k⟩ = val ⟨.o, d, k⟩
  d : ∀ m k, val ⟨m, .g, k⟩ = val ⟨m, .o, k⟩

/-- Weight with the factor `E f r`, in units of `1 / K`, rounded up. -/
def VG (val : Of → Nat) (E : Nat → Nat → Nat) (K f r : Nat) (m d : Fl) : Nat := (E f r * val ⟨m, d, (f + r) % 2 == 0⟩ + (K - 1)) / K

theorem VG_ok {val : Of → Nat} (h : ValOK val) (E : Nat → Nat → Nat) (K : Nat) : VOK (VG val E K) := by
  constructor
  · intro f r d; unfold VG; rw [h.m]
  · intro d hd f r m
    cases d with
    | n => cases hd
    | h => cases hd
    | o => rfl
    | g => unfold VG; rw [h.d]

/-- One state: the larger value of the classes that are possible on the square. -/
def W1 (val : Of → Nat) (DK df dr e K f r : Nat) (m : Fl) : Nat :=
  max (VG val (fun _ _ => e) K f r m (clP DK df dr f r)) (VG val (fun _ _ => e) K f r m .n)

theorem W1_g {val : Of → Nat} (h : ValOK val) (DK df dr e K f r : Nat) : W1 val DK df dr e K f r .g = W1 val DK df dr e K f r .o := by
  unfold W1 VG; rw [h.m, h.m]

def fileG (val : Of → Nat) (E : Nat → Nat → Nat) (K DK F R df dr : Nat) : Nat → Fr := fileV E (VG val E K) DK F R df dr
def fileG1 (val : Of → Nat) (e K DK F R df dr : Nat) : Nat → Fr := file1 F R df dr (fun _ _ => e) (W1 val DK df dr e K) fun _ _ => 0

theorem ofl_prod (val : Of → Nat) (DK : Nat) (u : Nat → Nat → Sh) (F R df dr : Nat) : ((ofl6 DK u F R df dr).map val).prod =
    ((opos u).map fun p => val ⟨mcls u F R p.1 p.2, dcl6 DK u df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩).prod := by
  unfold ofl6; rw [List.map_map]; rfl

/-- A run for the value `val`: `E` is the product of the factors, `K` the unit. -/
def RB (DK F R df dr : Nat) (val : Of → Nat) (K E : Nat) (H : PS → Nat → Nat) (X : Nat) : Prop :=
  ∃ G, RunS F R df dr G H X ∧ ∀ u, Shp u F R df dr → E * ((ofl6 DK u F R df dr).map val).prod ≤ G u * K ^ offs u 8

theorem RB.ofG {DK F R df dr : Nat} {val : Of → Nat} (hv : ValOK val) (E : Nat → Nat → Nat) {K : Nat} (hK : 0 < K) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK)
    {H : PS → Nat → Nat} {X : Nat} (hX : S (List.range 8) (fun s => VF7 H (fileG val E K DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RB DK F R df dr val K (R5.PP (eK7 E F R df dr)) H X :=
  ⟨_, RunS.ofV (VG_ok hv E K) hdf hdr hDK hX, fun u h => by
    rw [ofl_prod]
    refine PP_ge (g := gwV E (VG val E K) u DK F R df dr) fun f hf r hr => gwt_ge h hf hr fun _ => ?_
    exact ceil_ge _ hK⟩

theorem RB.ofG1 {DK F R df dr : Nat} {val : Of → Nat} (hv : ValOK val) (e : Nat) {K : Nat} (hK : 0 < K) (hdr : dr < 8)
    {H : PS → Nat → Nat} {X : Nat} (hX : S (List.range 8) (fun s => VF7 H (fileG1 val e K DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RB DK F R df dr val K (EwB F R df dr e) H X :=
  ⟨_, RunS.of1 (W1_g hv DK df dr e K) hX, fun u h => by
    rw [ofl_prod]
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (W1 val DK df dr e K) (fun _ _ => 0)) fun f hf r hr => ?_
    have e0 : gw1 u F R (fun _ _ => e) (W1 val DK df dr e K) (fun _ _ => 0) f r = gwt u F R f r e (W1 val DK df dr e K f r) := by
      unfold gw1; exact ite_eq_right (fun h => by cases h)
    rw [e0]
    refine gwt_ge h hf hr fun hu => ?_
    have hne : ¬(f = df ∧ r = dr) := fun h1 => by rw [(h.other f hf r hr).2 h1] at hu; cases hu
    have key : ∀ m d, d = .n ∨ d = clP DK df dr f r ∨ (d = .g ∧ clP DK df dr f r = .o) →
        e * val ⟨m, d, (f + r) % 2 == 0⟩ ≤ W1 val DK df dr e K f r m * K := by
      intro m d h2
      rcases h2 with rfl | rfl | ⟨rfl, h3⟩
      · exact Nat.le_trans (ceil_ge _ hK) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
      · exact Nat.le_trans (ceil_ge _ hK) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      · rw [hv.d]
        unfold W1; rw [h3]
        exact Nat.le_trans (ceil_ge _ hK) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    exact key _ _ (clP_or (u := u) (DK := DK) hdr hf hr hne)⟩

/-! ## The values -/

def val0 (td : Nat) (x : Of) : Nat := wM x.m * wDN td x.d
def valC (td p q : Nat) (X : Bool) (x : Of) : Nat := val0 td x * betN p q X x
def valU (td z : Nat) (x : Of) : Nat := val0 td x * bet7 z x.m x.d

theorem val0_ok (td : Nat) : ValOK (val0 td) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem valC_ok (td p q : Nat) (X : Bool) : ValOK (valC td p q X) :=
  ⟨fun d _ => by cases d <;> rfl, fun m _ => by cases m <;> rfl⟩
theorem valU_ok (td z : Nat) : ValOK (valU td z) := ⟨fun d _ => by cases d <;> rfl, fun m _ => by cases m <;> rfl⟩

theorem prod_mul (l : List Of) (f g : Of → Nat) : (l.map fun x => f x * g x).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

/-! ## At most one checker -/

/-- The table for one pair of types: factors `Fa`, `B` for good and bad shapes, constants `c`. -/
def TabN1 (tm td : Nat) (Fa B : Nat → Nat) (c : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (l : List Of) (cc : Bool) (a b f : Nat),
  Few6 tm td l → Col6E cc l → l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 32 * 2 ^ 20 * 8000 ^ l.length ≤ (if badC l = true then B l.length else Fa l.length) * c l.length a b f * wt6N td l * (32 + 3 * bad6 l)

theorem pairN1 {DK F R df dr p q z E0 EB K : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hdf : df < 8) (hdr : dr < 8)
    (hT : TabN1 (ktyp F R) (ktyp df dr) Fa B c) (hq : 0 < q) (hpq : q ≤ p) (hz : 2 ≤ z) (h0 : 0 < E0) (hB : 0 < EB) {X YT YF U : Nat}
    (r0 : RB DK F R df dr (val0 (ktyp df dr)) 1000 E0 (Hv (hF Fa c K)) X)
    (rT : RB DK F R df dr (valC (ktyp df dr) p q true) (1000 * (p * q)) EB (Hv (hF (fun n => B n - Fa n) c K)) YT)
    (rF : RB DK F R df dr (valC (ktyp df dr) p q false) (1000 * (p * q)) EB (Hv (hF (fun n => B n - Fa n) c K)) YF)
    (rU : RB DK F R df dr (valU (ktyp df dr) z) (1000 * z) EB (Hv (hF B c K)) U) :
    CardLE (PosS DK F R df dr) ((32 * p * z * EB * X + 32 * q * z * E0 * YT + 32 * q * z * E0 * YF + 6 * p * E0 * U) / (2 ^ 25 * 2 ^ K * p * z * E0 * EB)) := by
  obtain ⟨G0, a0, b0⟩ := r0
  obtain ⟨GT, aT, bT⟩ := rT
  obtain ⟨GF, aF, bF⟩ := rF
  obtain ⟨GU, aU, bU⟩ := rU
  have hD : 0 < 2 ^ 25 * 2 ^ K * p * z * E0 * EB :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos K)) (by omega)) (by omega)) h0) hB
  have key := countS (DK := DK) (F := F) (R := R) hdf hdr
    [⟨32 * p * z * EB, G0, hF Fa c K, X⟩, ⟨32 * q * z * E0, GT, hF (fun n => B n - Fa n) c K, YT⟩, ⟨32 * q * z * E0, GF, hF (fun n => B n - Fa n) c K, YF⟩,
      ⟨6 * p * E0, GU, hF B c K, U⟩] hD ?_ ?_
  · simp only [S_cons, S_nil, Nat.add_zero, ← Nat.add_assoc] at key; exact key
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  · intro b hb
    obtain ⟨hn, hk, _⟩ := hb
    have hs := shp_board hn hk
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
    have hlen : (ofl6 DK (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl6; rw [List.length_map, length_opos]
    have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 (opos (ub b)) (List.Sublist.refl _) (fun p => dcl6 DK (ub b) df dr p.1 p.2)
      fun p _ c hc h => dcl6_mcls hc h
    have hce : Col6E ((df + dr) % 2 == 0) (ofl6 DK (ub b) F R df dr) := by
      refine ⟨⟨(F + R) % 2 == 0, fun x hx => ?_⟩, hfc.2.d⟩
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨fun h => col_g h, fun h => col_h (mcls_h h)⟩
    have ht := hT _ _ _ _ _ hfc.1 hce (by show (ofl6 DK (ub b) F R df dr).length + _ + _ ≤ 30; rw [hlen]; exact d1) d2 d3 d4 d5
    change NN _ _ _ (ofl6 DK (ub b) F R df dr) * 32 * 2 ^ 20 * 8000 ^ (ofl6 DK (ub b) F R df dr).length ≤
      (if badC (ofl6 DK (ub b) F R df dr) = true then B (ofl6 DK (ub b) F R df dr).length else Fa (ofl6 DK (ub b) F R df dr).length) *
      c (ofl6 DK (ub b) F R df dr).length _ _ _ * wt6N _ (ofl6 DK (ub b) F R df dr) * (32 + 3 * bad6 (ofl6 DK (ub b) F R df dr)) at ht
    simp only [S_cons, S_nil, Nat.add_zero]
    rw [d8, d8, d8]
    have b0 := b0 _ hs; have bT := bT _ hs; have bF := bF _ hs; have bU := bU _ hs
    have iT := ind_le true hq hpq (ofl6 DK (ub b) F R df dr)
    have iF := ind_le false hq hpq (ofl6 DK (ub b) F R df dr)
    have iU := bad_le hz (ofl6 DK (ub b) F R df dr)
    have hfb := facB_le (Fa (offs (ub b) 8)) (B (offs (ub b) 8)) (ofl6 DK (ub b) F R df dr)
    have e0 : ∀ φ : Nat → Nat, φ (offs (ub b) 8) * c (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f * 2 ^ K ≤
        8 ^ offs (ub b) 8 * hF φ c K (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := fun φ => hF_ok φ c K _ _ _ _
    have h0 := e0 Fa; have h1 := e0 fun n => B n - Fa n; have h3 := e0 B
    have w0 : ((ofl6 DK (ub b) F R df dr).map (val0 (ktyp df dr))).prod = wt6N (ktyp df dr) (ofl6 DK (ub b) F R df dr) := rfl
    have wC : ∀ X, ((ofl6 DK (ub b) F R df dr).map (valC (ktyp df dr) p q X)).prod =
        wt6N (ktyp df dr) (ofl6 DK (ub b) F R df dr) * ((ofl6 DK (ub b) F R df dr).map (betN p q X)).prod := fun X => prod_mul _ _ _
    have wU : ((ofl6 DK (ub b) F R df dr).map (valU (ktyp df dr) z)).prod =
        wt6N (ktyp df dr) (ofl6 DK (ub b) F R df dr) * ((ofl6 DK (ub b) F R df dr).map fun x => bet7 z x.m x.d).prod := prod_mul _ _ _
    rw [w0] at b0; rw [wC] at bT bF; rw [wU] at bU
    rw [hlen] at ht iT iF iU
    generalize ofl6 DK (ub b) F R df dr = l at ht b0 bT bF bU iT iF iU hfb ⊢
    generalize (l.map (betN p q true)).prod = PT at bT iT
    generalize (l.map (betN p q false)).prod = PF at bF iF
    generalize (l.map fun x => bet7 z x.m x.d).prod = PU at bU iU
    generalize wt6N (ktyp df dr) l = w at ht b0 bT bF bU
    generalize ind true l = jT at iT hfb
    generalize ind false l = jF at iF hfb
    generalize bad6 l = y at ht iU hfb
    generalize (if badC l = true then B (offs (ub b) 8) else Fa (offs (ub b) 8)) = φ at ht hfb
    generalize Fa (offs (ub b) 8) = f0 at h0 h1 hfb
    generalize B (offs (ub b) 8) = f3 at h1 h3 hfb
    generalize f3 - f0 = f1 at h1 hfb
    generalize NN _ _ _ _ = x at ht ⊢
    generalize hF Fa c K _ _ _ _ = v0 at h0 ⊢
    generalize hF (fun n => B n - Fa n) c K _ _ _ _ = v1 at h1 ⊢
    generalize hF B c K _ _ _ _ = v3 at h3 ⊢
    generalize c _ _ _ _ = k at ht h0 h1 h3
    generalize G0 (ub b) = g0 at b0 ⊢
    generalize GT (ub b) = gT at bT ⊢
    generalize GF (ub b) = gF at bF ⊢
    generalize GU (ub b) = gU at bU ⊢
    generalize offs (ub b) 8 = n at ht b0 bT bF bU iT iF iU h0 h1 h3
    have hp : 0 < p := by omega
    -- the runs for the colors
    have col : ∀ {j P g}, j * p * (p * q) ^ n ≤ q * P → EB * (w * P) ≤ g * (1000 * (p * q)) ^ n → EB * w * j * p ≤ q * g * 1000 ^ n := by
      intro j P g i1 i2
      apply Nat.le_of_mul_le_mul_right (c := (p * q) ^ n) _ (Nat.pow_pos (Nat.mul_pos hp hq))
      calc EB * w * j * p * (p * q) ^ n = EB * w * (j * p * (p * q) ^ n) := by ac_rfl
        _ ≤ EB * w * (q * P) := Nat.mul_le_mul_left _ i1
        _ = q * (EB * (w * P)) := by ac_rfl
        _ ≤ q * (g * (1000 * (p * q)) ^ n) := Nat.mul_le_mul_left _ i2
        _ = q * g * 1000 ^ n * (p * q) ^ n := by rw [Nat.mul_pow]; ac_rfl
    have cT := col iT bT
    have cF := col iF bF
    have cU : EB * w * y * z ≤ 2 * gU * 1000 ^ n := by
      apply Nat.le_of_mul_le_mul_right (c := z ^ n) _ (Nat.pow_pos (by omega))
      calc EB * w * y * z * z ^ n = EB * w * (y * z ^ (n + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ EB * w * (2 * PU) := Nat.mul_le_mul_left _ iU
        _ = 2 * (EB * (w * PU)) := by ac_rfl
        _ ≤ 2 * (gU * (1000 * z) ^ n) := Nat.mul_le_mul_left _ bU
        _ = 2 * gU * 1000 ^ n * z ^ n := by rw [Nat.mul_pow]; ac_rfl
    have e8 : (8000 : Nat) ^ n = 8 ^ n * 1000 ^ n := by rw [← Nat.mul_pow]
    apply Nat.le_of_mul_le_mul_right (c := 8000 ^ n) _ (Nat.pow_pos (by decide))
    calc x * (2 ^ 25 * 2 ^ K * p * z * E0 * EB) * 8000 ^ n = (x * 32 * 2 ^ 20 * 8000 ^ n) * (2 ^ K * p * z * E0 * EB) := by
          rw [show (2 : Nat) ^ 25 = 32 * 2 ^ 20 from rfl]; ac_rfl
      _ ≤ (φ * k * w * (32 + 3 * y)) * (2 ^ K * p * z * E0 * EB) := Nat.mul_le_mul_right _ ht
      _ = (φ * (32 + 3 * y)) * (k * w * (2 ^ K * p * z * E0 * EB)) := by ac_rfl
      _ ≤ (32 * f0 + 32 * (f1 * jT) + 32 * (f1 * jF) + 3 * (f3 * y)) * (k * w * (2 ^ K * p * z * E0 * EB)) := Nat.mul_le_mul_right _ hfb
      _ = (f0 * k * 2 ^ K) * (32 * p * z * EB * (E0 * w)) + (f1 * k * 2 ^ K) * (32 * z * E0 * (EB * w * jT * p)) +
          (f1 * k * 2 ^ K) * (32 * z * E0 * (EB * w * jF * p)) + (f3 * k * 2 ^ K) * (3 * p * E0 * (EB * w * y * z)) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl
      _ ≤ (8 ^ n * v0) * (32 * p * z * EB * (g0 * 1000 ^ n)) + (8 ^ n * v1) * (32 * z * E0 * (q * gT * 1000 ^ n)) +
          (8 ^ n * v1) * (32 * z * E0 * (q * gF * 1000 ^ n)) + (8 ^ n * v3) * (3 * p * E0 * (2 * gU * 1000 ^ n)) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h0 (Nat.mul_le_mul_left _ b0)) (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cT)))
            (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cF))) (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ cU))
      _ = (32 * p * z * EB * (g0 * v0) + (32 * q * z * E0 * (gT * v1) + (32 * q * z * E0 * (gF * v1) + 6 * p * E0 * (gU * v3)))) * 8000 ^ n := by
          rw [e8, show (6 : Nat) = 3 * 2 from rfl, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl

/-! ## Two checkers -/

/-- The table for one pair of types: factors `Fa`, `B` for good and bad shapes, constants `c`. -/
def TabN2 (tm td : Nat) (Fa B : Nat → Nat) (c : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (ty : DC.PTy) (l : List Of) (mk : List Mark) (cc : Bool) (a b f : Nat),
  Few6 tm td l → Col6E cc l → MkOK ty cc mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l mk * 16 * 100 * 2 ^ 20 * 512 ^ l.length ≤ (if badC l = true then B (l.length + mk.length) else Fa (l.length + mk.length)) *
    c (l.length + mk.length) a b f * rT ty * wt62 l * (16 + 3 * bad6 l)

theorem facB_le2 (F B : Nat) (l : List Of) : (if badC l = true then B else F) * (16 + 3 * bad6 l) ≤
    16 * F + 16 * ((B - F) * ind true l) + 16 * ((B - F) * ind false l) + 3 * (B * bad6 l) := by
  cases h : badC l with
  | false => rw [ite_eq_right (by simp), bad6_zero h]; omega
  | true =>
    rw [ite_eq_left rfl]
    have h1 : 1 ≤ ind true l + ind false l := by
      unfold ind badC at *
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with h | h
      · rw [ite_eq_right h]; omega
      · rw [ite_eq_right h]; omega
    have h2 := Nat.mul_le_mul_left (B - F) h1
    rw [Nat.mul_add] at h2
    have h3 : B * (16 + 3 * bad6 l) = 16 * B + 3 * (B * bad6 l) := by
      rw [Nat.mul_add, Nat.mul_comm B 16, Nat.mul_left_comm]
    rw [h3]; omega

/-- Value of an officer in the run for a color; marked men have no weight, so at least `512 q q`. -/
def valC2 (p q : Nat) (X : Bool) (x : Of) : Nat := max (wM x.m * wD2 x.d * betN p q X x) (512 * (q * q))
theorem valC2_g (p q : Nat) (X : Bool) (d : Fl) (k : Bool) : valC2 p q X ⟨.g, d, k⟩ = valC2 p q X ⟨.o, d, k⟩ := by cases d <;> rfl

def WC2 (p q : Nat) (X : Bool) (df dr e f r : Nat) (m : Fl) : Nat :=
  (e * valC2 p q X ⟨m, dcls df dr f r, (f + r) % 2 == 0⟩ + (64 * (p * q) - 1)) / (64 * (p * q))
/-- One state for all patterns, color `X`. -/
def fileC2 (p q : Nat) (X : Bool) (F R df dr e : Nat) : Nat → Fr := file1 F R df dr (fun _ _ => e) (WC2 p q X df dr e) fun _ _ => 0

theorem gC2_ge {u : Nat → Nat → Sh} {F R df dr e p q : Nat} {mks : List (Nat × Nat)} (X : Bool) (h : Shp u F R df dr) (hm : Mks u mks) (hl : mks.length ≤ 2)
    (hq : 0 < q) (hpq : q ≤ p) :
    EwB F R df dr e * (wt62 (ofl62 u F R df dr mks) * 512 ^ mks.length) * ind X (ofl62 u F R df dr mks) * q ≤
      p * gA1 u F R (fun _ _ => e) (WC2 p q X df dr e) (fun _ _ => 0) * 64 ^ offs u 8 := by
  have hp : 0 < p := by omega
  have hpq0 : 0 < p * q := Nat.mul_pos hp hq
  let w := fun x : Nat × Nat => valC2 p q X ⟨mcls u F R x.1 x.2, dcls df dr x.1 x.2, (x.1 + x.2) % 2 == 0⟩
  have h1 : EwB F R df dr e * ((opos u).map w).prod ≤ gA1 u F R (fun _ _ => e) (WC2 p q X df dr e) (fun _ _ => 0) * (64 * (p * q)) ^ offs u 8 := by
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (WC2 p q X df dr e) (fun _ _ => 0)) fun f hf r hr => ?_
    have e0 : gw1 u F R (fun _ _ => e) (WC2 p q X df dr e) (fun _ _ => 0) f r = gwt u F R f r e (WC2 p q X df dr e f r) := by
      unfold gw1; exact ite_eq_right (fun h => by cases h)
    rw [e0]
    exact gwt_ge h hf hr fun _ => ceil_ge _ (by omega : 0 < 64 * (p * q))
  have h2 : wt62 (ofl62 u F R df dr mks) * ((ofl62 u F R df dr mks).map (betN p q X)).prod * (512 * (q * q)) ^ mks.length ≤ ((opos u).map w).prod := by
    rw [← prod_perm (hm.perm.map w), List.map_append, List.prod_append]
    refine Nat.mul_le_mul ?_ ?_
    · have a : wt62 (ofl62 u F R df dr mks) * ((ofl62 u F R df dr mks).map (betN p q X)).prod =
          (((opos u).filter fun p => decide (p ∉ mks)).map fun x => wM (mcls u F R x.1 x.2) * wD2 (dcls df dr x.1 x.2) *
            betN p q X ⟨mcls u F R x.1 x.2, dcls df dr x.1 x.2, (x.1 + x.2) % 2 == 0⟩).prod := by
        unfold wt62 ofl62
        rw [List.map_map, List.map_map]
        generalize (opos u).filter (fun p => decide (p ∉ mks)) = l
        induction l with
        | nil => rfl
        | cons p l ih => simp only [List.map_cons, List.prod_cons, ← ih, Function.comp]; ac_rfl
      rw [a]
      exact prod_le _ _ _ fun x _ => Nat.le_max_left _ _
    · rw [← prod_const mks (fun _ => 512 * (q * q)) (512 * (q * q)) fun _ _ => rfl]
      exact prod_le _ _ _ fun x _ => Nat.le_max_right _ _
  have h3 := ind_le X hq hpq (ofl62 u F R df dr mks)
  have h4 := len62 (F := F) (R := R) (df := df) (dr := dr) hm
  generalize gA1 u F R (fun _ _ => e) (WC2 p q X df dr e) (fun _ _ => 0) = G at h1 ⊢
  generalize ((ofl62 u F R df dr mks).map (betN p q X)).prod = A at h2 h3
  generalize ind X (ofl62 u F R df dr mks) = j at h3 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  generalize wt62 (ofl62 u F R df dr mks) = W at h2 ⊢
  generalize ((opos u).map w).prod = V at h1 h2
  generalize (ofl62 u F R df dr mks).length = m at h3 h4
  generalize mks.length = k at h2 h4 hl ⊢
  rw [← h4] at h1 ⊢
  -- `a p q^k ≤ q p^k g`
  have h5 : E * (W * 512 ^ k) * j * (p * q ^ k) ≤ G * 64 ^ (m + k) * (q * p ^ k) := by
    apply Nat.le_of_mul_le_mul_right (c := (p * q) ^ m * q ^ k) _ (Nat.mul_pos (Nat.pow_pos hpq0) (Nat.pow_pos hq))
    calc E * (W * 512 ^ k) * j * (p * q ^ k) * ((p * q) ^ m * q ^ k) = E * W * (512 ^ k * (q ^ k * q ^ k)) * (j * p * (p * q) ^ m) := by ac_rfl
      _ ≤ E * W * (512 ^ k * (q ^ k * q ^ k)) * (q * A) := Nat.mul_le_mul_left _ h3
      _ = q * (E * (W * A * (512 * (q * q)) ^ k)) := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ q * (E * V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ ≤ q * (G * (64 * (p * q)) ^ (m + k)) := Nat.mul_le_mul_left _ h1
      _ = G * 64 ^ (m + k) * (q * p ^ k) * ((p * q) ^ m * q ^ k) := by
          rw [Nat.mul_pow 64, Nat.pow_add (p * q), Nat.mul_pow p q k]; ac_rfl
  have h6 : q * q * p ^ k ≤ p * p * q ^ k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simpa using Nat.mul_le_mul hpq hpq
    · rw [Nat.pow_one, Nat.pow_one, show q * q * p = q * (p * q) by ac_rfl, show p * p * q = p * (p * q) by ac_rfl]
      exact Nat.mul_le_mul_right _ hpq
    · rw [Nat.pow_two, Nat.pow_two]; exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_right (c := p * q ^ k) _ (Nat.mul_pos hp (Nat.pow_pos hq))
  calc E * (W * 512 ^ k) * j * q * (p * q ^ k) = q * (E * (W * 512 ^ k) * j * (p * q ^ k)) := by ac_rfl
    _ ≤ q * (G * 64 ^ (m + k) * (q * p ^ k)) := Nat.mul_le_mul_left _ h5
    _ = G * 64 ^ (m + k) * (q * q * p ^ k) := by ac_rfl
    _ ≤ G * 64 ^ (m + k) * (p * p * q ^ k) := Nat.mul_le_mul_left _ h6
    _ = p * G * 64 ^ (m + k) * (p * q ^ k) := by ac_rfl

theorem pairN2 {DK F R df dr p q z e K : Nat} {Fa B : Nat → Nat} {c : Nat → Nat → Nat → Nat → Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabN2 (ktyp F R) (ktyp df dr) Fa B c) (hq : 0 < q) (hpq : q ≤ p) (hz : 2 ≤ z) (he : 0 < e) {au : Nat → Au} (hA : AuOK DK df dr au) {X YT YF U ρ : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF Fa c K)) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hYT : S (List.range 8) (fun s => VF7 (Hv (hF (fun n => B n - Fa n) c K)) (fileC2 p q true F R df dr e) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YT)
    (hYF : S (List.range 8) (fun s => VF7 (Hv (hF (fun n => B n - Fa n) c K)) (fileC2 p q false F R df dr e) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF B c K)) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ) :
    CardLE (PosP DK F R df dr) ((16 * q * z * EwB F R df dr e * X + 16 * p * z * EwP F R df dr * (ρ * YT) + 16 * p * z * EwP F R df dr * (ρ * YF) +
      6 * q * z ^ 2 * EwP F R df dr * (ρ * U)) / (1600 * 2 ^ 20 * 2 ^ K * q * z * EwP F R df dr * EwB F R df dr e)) := by
  have hE : 0 < EwB F R df dr e := PP_pos fun f r => by
    unfold eK7; split
    · decide
    · exact he
  have hEP := EwP_pos F R df dr
  have hD : 0 < 1600 * 2 ^ 20 * 2 ^ K * q * z * EwP F R df dr * EwB F R df dr e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos K)) (by omega)) (by omega)) hEP) hE
  have key := countP (DK := DK) (F := F) (R := R) hDK hdf hdr
    [⟨16 * q * z * EwB F R df dr e, fun q u => gA1 u F R (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) q), hF Fa c K, X⟩,
      ⟨16 * p * z * EwP F R df dr, fun _ u => gA1 u F R (fun _ _ => e) (WC2 p q true df dr e) (fun _ _ => 0), hF (fun n => B n - Fa n) c K, ρ * YT⟩,
      ⟨16 * p * z * EwP F R df dr, fun _ u => gA1 u F R (fun _ _ => e) (WC2 p q false df dr e) (fun _ _ => 0), hF (fun n => B n - Fa n) c K, ρ * YF⟩,
      ⟨6 * q * z ^ 2 * EwP F R df dr, fun _ u => gA1 u F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0), hF B c K, ρ * U⟩] hD ?_ ?_
  · simp only [S_cons, S_nil, Nat.add_zero, ← Nat.add_assoc] at key; exact key
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact RunP.ofA hA hX
    · exact RunP.of1 (fun f r => by unfold WC2; rw [valC2_g]) hρ hYT
    · exact RunP.of1 (fun f r => by unfold WC2; rw [valC2_g]) hρ hYF
    · exact RunP.of1 (fun f r => Wb2_g _ _ _) hρ hU
  · intro b qq hb hqq
    obtain ⟨hn, hk, _⟩ := hb
    have hs := shp_board hn hk
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
    have hmk : Mks (ub b) ((mkS qq).map sfr) := ⟨hqq.perm⟩
    have hlen := len62 (F := F) (R := R) (df := df) (dr := dr) hmk
    have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 ((opos (ub b)).filter fun p => decide (p ∉ (mkS qq).map sfr)) List.filter_sublist
      (fun p => dcls df dr p.1 p.2) fun p hp c hc h => dcls_mcls (by
        rintro ⟨e1, e2⟩
        have := (mem_opos (List.mem_filter.1 hp).1).2.2
        rw [e1, e2] at this; exact d7 this) hc h
    have hce : Col6E ((df + dr) % 2 == 0) (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) := by
      refine ⟨⟨(F + R) % 2 == 0, fun x hx => ?_⟩, hfc.2.d⟩
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨fun h => col_g h, fun h => col_h (mcls_h h)⟩
    have hcol := mk_ok hqq.mem
    rw [sfr_qs hk.hdf hk.hdr] at hcol
    have hlen' : (ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + (mkL (qs df dr) qq).length = offs (ub b) 8 := by rw [mkL_len]; exact hlen
    have ht := hT qq.ty _ (mkL (qs df dr) qq) _ _ _ _ hfc.1 hce hcol
      (by show (ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _ + _ + _ ≤ 30; rw [hlen']; exact d1) d2 d3 d4 d5
    change NN2 _ _ _ (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) _ * 16 * 100 * 2 ^ 20 * 512 ^ (ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length ≤
      (if badC (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) = true then B ((ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _)
        else Fa ((ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _)) *
      c ((ofl62 (ub b) F R df dr ((mkS qq).map sfr)).length + _) _ _ _ * rT qq.ty * wt62 (ofl62 (ub b) F R df dr ((mkS qq).map sfr)) *
        (16 + 3 * bad6 (ofl62 (ub b) F R df dr ((mkS qq).map sfr))) at ht
    rw [hlen'] at ht
    simp only [S_cons, S_nil, Nat.add_zero]
    rw [d8, d8, d8]
    have b0 := gAP_ge (K := qs df dr) hs hmk
    have cT := gC2_ge (e := e) (p := p) (q := q) true hs hmk (mkS_len qq) hq hpq
    have cF := gC2_ge (e := e) (p := p) (q := q) false hs hmk (mkS_len qq) hq hpq
    have cU := gB2_ge (e := e) hs hmk (mkS_len qq) hz
    have hfb := facB_le2 (Fa (offs (ub b) 8)) (B (offs (ub b) 8)) (ofl62 (ub b) F R df dr ((mkS qq).map sfr))
    have e0 : ∀ φ : Nat → Nat, φ (offs (ub b) 8) * c (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f * 2 ^ K ≤
        8 ^ offs (ub b) 8 * hF φ c K (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := fun φ => hF_ok φ c K _ _ _ _
    have h0 := e0 Fa; have h1 := e0 fun n => B n - Fa n; have h3 := e0 B
    generalize ((mkS qq).map sfr).length = kk at b0 cT cF cU hlen
    generalize ofl62 (ub b) F R df dr ((mkS qq).map sfr) = l at ht b0 cT cF cU hfb hlen ⊢
    generalize hw : wt62 l = w at ht b0 cT cF cU
    generalize ind true l = jT at cT hfb
    generalize ind false l = jF at cF hfb
    generalize bad6 l = y at ht cU hfb
    generalize (if badC l = true then B (offs (ub b) 8) else Fa (offs (ub b) 8)) = φ at ht hfb
    generalize Fa (offs (ub b) 8) = f0 at h0 h1 hfb
    generalize B (offs (ub b) 8) = f3 at h1 h3 hfb
    generalize f3 - f0 = f1 at h1 hfb
    generalize NN2 _ _ _ _ _ = x at ht ⊢
    generalize hF Fa c K _ _ _ _ = v0 at h0 ⊢
    generalize hF (fun n => B n - Fa n) c K _ _ _ _ = v1 at h1 ⊢
    generalize hF B c K _ _ _ _ = v3 at h3 ⊢
    generalize c _ _ _ _ = k at ht h0 h1 h3
    generalize gA1 (ub b) F R (cellE2 df dr) (ofW2 df dr) (codeQ (qs df dr) qq) = g0 at b0 ⊢
    generalize gA1 (ub b) F R (fun _ _ => e) (WC2 p q true df dr e) (fun _ _ => 0) = gT at cT ⊢
    generalize gA1 (ub b) F R (fun _ _ => e) (WC2 p q false df dr e) (fun _ _ => 0) = gF at cF ⊢
    generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb2 e z (dcls df dr f r)) (fun _ _ => 0) = gU at cU ⊢
    generalize EwP F R df dr = E0 at b0 ⊢
    generalize EwB F R df dr e = EB at cT cF cU ⊢
    generalize rT qq.ty = ρ' at ht ⊢
    generalize offs (ub b) 8 = n at b0 cT cF cU h0 h1 h3 hlen
    generalize l.length = m at ht hlen
    have hW : 512 ^ m * 512 ^ kk = 512 ^ n := by rw [← Nat.pow_add, hlen]
    have e8 : (512 : Nat) ^ n = 8 ^ n * 64 ^ n := by rw [← Nat.mul_pow]
    apply Nat.le_of_mul_le_mul_right (c := 512 ^ n) _ (Nat.pow_pos (by decide))
    calc x * (1600 * 2 ^ 20 * 2 ^ K * q * z * E0 * EB) * 512 ^ n = (x * 16 * 100 * 2 ^ 20 * 512 ^ m) * (512 ^ kk * 2 ^ K * q * z * E0 * EB) := by
          rw [← hW, show (1600 : Nat) = 16 * 100 from rfl]; ac_rfl
      _ ≤ (φ * k * ρ' * w * (16 + 3 * y)) * (512 ^ kk * 2 ^ K * q * z * E0 * EB) := Nat.mul_le_mul_right _ ht
      _ = (φ * (16 + 3 * y)) * (k * ρ' * w * (512 ^ kk * 2 ^ K * q * z * E0 * EB)) := by ac_rfl
      _ ≤ (16 * f0 + 16 * (f1 * jT) + 16 * (f1 * jF) + 3 * (f3 * y)) * (k * ρ' * w * (512 ^ kk * 2 ^ K * q * z * E0 * EB)) := Nat.mul_le_mul_right _ hfb
      _ = (f0 * k * 2 ^ K) * (16 * q * z * EB * ρ' * (E0 * (w * 512 ^ kk))) + (f1 * k * 2 ^ K) * (16 * z * E0 * ρ' * (EB * (w * 512 ^ kk) * jT * q)) +
          (f1 * k * 2 ^ K) * (16 * z * E0 * ρ' * (EB * (w * 512 ^ kk) * jF * q)) + (f3 * k * 2 ^ K) * (3 * q * E0 * ρ' * (EB * (w * 512 ^ kk) * y * z)) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl
      _ ≤ (8 ^ n * v0) * (16 * q * z * EB * ρ' * (g0 * 64 ^ n)) + (8 ^ n * v1) * (16 * z * E0 * ρ' * (p * gT * 64 ^ n)) +
          (8 ^ n * v1) * (16 * z * E0 * ρ' * (p * gF * 64 ^ n)) + (8 ^ n * v3) * (3 * q * E0 * ρ' * (2 * z ^ 2 * gU * 64 ^ n)) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h0 (Nat.mul_le_mul_left _ b0)) (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cT)))
            (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ cF))) (Nat.mul_le_mul h3 (Nat.mul_le_mul_left _ cU))
      _ = (16 * q * z * EB * (ρ' * (g0 * v0)) + (16 * p * z * E0 * (ρ' * (gT * v1)) + (16 * p * z * E0 * (ρ' * (gF * v1)) +
          6 * q * z ^ 2 * E0 * (ρ' * (gU * v3))))) * 512 ^ n := by
          rw [e8, show (6 : Nat) = 3 * 2 from rfl, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          congr 1
          · congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
          · ac_rfl

end Chess.R7
