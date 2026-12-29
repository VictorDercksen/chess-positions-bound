import ChessBound.R6ExDat
/-!
# Exact constants: the packed letters as scalar products

For class vectors with `u` officers, `b0`, `b1` of them given to `D`, what remains is a class vector with `v = u - b0 - b1` officers. `CF` (data) has the packed
coefficients of all vectors with `v` officers; the packed letters are the scalar product with the letters of these vectors.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

theorem S_reflect (n : Nat) : ∀ f : Nat → Nat, S (List.range (n + 1)) f = S (List.range (n + 1)) fun x => f (n - x) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [S_range_succ', S_range_succ _ (fun x => f (n + 1 - x)), ih fun i => f (i + 1), Nat.sub_self, Nat.add_comm]
    congr 1
    apply S_congr; intro x hx
    rw [List.mem_range] at hx
    congr 1; omega

/-- The vector `i'` remains of `i` if `b0`, `b1` officers of the two colors are taken away. -/
def sbO (i i' : Iv) (b0 b1 : Nat) : Prop := (i'.o0 ≤ i.o0 ∧ i'.o1 ≤ i.o1 ∧ i'.g ≤ i.g ∧ i'.h ≤ i.h) ∧ (i.o0 - i'.o0 + (i.g - i'.g) = b0 ∧ i.o1 - i'.o1 + (i.h - i'.h) = b1)

instance (i i' : Iv) (b0 b1 : Nat) : Decidable (sbO i i' b0 b1) := by unfold sbO; infer_instance

def cof (i i' : Iv) : Nat := ch i.o0 (i.o0 - i'.o0) * (ch i.o1 (i.o1 - i'.o1) * (ch i.g (i.g - i'.g) * ch i.h (i.h - i'.h)))

section
variable (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)

def tbI (i : Iv) (x0 x1 E : Nat) : Nat := tb i.o0 i.o1 i.g i.h x0 x1 E

theorem S_Is (φ : Iv → Nat) (h : ∀ i, 4 < i.o0 + i.o1 → φ i = 0) :
    S Is φ = S (List.range 5) fun a => S (List.range 5) fun b => S (List.range 5) fun g => S (List.range 9) fun k => φ ⟨a, b, g, k⟩ := by
  unfold Is
  simp only [S_flatMap, S_filter, S_map]
  have h1 : ∀ s, (S (List.range 5) fun a => S (List.range (5 - a)) fun b => S (List.range 5) fun g => S (List.range 9) fun k =>
      if Nat.beq (Iv.s ⟨a, b, g, k⟩) s = true then φ ⟨a, b, g, k⟩ else 0) =
      S (List.range 5) fun a => S (List.range 5) fun b => S (List.range 5) fun g => S (List.range 9) fun k => if Iv.s ⟨a, b, g, k⟩ = s then φ ⟨a, b, g, k⟩ else 0 := by
    intro s
    apply S_congr; intro a _
    rw [← S_ite_range 5 (5 - a) (by omega)]
    apply S_congr; intro b _
    split
    · simp only [Nat.beq_eq]
    · symm; apply S_eq_zero; intro g _; apply S_eq_zero; intro k _
      rw [h ⟨a, b, g, k⟩ (by simp only; omega)]; split <;> rfl
  simp only [h1]
  have c1 : ∀ (n : Nat) (ψ : Nat → Nat → Nat), (S (List.range 17) fun s => S (List.range n) fun a => ψ s a) = S (List.range n) fun a => S (List.range 17) fun s => ψ s a :=
    fun n ψ => S_comm _ _ _
  simp only [c1]
  apply S_congr; intro a ha
  apply S_congr; intro b hb
  apply S_congr; intro g hg
  apply S_congr; intro k hk
  rw [List.mem_range] at ha hb hg hk
  rw [S_ite_eq (List.range 17) List.nodup_range (Iv.s ⟨a, b, g, k⟩) fun _ => φ ⟨a, b, g, k⟩]
  by_cases h2 : 4 < a + b
  · rw [h ⟨a, b, g, k⟩ h2]; split <;> rfl
  · rw [ite_eq_left (List.mem_range.2 (by unfold Iv.s; simp only; omega))]

theorem PWi_sub {i : Iv} (h0 : i.o0 + i.o1 ≤ 4) (h2 : i.g ≤ 4) (h3 : i.h ≤ 8) (b0 b1 x0 x1 E : Nat) :
    PWi tb i b0 b1 x0 x1 E = S Is fun i' => if sbO i i' b0 b1 then cof i i' * tbI tb i' x0 x1 E else 0 := by
  rw [PWi_eq tb i (by omega) (by omega) h2 h3, S_Is]
  · rw [S_reflect, ← S_ite_range 5 (i.o0 + 1) (by omega)]
    apply S_congr; intro a _
    by_cases ha : a < i.o0 + 1
    · rw [ite_eq_left ha, S_reflect, ← S_ite_range 5 (i.o1 + 1) (by omega)]
      apply S_congr; intro b _
      by_cases hb : b < i.o1 + 1
      · rw [ite_eq_left hb, S_reflect, ← S_ite_range 5 (i.g + 1) (by omega)]
        apply S_congr; intro g _
        by_cases hg : g < i.g + 1
        · rw [ite_eq_left hg, S_reflect, ← S_ite_range 9 (i.h + 1) (by omega)]
          apply S_congr; intro k _
          by_cases hk : k < i.h + 1
          · rw [ite_eq_left hk]
            unfold sbO cof tbI
            simp only
            rw [show i.o0 - (i.o0 - a) = a by omega, show i.o1 - (i.o1 - b) = b by omega, show i.g - (i.g - g) = g by omega, show i.h - (i.h - k) = k by omega]
            by_cases h : i.o0 - a + (i.g - g) = b0 ∧ i.o1 - b + (i.h - k) = b1
            · rw [ite_eq_left h, ite_eq_left ⟨⟨by omega, by omega, by omega, by omega⟩, h⟩]
            · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2)]
          · rw [ite_eq_right hk]; symm; apply ite_eq_right; unfold sbO; simp only; omega
        · rw [ite_eq_right hg]; symm; apply S_eq_zero; intro k _; apply ite_eq_right; unfold sbO; simp only; omega
      · rw [ite_eq_right hb]; symm; apply S_eq_zero; intro g _; apply S_eq_zero; intro k _; apply ite_eq_right; unfold sbO; simp only; omega
    · rw [ite_eq_right ha]; symm; apply S_eq_zero; intro b _; apply S_eq_zero; intro g _; apply S_eq_zero; intro k _; apply ite_eq_right; unfold sbO; simp only; omega
  · intro i' h'
    apply ite_eq_right; unfold sbO; omega

/-! ## Kernel forms -/

/-- Packed coefficients of `i'`. -/
noncomputable def cfk (J : List (Nat × Iv)) (b0 b1 : Nat) (i' : Iv) : Nat :=
  Sr J fun x => cnn (and (Nat.ble i'.o0 x.2.o0) (and (Nat.ble i'.o1 x.2.o1) (and (Nat.ble i'.g x.2.g) (and (Nat.ble i'.h x.2.h)
    (and (Nat.beq (Nat.add (Nat.sub x.2.o0 i'.o0) (Nat.sub x.2.g i'.g)) b0) (Nat.beq (Nat.add (Nat.sub x.2.o1 i'.o1) (Nat.sub x.2.h i'.h)) b1))))))
    (Nat.shiftLeft (Nat.mul (chF x.2.o0 (Nat.sub x.2.o0 i'.o0)) (Nat.mul (chF x.2.o1 (Nat.sub x.2.o1 i'.o1))
      (Nat.mul (chF x.2.g (Nat.sub x.2.g i'.g)) (chF x.2.h (Nat.sub x.2.h i'.h))))) (Nat.mul 80 x.1))

theorem cfk_eq {a c : Nat} (hc : ∀ j < c, (iv (a + j)).o0 + (iv (a + j)).o1 ≤ 4 ∧ (iv (a + j)).g ≤ 4 ∧ (iv (a + j)).h ≤ 8) (b0 b1 : Nat) (i' : Iv) :
    cfk (Jr a c) b0 b1 i' = S (List.range c) fun j => (if sbO (iv (a + j)) i' b0 b1 then cof (iv (a + j)) i' else 0) * Bx ^ j := by
  unfold cfk Jr
  rw [Sr_eq, S_map]
  apply S_congr; intro j hj
  obtain ⟨h1, h2, h3⟩ := hc j (List.mem_range.1 hj)
  simp only
  generalize iv (a + j) = i at *
  rw [cnn_eq (p := sbO i i' b0 b1)]
  · by_cases h : sbO i i' b0 b1
    · rw [ite_eq_left h, ite_eq_left h]
      show (chF _ _ * (chF _ _ * (chF _ _ * chF _ _))) <<< (80 * j) = _
      rw [chF_eq (show i.o0 < 64 by omega), chF_eq (show i.o1 < 64 by omega), chF_eq (show i.g < 64 by omega), chF_eq (show i.h < 64 by omega), Nat.shiftLeft_eq, Bx_eq, ← Nat.pow_mul]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, Nat.zero_mul]
  · unfold sbO
    show (Nat.ble _ _ && (Nat.ble _ _ && (Nat.ble _ _ && (Nat.ble _ _ && (Nat.beq _ _ && Nat.beq _ _))))) = true ↔ _
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩; exact ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩; exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- Packed letters: `v` officers remain. -/
theorem PW_cf {a c : Nat} (hc : ∀ j < c, (iv (a + j)).o0 + (iv (a + j)).o1 ≤ 4 ∧ (iv (a + j)).g ≤ 4 ∧ (iv (a + j)).h ≤ 8)
    {u : Nat} (hu : ∀ j < c, (iv (a + j)).s = u) (b0 b1 x0 x1 E : Nat) :
    PW tb (Jr a c) b0 b1 x0 x1 E = S Is fun i' => if i'.s + b0 + b1 = u then cfk (Jr a c) b0 b1 i' * tbI tb i' x0 x1 E else 0 := by
  rw [PW_Jr]
  have h1 : ∀ i' : Iv, (if i'.s + b0 + b1 = u then cfk (Jr a c) b0 b1 i' * tbI tb i' x0 x1 E else 0) =
      S (List.range c) fun j => (if sbO (iv (a + j)) i' b0 b1 then cof (iv (a + j)) i' * tbI tb i' x0 x1 E else 0) * Bx ^ j := by
    intro i'
    by_cases h : i'.s + b0 + b1 = u
    · rw [ite_eq_left h, cfk_eq hc, ← S_mul_right]
      apply S_congr; intro j _
      split
      · exact Nat.mul_right_comm _ _ _
      · rw [Nat.zero_mul, Nat.zero_mul]
    · rw [ite_eq_right h]; symm
      apply S_eq_zero; intro j hj
      rw [ite_eq_right, Nat.zero_mul]
      intro h2
      apply h
      have := hu j (List.mem_range.1 hj)
      unfold sbO at h2; unfold Iv.s at *; omega
  simp only [h1]
  rw [S_comm]
  apply S_congr; intro j hj
  obtain ⟨h2, h3, h4⟩ := hc j (List.mem_range.1 hj)
  rw [PWi_sub tb h2 h3 h4, ← S_mul_right]

end

/-- All `E` in one number, for the vectors of a block. -/
noncomputable def wlv (WL : L4) (K μ x0 x1 : Nat) (J : List (Nat × Iv)) : List Nat :=
  List.rec [] (fun x _ ih => (Sr (List.range 9) fun E => Nat.shiftLeft (tbW WL K μ x.2.o0 x.2.o1 x.2.g x.2.h x0 x1 E) (Nat.mul 6000 E)) :: ih) J

/-- Data `P`, `CF` by `u`, `b0`, `b1`. -/
noncomputable def chkPV (WL : L4) (K μ : Nat) (CF : List (List (List (List Nat)))) (P : List (List (List Nat))) (x0 x1 : Nat) : Bool :=
  (List.range 17).all fun u => (List.range (mn 9 (Nat.succ u))).all fun b0 => (List.range (mn 13 (Nat.succ (Nat.sub u b0)))).all fun b1 =>
    Nat.beq (lk3 P u b0 b1) (dot (nth (nth (nth CF [] u) [] b0) [] b1) (wlv WL K μ x0 x1 (nth JL [] (Nat.sub (Nat.sub u b0) b1))))

noncomputable def chkCF1 (Cu : List (List (List Nat))) (u b0 : Nat) : Bool :=
  (List.range (mn 13 (Nat.succ (Nat.sub u b0)))).all fun b1 =>
    let C := nth (nth Cu [] b0) [] b1
    let J := nth JL [] (Nat.sub (Nat.sub u b0) b1)
    and (Nat.ble C.length J.length) (J.all fun x => Nat.beq (nth C 0 x.1) (cfk (nth JL [] u) b0 b1 x.2))

noncomputable def chkCF (CF : List (List (List (List Nat)))) (u b0 : Nat) : Bool := chkCF1 (nth CF [] u) u b0

/-! ## Correctness -/

theorem Is_map : Is = (List.range 675).map iv := by
  have h := zi_eq ⟨0, 0, 0, 0⟩ ISl 0
  rw [ISl_len] at h
  have h2 := congrArg (List.map Prod.snd) h
  rw [List.map_map] at h2
  have h3 : ∀ (L : List Iv) (a : Nat), (zi a L).map Prod.snd = L := by
    intro L; induction L with
    | nil => intro a; rfl
    | cons x L ih => intro a; show x :: _ = _; rw [ih]
  rw [h3, ← Is_eq] at h2
  rw [← h2, iv_fun]; rfl

theorem ISl_lim : (ISl.all fun i => Nat.ble (i.o0 + i.o1) 4 && (Nat.ble i.g 4 && Nat.ble i.h 8)) = true := by decide +kernel

theorem iv_lim {k : Nat} (hk : k < 675) : (iv k).o0 + (iv k).o1 ≤ 4 ∧ (iv k).g ≤ 4 ∧ (iv k).h ≤ 8 := by
  have h1 : iv k ∈ ISl := by rw [← Is_eq, Is_map]; exact List.mem_map_of_mem (List.mem_range.2 hk)
  have := List.all_eq_true.1 ISl_lim _ h1
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2.1, Nat.le_of_ble_eq_true this.2.2⟩

theorem S_block {u : Nat} (hu : u < 17) (φ : Iv → Nat) :
    (S Is fun i => if i.s = u then φ i else 0) = S (List.range (cnL.getD u 0)) fun j => φ (iv (psL.getD u 0 + j)) := by
  obtain ⟨j1, _, _, _⟩ := JL_ok u hu
  have h1 : (S Is fun i => if i.s = u then φ i else 0) = S (Iu u) fun x => φ x.2 := by
    unfold Iu
    rw [S_filter, S_map, Is_map, S_map]
    apply S_congr; intro k _; simp only [Nat.beq_eq]
  rw [h1, j1, S_map]
  unfold Jr
  rw [S_map]

theorem iv_block {u j : Nat} (hu : u < 17) (hj : j < cnL.getD u 0) : (iv (psL.getD u 0 + j)).s = u := by
  obtain ⟨j1, _, _, _⟩ := JL_ok u hu
  have h1 : (psL.getD u 0 + j, iv (psL.getD u 0 + j)) ∈ Iu u := by
    rw [j1]
    refine List.mem_map.2 ⟨(j, iv (psL.getD u 0 + j)), ?_, rfl⟩
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  unfold Iu at h1
  exact (beq_iff _ _).1 (List.mem_filter.1 h1).2

theorem sh6 (x E : Nat) : Nat.shiftLeft x (Nat.mul 6000 E) = x * (Bx ^ Nb) ^ E := by
  have h : ∀ B : Nat, B = 2 ^ 80 → x * 2 ^ (6000 * E) = x * (B ^ 75) ^ E := by
    intro B hB
    rw [hB, ← Nat.pow_mul, ← Nat.pow_mul]
    exact congrArg (fun y => x * 2 ^ y) (by omega)
  exact (Nat.shiftLeft_eq x _).trans (h Bx Bx_eq)

theorem wlv_cons (WL : L4) (K μ x0 x1 : Nat) (x : Nat × Iv) (J : List (Nat × Iv)) : wlv WL K μ x0 x1 (x :: J) =
    (Sr (List.range 9) fun E => Nat.shiftLeft (tbW WL K μ x.2.o0 x.2.o1 x.2.g x.2.h x0 x1 E) (Nat.mul 6000 E)) :: wlv WL K μ x0 x1 J := rfl

theorem tE_eq (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (Q o0 o1 g h x0 x1 e : Nat) :
    tE tb Q o0 o1 g h x0 x1 e = S (List.range 9) fun E => tb o0 o1 g h x0 x1 E * Q ^ E := rfl
theorem tbI_eq (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (i : Iv) (x0 x1 E : Nat) : tbI tb i x0 x1 E = tb i.o0 i.o1 i.g i.h x0 x1 E := rfl

theorem wl0 (Q : Nat) (hQ : ∀ x E, Nat.shiftLeft x (Nat.mul 6000 E) = x * Q ^ E) (φ : Nat → Nat) :
    (Sr (List.range 9) fun E => Nat.shiftLeft (φ E) (Nat.mul 6000 E)) = S (List.range 9) fun E => φ E * Q ^ E := by
  rw [Sr_eq]; simp only [hQ]

theorem wlE (WL : L4) (K μ x0 x1 : Nat) (i : Iv) : (Sr (List.range 9) fun E => Nat.shiftLeft (tbW WL K μ i.o0 i.o1 i.g i.h x0 x1 E) (Nat.mul 6000 E)) =
    tbI (tE (tbW WL K μ) (Bx ^ Nb)) i x0 x1 0 := by
  rw [tbI_eq, tE_eq]
  exact wl0 (Bx ^ Nb) sh6 _

theorem nth_wlv (WL : L4) (K μ x0 x1 : Nat) (a c i : Nat) (hi : i < c) :
    nth (wlv WL K μ x0 x1 (Jr a c)) 0 i = tbI (tE (tbW WL K μ) (Bx ^ Nb)) (iv (a + i)) x0 x1 0 := by
  have h1 : ∀ (J : List (Nat × Iv)) (i : Nat) (h : i < J.length), nth (wlv WL K μ x0 x1 J) 0 i = tbI (tE (tbW WL K μ) (Bx ^ Nb)) (J[i]).2 x0 x1 0 := by
    intro J
    induction J with
    | nil => intro i h; simp at h
    | cons x J ih =>
      intro i h
      cases i with
      | zero =>
        rw [wlv_cons, nth_zero]
        rw [List.getElem_cons_zero]; exact wlE WL K μ x0 x1 x.2
      | succ i => rw [wlv_cons, nth_succ, ih i (by simpa using h), List.getElem_cons_succ]
  have hl : i < (Jr a c).length := by unfold Jr; simpa using hi
  have e : ((Jr a c)[i]).2 = iv (a + i) := by simp [Jr]
  rw [h1 _ i hl, e]

noncomputable def pwl2 (PL : List (List (List (List (List Nat))))) (u b0 b1 x0 x1 E : Nat) : Nat :=
  cnn (Nat.ble (Nat.add b0 b1) u) (pwl PL u b0 b1 x0 x1 E)

theorem pwl2_ok {WL : L4} {K μ : Nat} {CF : List (List (List (List Nat)))} {PL : List (List (List (List (List Nat))))}
    (hC : ∀ u < 17, ∀ b0 < 9, b0 ≤ u → chkCF CF u b0 = true)
    (h : ∀ x0 x1, x0 + x1 < 16 → chkPV WL K μ CF (nth (nth PL [] x0) [] x1) x0 x1 = true)
    (hz : ∀ x0 x1, 16 ≤ x0 + x1 → nth (nth PL [] x0) [] x1 = []) {u b0 b1 : Nat} (hu : u < 17) (h0 : b0 < 9) (h1 : b1 < 13) (x0 x1 : Nat) {E : Nat} (hE : E < 9) :
    pwl2 PL u b0 b1 x0 x1 E = PW (tbW WL K μ) (Iu u) b0 b1 x0 x1 E := by
  obtain ⟨j1, j2, j3, j4⟩ := JL_ok u hu
  have hlim : ∀ j < cnL.getD u 0, (iv (psL.getD u 0 + j)).o0 + (iv (psL.getD u 0 + j)).o1 ≤ 4 ∧ (iv (psL.getD u 0 + j)).g ≤ 4 ∧ (iv (psL.getD u 0 + j)).h ≤ 8 :=
    fun j hj => iv_lim (by omega)
  have hs : ∀ j < cnL.getD u 0, (iv (psL.getD u 0 + j)).s = u := fun j hj => iv_block hu hj
  -- the block in place
  have pl : ∀ (tb : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (E : Nat), PW tb (Iu u) b0 b1 x0 x1 E = PW tb (Jr (psL.getD u 0) (cnL.getD u 0)) b0 b1 x0 x1 E * Bx ^ psL.getD u 0 := by
    intro tb E
    rw [j1]
    unfold PW
    rw [Sr_eq, Sr_eq, S_map, ← S_mul_right]
    apply S_congr; intro x _
    show PWi tb x.2 b0 b1 x0 x1 E * Bx ^ (psL.getD u 0 + x.1) = PWi tb x.2 b0 b1 x0 x1 E * Bx ^ x.1 * Bx ^ psL.getD u 0
    rw [Nat.pow_add, Nat.mul_comm (Bx ^ psL.getD u 0), Nat.mul_assoc]
  unfold pwl2
  rw [cnn_eq (p := b0 + b1 ≤ u) (by rw [show Nat.add b0 b1 = b0 + b1 from rfl, Nat.ble_eq])]
  by_cases hb : b0 + b1 ≤ u
  · rw [ite_eq_left hb]
    unfold pwl
    rw [nth_getD psL]
    by_cases hx : x0 + x1 < 16
    · have h2 := (beq_iff _ _).1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (h x0 x1 hx) u (List.mem_range.2 hu)) b0
        (List.mem_range.2 (by rw [mn_eq]; show b0 < min 9 (u + 1); omega))) b1 (List.mem_range.2 (by rw [mn_eq]; show b1 < min 13 (u - b0 + 1); omega)))
      have h3 := List.all_eq_true.1 (hC u hu b0 h0 (by omega)) b1 (List.mem_range.2 (by rw [mn_eq]; show b1 < min 13 (u - b0 + 1); omega))
      simp only at h3
      rw [h2]
      have hv : Nat.sub (Nat.sub u b0) b1 < 17 := by show u - b0 - b1 < 17; omega
      obtain ⟨_, k2, _, k4⟩ := JL_ok _ hv
      rw [nth_getD JL, k2] at h3 ⊢
      rw [nth_getD JL, j2] at h3
      have h3 : (Nat.ble _ _ && List.all _ _) = true := h3
      rw [Bool.and_eq_true] at h3
      have hlen := Nat.le_of_ble_eq_true h3.1
      rw [show (Jr (psL.getD (Nat.sub (Nat.sub u b0) b1) 0) (cnL.getD (Nat.sub (Nat.sub u b0) b1) 0)).length = cnL.getD (Nat.sub (Nat.sub u b0) b1) 0 by
        unfold Jr; simp] at hlen
      have e : dot (nth (nth (nth CF [] u) [] b0) [] b1) (wlv WL K μ x0 x1 (Jr (psL.getD (Nat.sub (Nat.sub u b0) b1) 0) (cnL.getD (Nat.sub (Nat.sub u b0) b1) 0))) =
          PW (tE (tbW WL K μ) (Bx ^ Nb)) (Jr (psL.getD u 0) (cnL.getD u 0)) b0 b1 x0 x1 0 := by
        rw [dot_eq _ _ _ hlen, PW_cf _ hlim hs]
        have e1 : (S Is fun i' => if i'.s + b0 + b1 = u then cfk (Jr (psL.getD u 0) (cnL.getD u 0)) b0 b1 i' * tbI (tE (tbW WL K μ) (Bx ^ Nb)) i' x0 x1 0 else 0) =
            S Is fun i' => if i'.s = Nat.sub (Nat.sub u b0) b1 then cfk (Jr (psL.getD u 0) (cnL.getD u 0)) b0 b1 i' * tbI (tE (tbW WL K μ) (Bx ^ Nb)) i' x0 x1 0 else 0 := by
          apply S_congr; intro i' _
          by_cases h5 : i'.s + b0 + b1 = u
          · rw [ite_eq_left h5, ite_eq_left (show i'.s = Nat.sub (Nat.sub u b0) b1 by show i'.s = u - b0 - b1; omega)]
          · rw [ite_eq_right h5, ite_eq_right (show ¬ i'.s = Nat.sub (Nat.sub u b0) b1 by show ¬ i'.s = u - b0 - b1; omega)]
        rw [e1, S_block hv fun i' => cfk (Jr (psL.getD u 0) (cnL.getD u 0)) b0 b1 i' * tbI (tE (tbW WL K μ) (Bx ^ Nb)) i' x0 x1 0]
        apply S_congr; intro i hi
        rw [List.mem_range] at hi
        rw [nth_wlv _ _ _ _ _ _ _ _ hi]
        have h6 := List.all_eq_true.1 h3.2 (i, iv (psL.getD (Nat.sub (Nat.sub u b0) b1) 0 + i)) (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
        simp only [beq_iff] at h6
        rw [h6]
      rw [e]
      exact pw_eq _ okIs_ok tbW_lt j1 j3 j4 hE
    · rw [hz x0 x1 (by omega)]
      have e0 : lk3 [] u b0 b1 = 0 := rfl
      rw [e0, pwr_zero, pl, PW_cf _ hlim hs]
      symm
      rw [S_eq_zero, Nat.zero_mul]
      intro i' _
      split
      · unfold tbI; rw [tbW_zero (by omega), Nat.mul_zero]
      · rfl
  · rw [ite_eq_right hb, pl, PW_cf _ hlim hs]
    symm
    rw [S_eq_zero, Nat.zero_mul]
    intro i' _
    exact ite_eq_right (by omega)

end Chess.R5.T.Ex
