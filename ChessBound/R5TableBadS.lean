import ChessBound.R5TableBad
/-!
# The bad shapes, part 2: the sum over all pairs of kings

`badF f`: bound for the boards with a bad shape and `M`'s king on file `f`, `D`'s king on files a to d.
-/

namespace Chess.R5
open Count T

set_option exponentiation.threshold 10000000

/-! ## Products of generating functions -/

/-- Bases of the digits. -/
def XX : Nat := 2 ^ 80

theorem S_pi_prod {α β : Type} (x : Nat) (l : List α) (A : α → List β) (e : α → β → Nat) :
    S (pi (l.map A)) (fun o => x ^ S (l.zip o) fun y => e y.1 y.2) = (l.map fun i => S (A i) fun w => x ^ e i w).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, S_pi_cons, List.map_cons, List.prod_cons, ← ih, ← S_mul_right]
    apply S_congr; intro w _
    rw [← S_mul_left]
    apply S_congr; intro o _
    rw [List.zip_cons_cons, S_cons, Nat.pow_add]

noncomputable def segA (c : Nat × Nat → Nat) (cs : List (Nat × Nat)) : Nat :=
  List.rec 1 (fun p _ ih => Nat.rec ih (fun k _ => Nat.add ih (Nat.shiftLeft ih (Nat.mul 80 (Nat.succ k)))) (c p)) cs

theorem segA_cons (c : Nat × Nat → Nat) (p : Nat × Nat) (cs : List (Nat × Nat)) :
    segA c (p :: cs) = if c p = 0 then segA c cs else segA c cs + XX ^ c p * segA c cs := by
  show (Nat.rec (segA c cs) (fun k _ => Nat.add (segA c cs) (Nat.shiftLeft (segA c cs) (Nat.mul 80 (Nat.succ k)))) (c p) : Nat) = _
  cases c p with
  | zero => rfl
  | succ k =>
    rw [ite_eq_right (by omega)]
    show segA c cs + (segA c cs) <<< (80 * (k + 1)) = _
    rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm (segA c cs)]; rfl

theorem segA_eq (c : Nat × Nat → Nat) (cs : List (Nat × Nat)) : S (pi (cs.map (alph c))) (fun w => XX ^ eS c cs w) = segA c cs := by
  unfold eS
  rw [S_pi_prod XX cs (alph c) fun p b => if b = true then c p else 0]
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    rw [List.map_cons, List.prod_cons, ih, segA_cons]
    unfold alph
    by_cases h : c p = 0
    · rw [ite_eq_left h, ite_eq_left h]; simp
    · rw [ite_eq_right h, ite_eq_right h]; simp [Nat.add_mul]

/-- With one more factor for the words that are not empty. -/
theorem segB_eq (c : Nat × Nat → Nat) (cs : List (Nat × Nat)) :
    S (pi (cs.map (alph c))) (fun w => XX ^ (eS c cs w + if w.any id = true then 1 else 0)) + XX = XX * segA c cs + 1 := by
  induction cs with
  | nil => simp [eS]; rw [Nat.add_comm, show segA c [] = 1 from rfl, Nat.mul_one]
  | cons p cs ih =>
    rw [List.map_cons, S_pi_cons, segA_cons]
    have h0 : (S (pi (cs.map (alph c))) fun w => XX ^ (eS c (p :: cs) (false :: w) + if (false :: w).any id = true then 1 else 0)) =
        S (pi (cs.map (alph c))) (fun w => XX ^ (eS c cs w + if w.any id = true then 1 else 0)) := by
      apply S_congr; intro w _; simp [eS]
    have h1 : (S (pi (cs.map (alph c))) fun w => XX ^ (eS c (p :: cs) (true :: w) + if (true :: w).any id = true then 1 else 0)) =
        XX * (XX ^ c p * segA c cs) := by
      rw [← segA_eq, ← S_mul_left, ← S_mul_left]
      apply S_congr; intro w _
      simp only [eS, List.zip_cons_cons, S_cons, ite_true, List.any_cons, id, Bool.true_or]
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl
    unfold alph at h0 h1 ⊢
    by_cases h : c p = 0
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [S_cons, S_nil, Nat.add_zero]
      rw [h0]; exact ih
    · rw [ite_eq_right h, ite_eq_right h]
      simp only [S_cons, S_nil, Nat.add_zero]
      rw [h0, h1, Nat.mul_add]
      unfold alph at ih
      omega

noncomputable def segP (c : Nat × Nat → Nat) (F R i : Nat) : Nat :=
  Bool.rec (segA c (segF F R i)) (Nat.sub (Nat.add (Nat.mul XX (segA c (segF F R i))) 1) XX) (Nat.blt i 8)

theorem segP_eq (c : Nat × Nat → Nat) (F R i : Nat) :
    S (pi ((segF F R i).map (alph c))) (fun w => XX ^ eT c F R i w) = segP c F R i := by
  unfold segP eT
  cases h : Nat.blt i 8 with
  | false => simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]; exact segA_eq _ _
  | true =>
    simp only [Bool.true_and]
    have := segB_eq c (segF F R i)
    show _ = XX * segA c (segF F R i) + 1 - XX
    omega

noncomputable def pairW (F R df dr : Nat) : Nat :=
  List.rec 1 (fun i _ ih => Nat.mul (segP (ce F R df dr) F R i) ih) (List.range 9)

theorem pairW_eq (F R df dr : Nat) :
    S (Ow (ce F R df dr) F R) (fun o => XX ^ eO (ce F R df dr) F R o) = pairW F R df dr := by
  unfold Ow eO pairW
  rw [S_pi_prod XX (List.range 9) (fun i => pi ((segF F R i).map (alph (ce F R df dr)))) (eT (ce F R df dr) F R)]
  simp only [segP_eq]
  generalize List.range 9 = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih]; rfl

theorem Ow_card (c : Nat × Nat → Nat) (F R : Nat) : S (Ow c F R) (fun _ => 1) ≤ 2 ^ 64 := by
  have h1 : ∀ cs : List (Nat × Nat), S (pi (cs.map (alph c))) (fun _ => 1) ≤ 2 ^ cs.length := by
    intro cs
    induction cs with
    | nil => simp
    | cons p cs ih =>
      rw [List.map_cons, S_pi_cons, S_const, List.length_cons, Nat.pow_succ, Nat.mul_comm]
      refine Nat.mul_le_mul ih ?_
      unfold alph; split <;> simp
  have h2 : ∀ l : List Nat, S (pi (l.map fun i => pi ((segF F R i).map (alph c)))) (fun _ => 1) ≤ 2 ^ S l fun i => (segF F R i).length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, S_pi_cons, S_const, S_cons, Nat.pow_add]
      refine Nat.mul_le_mul ?_ ih
      have := h1 (segF F R i)
      rwa [S_const, Nat.mul_one] at this
  have h3 : (S (List.range 9) fun i => (segF F R i).length) = 64 := by
    have := S_segs F R fun _ => 1
    simp only [S_const, Nat.mul_one] at this
    rw [this]; decide
  have := h2 (List.range 9)
  rw [h3] at this; exact this

/-! ## The pawns -/

noncomputable def P1 : Nat := S Pc fun c => XX ^ ky c
noncomputable def P8 : Nat := P1 ^ 8

/-- Numbers with at most 8 pawns of each color. -/
def ks : List Nat := (List.range 21609).filter fun k => Nat.ble (k % 49) 8 && Nat.ble (k / 49 % 49) 8

theorem Pw_eq (G : Nat → Nat) (hG : ∀ k, ¬(k % 49 ≤ 8 ∧ k / 49 % 49 ≤ 8 ∧ k / 2401 ≤ 8) → G k = 0) :
    S Pw (fun P => G (S P ky)) = S ks fun k => P8 / XX ^ k % XX * G k := by
  have e1 : P8 = S Pw fun P => 1 * XX ^ S P ky := by
    have : ∀ n, S (pi (List.replicate n Pc)) (fun P => XX ^ S P ky) = P1 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, S_pi_cons, Nat.pow_succ, ← ih, Nat.mul_comm]
        unfold P1
        rw [← S_mul_right]
        apply S_congr; intro c _
        rw [← S_mul_left]
        apply S_congr; intro P _
        rw [S_cons, Nat.pow_add]
    unfold P8 Pw; rw [← this]; simp only [Nat.one_mul]
  have e2 : S Pw (fun _ => 1) < XX := by
    have h6 : S Pc (fun _ => 1) = 729 := by decide +kernel
    have : ∀ n, S (pi (List.replicate n Pc)) (fun _ => 1) = 729 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ, S_pi_cons, Nat.pow_succ]; simp only [ih]
        rw [S_const]
        have h7 := h6; rw [S_const, Nat.mul_one] at h7
        rw [h7, Nat.mul_comm]
    unfold Pw; rw [this]; decide
  have h1 := S_group Pw ks (List.nodup_range.filter _) (fun P => S P ky) (fun _ => 1) G (fun P _ => by
    by_cases h : S P ky ∈ ks
    · exact .inl h
    · right
      rw [hG, Nat.mul_zero]
      intro h2
      apply h
      unfold ks
      rw [List.mem_filter, Bool.and_eq_true]
      exact ⟨List.mem_range.2 (by omega), Nat.ble_eq_true_of_le h2.1, Nat.ble_eq_true_of_le h2.2.1⟩)
  simp only [Nat.one_mul] at h1
  rw [h1]
  apply S_congr; intro k _
  rw [e1, S_digit Pw (fun _ => 1) (fun P => S P ky) XX k e2]

/-- Letters and placements of the pawns together, for `n` officers. -/
def hL : List Nat := [49095495585283107, 441859460267547963, 3568791372234846057, 27681564999739202526, 206518392388347305232, 1465170481893127876728, 9793933238822892670368, 60427355636643809938658, 322033733140552907808289, 1421609421286869543481229, 5117472515696808763851537, 15137452733155442232596709, 37389043080348957666158845, 78162349738616823699647084, 139099720128402203044740270, 212032842828418603401524506, 276478367928055397896545280, 307447963101839904372636733, 289729742444670464866480221, 229217231034438975540936998, 150504598149434206961731911, 80699351229865691641631774, 34849314457351887739692591, 11978979005725196945420961, 3192174553731290529659555, 595033462241987456701538, 56144428184643561908177, 0, 0, 0, 0]

noncomputable def chkH : Bool := (List.range 31).all fun n => Nat.beq (nth hL 0 n)
  (Sr ks fun k => Nat.rec 0 (fun g _ => Nat.mul (Nat.land (Nat.shiftRight P8 (Nat.mul 80 k)) (XX - 1)) (Nat.succ g)) (Gk n k))

theorem hL_ok (h : chkH = true) (n : Nat) : (S Pw fun P => Gk n (S P ky)) = if n < 31 then nth hL 0 n else 0 := by
  by_cases hn : n < 31
  · rw [ite_eq_left hn]
    have h1 := List.all_eq_true.1 h n (List.mem_range.2 hn)
    rw [beq_iff] at h1
    rw [h1, Sr_eq, Pw_eq (Gk n) fun k hk => by unfold Gk; exact ite_eq_right (by omega)]
    generalize P8 = x
    apply S_congr; intro k _
    cases Gk n k with
    | zero => rfl
    | succ g =>
      show _ = ((x >>> (80 * k)) &&& (2 ^ 80 - 1)) * (g + 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]; rfl
  · rw [ite_eq_right hn]
    apply S_eq_zero; intro P _
    unfold Gk; exact ite_eq_right (by omega)

/-! ## Pairs of kings -/

/-- Squares of `D`'s king on files a to d, not next to `M`'s king on `(F, R)`. -/
def prs (F R : Nat) : List (Nat × Nat) := ((List.range 4).flatMap fun df => (List.range 8).map fun dr =>
  (df, dr)).filter fun p => !(Nat.ble (absd F p.1) 1 && Nat.ble (absd R p.2) 1)

noncomputable def WFk (F R : Nat) : Nat := Sr (prs F R) fun p => pairW F R p.1 p.2

/-- Sum of the digits with their values. -/
noncomputable def valW (x : Nat) : Nat := Sr (List.range 31) fun n => Nat.mul (nth hL 0 n) (Sr (List.range Zz) fun e =>
  cnd1 (Nat.blt n e) (Nat.land (Nat.shiftRight x (Nat.mul 80 (Nat.add (Nat.mul Zz n) e))) (XX - 1)))

theorem dig_land (x k : Nat) : Nat.land (Nat.shiftRight x (Nat.mul 80 k)) (XX - 1) = x / XX ^ k % XX := by
  have h : Nat.land (Nat.shiftRight x (Nat.mul 80 k)) (XX - 1) = (x >>> (80 * k)) &&& (2 ^ 80 - 1) := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]; rfl

theorem valW_ok (h : chkH = true) (F R : Nat) :
    (S (prs F R) fun p => S (Ow (ce F R p.1 p.2) F R) fun o => S Pw fun P => Psi (eO (ce F R p.1 p.2) F R o) (S P ky)) =
      valW (WFk F R) := by
  let ψ : Nat → Nat := fun j => if j / Zz < j % Zz then (if j / Zz < 31 then nth hL 0 (j / Zz) else 0) else 0
  have e1 : ∀ j, (S Pw fun P => Psi j (S P ky)) = ψ j := by
    intro j
    unfold Psi
    by_cases hj : j / Zz < j % Zz
    · simp only [ite_eq_left hj, ψ]; exact hL_ok h _
    · simp only [ite_eq_right hj, ψ, S_zero]
  simp only [e1]
  let L : List Nat := (prs F R).flatMap fun p => (Ow (ce F R p.1 p.2) F R).map fun o => eO (ce F R p.1 p.2) F R o
  have e2 : (S (prs F R) fun p => S (Ow (ce F R p.1 p.2) F R) fun o => ψ (eO (ce F R p.1 p.2) F R o)) = S L fun j => 1 * ψ j := by
    simp only [L, Nat.one_mul]; rw [S_flatMap]; apply S_congr; intro p _; rw [S_map]
  have e3 : WFk F R = S L fun j => 1 * XX ^ j := by
    unfold WFk
    rw [Sr_eq]
    simp only [L, Nat.one_mul]; rw [S_flatMap]; apply S_congr; intro p _; rw [S_map, pairW_eq]
  have e4 : S L (fun _ => 1) < XX := by
    simp only [L]
    rw [S_flatMap]
    refine Nat.lt_of_le_of_lt (S_le_const _ _ (2 ^ 64) fun p _ => by rw [S_map]; exact Ow_card _ _ _) ?_
    have : (prs F R).length ≤ 32 := by
      unfold prs
      refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [List.length_flatMap]; simp; decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ this) (by decide)
  rw [e2, S_group L (List.range (Zz * 31)) List.nodup_range (fun j => j) (fun _ => 1) ψ]
  · rw [S_range_mul]
    unfold valW
    rw [Sr_eq]
    apply S_congr; intro n hn
    rw [List.mem_range] at hn
    show _ = nth hL 0 n * _
    rw [Sr_eq, ← S_mul_left]
    apply S_congr; intro e he
    rw [List.mem_range] at he
    have a1 : (Zz * n + e) / Zz = n := by unfold Zz at *; omega
    have a2 : (Zz * n + e) % Zz = e := by unfold Zz at *; omega
    simp only [ψ]
    rw [a1, a2, ite_eq_left hn]
    rw [cnd1_eq (n < e) _ (by rw [Nat.blt_eq]), dig_land]
    by_cases hb : n < e
    · rw [ite_eq_left hb, ite_eq_left hb, Nat.mul_comm]
      have h5 : WFk F R / XX ^ Nat.add (Nat.mul Zz n) e % XX = S L fun j => if j = Nat.add (Nat.mul Zz n) e then 1 else 0 := by
        rw [e3, S_digit L (fun _ => 1) (fun j => j) XX _ e4]
      rw [h5]; rfl
    · rw [ite_eq_right hb, ite_eq_right hb, Nat.mul_zero, Nat.mul_zero]
  · intro j _
    by_cases hj : j < Zz * 31
    · exact .inl (List.mem_range.2 hj)
    · right
      simp only [ψ]
      have : ¬ j / Zz < 31 := by unfold Zz at *; omega
      rw [ite_eq_right this]; simp

/-! ## All pairs -/

/-- Boards in normal form with `D`'s king on files a to d and a bad shape. -/
def BadHalf (b : Board) : Prop := Nrm b ∧ ∃ F R df dr, df < 4 ∧ Kg b F R df dr ∧ good (ofl (ub b) F R df dr) = false

theorem bad_half (hN : PlainOK) (h : chkH = true) (v : Nat → Nat → Nat) (hv : ∀ F < 8, ∀ R < 8, valW (WFk F R) ≤ v F R) :
    CardLE BadHalf (S (List.range 8) fun F => S (List.range 8) (v F)) := by
  have h1 : ∀ F ∈ List.range 8, ∀ R ∈ List.range 8, CardLE (fun b => ∃ p ∈ prs F R, BadP F R p.1 p.2 b) (v F R) := by
    intro F hF R hR
    refine (CardLE.exists_mem (P := fun (p : Nat × Nat) b => BadP F R p.1 p.2 b) (prs F R) _ fun p _ =>
      pair_bad hN F R p.1 p.2).mono (fun _ h => h) ?_
    rw [valW_ok h F R]; exact hv F (List.mem_range.1 hF) R (List.mem_range.1 hR)
  refine (CardLE.exists_mem (List.range 8) _ fun F hF => CardLE.exists_mem (List.range 8) (v F) (h1 F hF)).mono ?_ (Nat.le_refl _)
  rintro b ⟨hn, F, R, df, dr, h4, hk, hg⟩
  refine ⟨F, List.mem_range.2 hk.hF, R, List.mem_range.2 hk.hR, (df, dr), ?_, hn, hk, hg⟩
  unfold prs
  rw [List.mem_filter]
  constructor
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨df, h4, dr, hk.hdr, rfl⟩
  · have := not_beside hn hk
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases h5 : absd F df ≤ 1
    · right
      cases h6 : Nat.ble (absd R dr) 1 with
      | false => rfl
      | true => exact absurd ⟨h5, Nat.le_of_ble_eq_true h6⟩ this
    · left
      cases h6 : Nat.ble (absd F df) 1 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true h6) h5

end Chess.R5
