import ChessBound.R5Card
import ChessBound.R5TableClass
/-!
# Table of constants, part 7: what the geometry says, and the interface

`TableOK` of `R5Geo` holds for all numbers `f` of facing pairs and all colors of the squares. For the constants `hh` this is false
(`not_TableOK`). `TableOK2` adds what every board satisfies: `f` is at most the number of pawns of each side, and the squares at a
knight's move (and next to `D`'s king) have the color that the geometry gives. `pair_card2` is `pair_card` with this condition.
-/

namespace Chess.R5
open Count T

/-- The colors of the squares with a class. -/
structure Col (l : List Of) : Prop where
  m : ∃ c, ColM c l
  d : ∃ c, ColD c l

/-- The table of constants, for the shapes that occur. -/
def TableOK2 (h : Nat → Nat → Nat → Nat → Nat) (Sc : Nat) : Prop :=
  ∀ (l : List Of) (a b f : Nat), Few l → Col l → good l = true → l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
    NN a b f l * Sc * 64 ^ l.length ≤ h l.length a b f * (l.map fun x => W512 x.m x.d).prod

theorem mcls_h {u : Nat → Nat → Sh} {F R f r : Nat} (h : mcls u F R f r = .h) : absd f F * absd r R = 2 := by
  unfold mcls at h
  by_cases h1 : f = F
  · rw [ite_eq_left h1] at h; repeat' split at h
    all_goals cases h
  · rw [ite_eq_right h1] at h
    split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · split at h
      · rename_i h2; exact h2
      · cases h

theorem col_ofl (u : Nat → Nat → Sh) (F R df dr : Nat) (hD : u df dr ≠ .m) : Col (ofl u F R df dr) := by
  have key : ∀ x ∈ ofl u F R df dr, ∃ p : Nat × Nat, ¬(p.1 = df ∧ p.2 = dr) ∧ x.m = mcls u F R p.1 p.2 ∧ x.d = dcls df dr p.1 p.2 ∧
      x.dark = ((p.1 + p.2) % 2 == 0) := by
    intro x hx
    unfold ofl at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    refine ⟨p, ?_, rfl, rfl, rfl⟩
    rintro ⟨h1, h2⟩; have := (mem_opos hp).2.2; rw [h1, h2] at this; exact hD this
  refine ⟨⟨(F + R) % 2 == 1, ?_⟩, ⟨(df + dr) % 2 == 1, ?_⟩⟩
  · intro x hx h
    obtain ⟨p, _, h1, _, h3⟩ := key x hx
    rw [h1] at h
    have := mul_two (mcls_h h)
    rw [h3, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    unfold absd at this; omega
  · intro x hx
    obtain ⟨p, h0, _, h2, h3⟩ := key x hx
    rw [h2, h3]
    unfold dcls
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · split at h
      · rename_i h4; split at h
        · rename_i h5
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; unfold absd at h4; omega
        · cases h
      · split at h <;> cases h
    · split at h
      · split at h <;> cases h
      · split at h
        · rename_i h4
          have := mul_two h4
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; unfold absd at this; omega
        · cases h
    · split at h
      · rename_i h4; split at h
        · cases h
        · rename_i h5
          rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]; unfold absd at h4; omega
      · split at h <;> cases h

/-- Pairs are at most the pawns of each color. -/
theorem match_le (w : List Bool) (x m : Nat) : (w.foldl mstep (x, m)).2 ≤ m + w.countP (· = false) ∧
    (w.foldl mstep (x, m)).1 + (w.foldl mstep (x, m)).2 ≤ x + m + w.countP (· = true) := by
  induction w generalizing x m with
  | nil => simp
  | cons y w ih =>
    rw [List.foldl_cons, List.countP_cons, List.countP_cons]
    cases y with
    | true =>
      have := ih (x + 1) m
      show _ ≤ m + (w.countP (· = false) + 0) ∧ _ ≤ x + m + (w.countP (· = true) + 1)
      simp only [mstep]; omega
    | false =>
      cases x with
      | zero =>
        have := ih 0 m
        show _ ≤ m + (w.countP (· = false) + 1) ∧ _ ≤ 0 + m + (w.countP (· = true) + 0)
        simp only [mstep]; omega
      | succ x =>
        have := ih x (m + 1)
        show _ ≤ m + (w.countP (· = false) + 1) ∧ _ ≤ x + 1 + m + (w.countP (· = true) + 0)
        simp only [mstep]; omega

theorem pst_pairs (u : Nat → Nat → Sh) (f : Nat) : (pst u f).f ≤ (pst u f).a ∧ (pst u f).f ≤ (pst u f).b := by
  induction f with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ f ih =>
    have h := match_le (wd (colOf u f)) 0 0
    show (pst u f).f + ((wd (colOf u f)).foldl mstep (0, 0)).2 ≤ (pst u f).a + (wd (colOf u f)).countP (· = true) ∧
      (pst u f).f + ((wd (colOf u f)).foldl mstep (0, 0)).2 ≤ (pst u f).b + (wd (colOf u f)).countP (· = false)
    omega

/-- One shape, as `shape_table`. -/
theorem shape_table2 {h : Nat → Nat → Nat → Nat → Nat} {Sc : Nat} (hT : TableOK2 h Sc) {F R df dr : Nat} {b : Board}
    (hb : Pos F R df dr b) :
    NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl (ub b) F R df dr) * (Sc * Ew F R df dr) ≤
      gA (ub b) F R df dr * Hv h (pst (ub b) 8) (Bix (ub b) F R 8) := by
  obtain ⟨hn, hk, hg⟩ := hb
  have hs := shp_board hn hk
  have hlen : (ofl (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl; rw [List.length_map, length_opos]
  have ha : (pst (ub b) 8).a = num b .white .pawn := by rw [pst_a, pawn_sum b .white .w rfl]
  have hb' : (pst (ub b) 8).b = num b .black .pawn := by rw [pst_b, pawn_sum b .black .b rfl]
  have h1 := hn.inv.whitePawns
  have h2 := hn.inv.blackPawns
  have h3 := hn.kcond
  rw [men_sum hn.inv, ← pst_q] at h3
  have hMk : ub b F R ≠ .m := by unfold ub; rw [hk.wk]; simp [shOf]
  have hDk : ub b df dr ≠ .m := by unfold ub; rw [hk.bk]; simp [shOf]
  have ht := hT _ (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
    (few_ofl (ub b) hk.hF hk.hR hk.hdf hk.hdr hMk hDk) (col_ofl _ F R df dr hDk) hg (by rw [hlen]; omega) (by omega) (by omega)
    (pst_pairs _ _).1 (pst_pairs _ _).2
  rw [hlen] at ht
  have hB : Bix (ub b) F R 8 / 8 = offs (ub b) 8 := by
    unfold Bix; have := enc_lt (bord (ub b) F R 8); omega
  have hv : Hv h (pst (ub b) 8) (Bix (ub b) F R 8) = h (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := by
    unfold Hv; rw [hB, ite_eq_left (by omega)]
  rw [hv]
  have hw := gA_64 hs
  generalize NN _ _ _ _ = x at ht ⊢
  generalize h _ _ _ _ = y at ht ⊢
  generalize gA _ _ _ _ _ = g at hw ⊢
  generalize ((ofl (ub b) F R df dr).map fun x => W512 x.m x.d).prod = w at hw ht
  generalize Ew F R df dr = E at hw ⊢
  apply Nat.le_of_mul_le_mul_right (c := 64 ^ offs (ub b) 8) _ (Nat.pow_pos (by decide))
  calc x * (Sc * E) * 64 ^ offs (ub b) 8 = E * (x * Sc * 64 ^ offs (ub b) 8) := by ac_rfl
    _ ≤ E * (y * w) := Nat.mul_le_mul_left _ ht
    _ = (E * w) * y := by ac_rfl
    _ = g * y * 64 ^ offs (ub b) 8 := by rw [← hw]; ac_rfl

/-- The number of boards with given squares of the kings, as `pair_card`. -/
theorem pair_card2 {h : Nat → Nat → Nat → Nat → Nat} {Sc : Nat} (hSc : 0 < Sc) (hT : TableOK2 h Sc) {F R df dr c : Nat}
    (hc : S (List.range 8) (fun s => VF (Hv h) (fileAt F R df dr) 8 ⟨0, 0, 0, 0⟩ s) ≤ c * Ew F R df dr) :
    CardLE (Pos F R df dr) (c / Sc) := by
  classical
  let valid : List (List Sh) → Bool := fun l => decide (∃ b, Pos F R df dr b ∧ cols (ub b) = l)
  let lt : List (List Sh) → List (List Piece) := fun l => pi ((ofl (ofCols l) F R df dr).map fun _ => Lt)
  let ok : List (List Sh) → List Piece → Bool := fun l τ =>
    okL (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl (ofCols l) F R df dr) τ
  let L : List (List (List Sh) × List Piece) := (pi (List.replicate 8 Cols)).flatMap fun l => (lt l).map fun τ => (l, τ)
  have hcols : ∀ (b : Board), Pos F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ofl (ofCols (cols (ub b))) F R df dr = ofl (ub b) F R df dr := fun b hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.2.1.hF hb.2.1.hR⟩
  have h1 : CardLE (Pos F R df dr) (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (cols (ub b), tau b)) (fun x => valid x.1 && ok x.1 x.2) ?_ ?_
    · intro x y _ _ hxy
      exact code_inj (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    · intro b hb
      obtain ⟨e1, e2⟩ := hcols b hb
      refine ⟨?_, ?_⟩
      · simp only [L, List.mem_flatMap, List.mem_map]
        refine ⟨_, cols_mem _, _, ?_, rfl⟩
        simp only [lt]; rw [e2]; exact tau_mem F R df dr
      · simp only [Bool.and_eq_true, valid, ok, decide_eq_true_eq]
        refine ⟨⟨b, hb, rfl⟩, ?_⟩
        rw [e1, e2]; exact okL_board hb.1 hb.2.1
  refine h1.mono (fun _ h => h) ?_
  rw [Nat.le_div_iff_mul_le hSc]
  apply Nat.le_of_mul_le_mul_right (c := Ew F R df dr) _ (Ew_pos F R df dr)
  refine Nat.le_trans ?_ hc
  have h2 : (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) * Sc * Ew F R df dr =
      S (pi (List.replicate 8 Cols)) fun l => if valid l = true then
        NN (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl (ofCols l) F R df dr) * (Sc * Ew F R df dr)
        else 0 := by
    rw [Nat.mul_assoc, ← S_mul_right]
    simp only [L]
    rw [S_flatMap]
    apply S_congr; intro l _
    rw [S_map]
    by_cases hv : valid l = true
    · simp only [hv, Bool.true_and, ite_true]
      rw [S_mul_right]; rfl
    · have hv : valid l = false := by simpa using hv
      simp [hv, S_zero]
  rw [h2]
  refine shapes_le F R df dr (Hv h) valid _ fun l _ hv => ?_
  obtain ⟨b, hb, rfl⟩ := of_decide_eq_true hv
  refine ⟨ub b, rfl, shp_board hb.1 hb.2.1, ?_⟩
  obtain ⟨e1, e2⟩ := hcols b hb
  rw [e1, e2]
  exact shape_table2 hT hb

end Chess.R5
