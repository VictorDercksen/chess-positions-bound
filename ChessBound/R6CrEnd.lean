import ChessBound.R6CrDat
import ChessBound.R6FinT
/-!
# Castling: from the rows to the statement `TabR`

`Tab3W` is `Tab3` of `R7Pairs` with the weights `wtR` (56, 60 of 64 at `D`'s king) in `TabR` instead of `wt62` (49, 56): with those the statement is false
for the factors of `R7Cfg` (three officers with class `n` at `M`'s king and `o` at `D`'s, one rook of `D`, `tm = 5`, `td = 1`).
-/

namespace Chess.R5.T.Typ.Cr
open Count Cf
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

/-- Factor. -/
def facK (L : List (List (List Nat))) (nw nb n : Nat) : Nat := ((L.getD nw []).getD nb []).getD n 0

def Tab3W (lo hi : Nat) (L : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → ∀ nw < 3, ∀ nb < 3, 0 < nw + nb → TabR tm td nw nb fun n a b f => facK L nw nb n * c n a b f

/-- What is needed of the rooks of `M`. -/
structure MOk (r : Nat) : Prop where
  p0 : chkP0 (tMr r) = true
  mo : chkMonoP (tMr r) = true
  f : ∀ F < 16, chkF (cfP (tMr r)) F = true
  s : ∀ u < 17, chkUr r true 1 5 (limS (tMr r)) u = true

/-- What is needed of the rooks of `D`. -/
structure DOk (r : Nat) : Prop where
  p2 : ∀ (κ : Fl → Nat) (x : Fl) (e : Nat), x ≠ .n → Lim (bump x κ) → e ≤ 8 → liftK (gw (tDr r)) (bump x κ) e ≤ liftK (gw (tDr r)) (bump .n κ) e
  D : ∀ (X : List Of) (E : Nat) (c : Bool), E ≤ 8 → (∀ x ∈ X, x.m = .h → x.dark = c) → Lim (km (X.map fl2)) →
    wdN r E X ≤ S (List.range (E + 1)) (liftK (gw (tDr r)) (km (X.map fl2)))

theorem dOk0 : DOk 0 := ⟨tb.p2, fun X E c hE h hL => by
  have h1 : wdN 0 E X = wdx E X := by
    unfold wdN wdx
    apply S_congr; intro v _
    have := ex1_rk (X.zip v) []
    simp only [List.map_nil, List.append_nil, List.length_nil] at this
    rw [this]
  rw [h1]
  exact tb.D X E c hE h hL⟩

theorem dOk_of {r : Nat} (hr : r ≤ 2) (hl : (tDr r).length = 16) (hF : ∀ F < 16, chkF (gw (tDr r)) F = true)
    (hs : ∀ u < 17, chkUr r false 0 5 (limN (tDr r)) u = true) : DOk r :=
  ⟨fun κ x E hx hL hE => chkF_ok (fun F k E h => gw_16 hl F k E h) hF κ x E hx hL hE, wdN_ok hr hs⟩

theorem nth_tlU {n : Nat} (hn : n < 27) : nth tlU [] n = nth Cf.tlX [] n ++ nth Cf.tlE [] n := by
  unfold tlU; exact nth_map _ _ hn _ _

theorem facR_eq {nw nb tm td : Nat} (n : Nat) (htd : td < 6) : nth (nth (nth (facR nw nb) [] (R6.grp6 tm)) [] td) 0 n = facK (if td < 3 then rkE else rkI) nw nb n := by
  unfold facR facK
  have h : R6.grp6 tm = 0 ∨ R6.grp6 tm = 1 ∨ R6.grp6 tm = 2 := by unfold R6.grp6; split; omega; split <;> omega
  simp only [← nth_getD]
  rcases h with h | h | h <;> rw [h] <;> rcases td_cases htd with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem qR_eq {nw nb td : Nat} (h : td < 6) (c : Fl) : qC (cR nw nb) td c = wDR c := by
  rcases td_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases c <;> rfl

theorem bad_numR (e : Nat) (he : 1 ≤ e) : 16 * 64 ^ e ≤ (16 + 3 * 2 ^ e) * 56 ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  clear he
  cases d with
  | zero => decide
  | succ d =>
    induction d with
    | zero => decide
    | succ d ih =>
      rw [Nat.pow_succ 64, Nat.pow_succ 56, Nat.pow_succ 2]
      have h1 : 16 * 64 ^ (d + 1 + 1) * 64 ≤ (16 + 3 * 2 ^ (d + 1 + 1)) * 56 ^ (d + 1 + 1) * 64 := Nat.mul_le_mul_right _ ih
      have h2 : (16 + 3 * 2 ^ (d + 1 + 1)) * 64 ≤ (16 + 3 * (2 ^ (d + 1 + 1) * 2)) * 56 := by
        have : 4 ≤ 2 ^ (d + 1 + 1) := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      calc 16 * (64 ^ (d + 1 + 1) * 64) = 16 * 64 ^ (d + 1 + 1) * 64 := by ac_rfl
        _ ≤ (16 + 3 * 2 ^ (d + 1 + 1)) * 56 ^ (d + 1 + 1) * 64 := h1
        _ = 56 ^ (d + 1 + 1) * ((16 + 3 * 2 ^ (d + 1 + 1)) * 64) := by ac_rfl
        _ ≤ 56 ^ (d + 1 + 1) * ((16 + 3 * (2 ^ (d + 1 + 1) * 2)) * 56) := Nat.mul_le_mul_left _ h2
        _ = _ := by ac_rfl

theorem _root_.Chess.R5.T.Typ.Dr.NNR {l l' : List Of} (h : Dr l l') (a b f : Nat) (rk : List (Of × Piece)) : Cr.NNR a b f l rk ≤ Cr.NNR a b f l' rk := by
  unfold Cr.NNR
  rw [h.maps]
  apply S_mono; intro τ hτ
  have l1 : τ.length = l'.length := by have := length_of_mem_pi hτ; rw [List.length_map] at this; rw [this, h.len]
  have z1 : (l ++ rk.map (·.1)).zip (τ ++ rk.map (·.2)) = l.zip τ ++ (rk.map (·.1)).zip (rk.map (·.2)) := List.zip_append (by rw [l1, h.len])
  have z2 : (l' ++ rk.map (·.1)).zip (τ ++ rk.map (·.2)) = l'.zip τ ++ (rk.map (·.1)).zip (rk.map (·.2)) := List.zip_append l1.symm
  apply ite_le_ite
  unfold okL
  dsimp only
  rw [z1, z2]
  have hl : (l'.zip τ).length = (l.zip τ).length := by rw [List.length_zip, List.length_zip, h.len]
  simp only [h.exL τ, List.length_append, h.len, List.all_append, List.countP_append, Bool.and_eq_true]
  rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨⟨⟨⟨⟨?_, h1.2⟩, ?_⟩, h3⟩, h4⟩, h5⟩
  · have h1 := h1.1
    rw [all_countP (fun y : Of × Piece => decide (y.2.color = .black) && hits y.1.m y.2.kind)] at h1 ⊢
    rw [(h.zip τ).1 fun m _ p => decide (p.color = .black) && hits m p.kind]; exact h1
  · exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.add_le_add_right (h.zip τ).2 _) (Nat.le_of_ble_eq_true h2))

/-- Shapes that are good without regard to colors. -/
theorem r_good {nw nb : Nat} (hnw : nw ≤ 2) (hnb : nb ≤ 2) (hM : MOk nw) (hD : DOk nb) (hR : Rows (tDr nb) tlU (cR nw nb))
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) {l : List Of} {rw rb : List Bool} {c : Bool} {a b f : Nat} (hF : R6.Few6 tm td l)
    (hC : R6.Col6 c l) (e1 : rw.length = nw) (e2 : rb.length = nb) (h30 : l.length + (nw + nb) + a + b ≤ 30) (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b)
    (hg : R6.dbl6 l ≤ R6.fre6 l) :
    NNR a b f l (rkL rw rb) * (2 ^ 20 * 512 ^ l.length) ≤
      facK (if td < 3 then rkE else rkI) nw nb (l.length + (nw + nb)) * R6.c6N td (l.length + (nw + nb)) a b f * wtR l := by
  obtain ⟨c', hc'⟩ := hC.m
  have h1 := NNR_le a b f l rw rb ha hb
  rw [e1, e2] at h1
  by_cases hG : 2 * a + 2 * b + (l.length + (nw + nb)) ≤ 38 + f
  · rw [ite_eq_left hG] at h1
    have ok : ∀ n, n < 27 → (nth tlU [] n).all (fun t => okE t.1) = true := fun n hn => by
      rw [nth_tlU hn, List.all_append, Cf.tl_okE (Cf.tlX_all n hn), Cf.tl_okE (Cf.tlE_all n hn)]; rfl
    by_cases hs : l.length + (nw + nb) ≤ 14 + (38 + f - (2 * a + 2 * b + (l.length + (nw + nb))))
    · have hn : l.length + (nw + nb) < 27 := by omega
      have h2 := cert_mainr (r := nb) (μM := nw) (c := cR nw nb) hnb rfl hM.p0 hM.mo (tp_ok hM.p0 hM.mo hM.f hD.p2) hR htm htd hF hg (α := 1) (β := 1) (W := wmN nw)
        (fun X E hX hE hL => by rw [Nat.one_mul, Nat.one_mul]; exact wmN_ok hnw hM.s X E c (cd_mem hC hX) hE hL)
        (fun X E h => wmN_small hnw h) (fun Y E hY hE hL => hD.D Y E c' hE (fun x hx => hc' x (hY x hx)) hL)
        (a := a) (b := b) (f := f) h30 ha hb hfa hfb hG (K := R6.c6N td (l.length + (nw + nb)) a b f) (ok _ hn) (fun _ => by
          show ∃ t ∈ nth tlU [] (l.length + (nw + nb)), _
          rw [nth_tlU hn]
          have key : ∀ {tl : Cf.TL} {ex : Bool}, Cf.chkTl tl ex (l.length + (nw + nb)) = true → Cf.exB (l.length + (nw + nb)) a b f = ex →
              ∃ t ∈ nth tl [] (l.length + (nw + nb)), (if td < 3 then t.2.1 else t.2.2) ≤ R6.c6N td (l.length + (nw + nb)) a b f ∧
                covL (8 - a) (38 + f - (2 * a + 2 * b + (l.length + (nw + nb)))) t.1 0 (min (8 - b) (38 + f - (2 * a + 2 * b + (l.length + (nw + nb)))) + 1) = true := by
            intro tl ex h hx
            obtain ⟨t, ht, c1, c2, c3⟩ := Cf.tl_cov h ha hb hfa hfb h30 hG hs hx
            exact ⟨t, ht, by rw [Cf.c6_eq]; split <;> assumption, c3⟩
          cases hx : Cf.exB (l.length + (nw + nb)) a b f with
          | false => obtain ⟨t, ht, h⟩ := key (Cf.tlX_all _ hn) hx; exact ⟨t, List.mem_append_left _ ht, h⟩
          | true => obtain ⟨t, ht, h⟩ := key (Cf.tlE_all _ hn) hx; exact ⟨t, List.mem_append_right _ ht, h⟩)
      have e3 : wG R6.wM (qC (cR nw nb) td) (l.map fl2) = wtR l := by
        rw [wG_fl2]; unfold wtR; congr 1; apply List.map_congr_left; intro x _; rw [qR_eq htd]
      rw [e3] at h2
      have e4 : nth (nth (nth (cR nw nb).fac [] (R6.grp6 tm)) [] td) 0 (l.length + (cR nw nb).μ) = facK (if td < 3 then rkE else rkI) nw nb (l.length + (nw + nb)) :=
        facR_eq _ htd
      rw [e4, Nat.one_mul, Nat.one_mul] at h2
      refine Nat.le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h2 (Nat.le_of_eq ?_)))
      · show _ * (2 ^ 20 * 512 ^ l.length) = _ * (1 * 2 ^ 20 * (8 * 64) ^ l.length)
        rw [Nat.one_mul]; rfl
      · show R6.c6N td (l.length + (nw + nb)) a b f * (1 * _ * _) = _
        rw [Nat.one_mul]; ac_rfl
    · rw [SPr_zero (μ := nw) hnb (fun X E h => wmN_small hnw h) (Nat.min_le_right _ _) (by omega)] at h1
      rw [Nat.le_zero.1 h1, Nat.zero_mul]; exact Nat.zero_le _
  · rw [ite_eq_right hG] at h1
    rw [Nat.le_zero.1 h1, Nat.zero_mul]; exact Nat.zero_le _

theorem wDR_lo (c : Fl) : 56 ≤ wDR c := by cases c <;> decide

theorem col_drp {c : Bool} {l l' : List Of} (h : Dr l l') (hC : R6.Col6 c l) : R6.Col6 c l' := h.col hC

theorem r_all {nw nb : Nat} (hnw : nw ≤ 2) (hnb : nb ≤ 2) (hM : MOk nw) (hD : DOk nb) (hR : Rows (tDr nb) tlU (cR nw nb))
    {tm td : Nat} (htm : tm < 6) (htd : td < 6) :
    TabR tm td nw nb fun n a b f => facK (if td < 3 then rkE else rkI) nw nb n * R6.c6N td n a b f := by
  intro l rw rb c a b f hF hC e1 e2 h30 ha hb hfa hfb
  show _ ≤ facK (if td < 3 then rkE else rkI) nw nb (l.length + (nw + nb)) * R6.c6N td (l.length + (nw + nb)) a b f * _ * _
  by_cases hg : R6.dbl6 l ≤ R6.fre6 l
  · have h := r_good hnw hnb hM hD hR htm htd hF hC e1 e2 h30 ha hb hfa hfb hg
    rw [show R6.bad6 l = 0 from ite_eq_left hg]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right 16 h)
    ac_rfl
  · rw [show R6.bad6 l = 2 ^ (R6.dbl6 l - R6.fre6 l) from ite_eq_right hg]
    obtain ⟨h1, h2, h3, h4⟩ := drp_ok (R6.dbl6 l - R6.fre6 l) l (Nat.sub_le _ _) R6.wM wDR 56 wDR_lo
    have h := r_good hnw hnb hM hD hR htm htd (h1.few hF) (col_drp h1 hC) e1 e2 (by rw [h1.len]; exact h30) ha hb hfa hfb (by omega)
    rw [h1.len] at h
    have := comb (s := 16) (h1.NNR a b f (rkL rw rb)) h h4 (bad_numR _ (by omega)) (Nat.pow_pos (by decide))
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    ac_rfl

/-- All pairs. -/
theorem tab3_of {lo hi : Nat} {L : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (hhi : hi ≤ 6)
    (hL : ∀ td, lo ≤ td → td < hi → (if td < 3 then rkE else rkI) = L ∧ R6.c6N td = c) (hM : ∀ r ≤ 2, MOk r) (hD : ∀ r ≤ 2, DOk r)
    (hR : ∀ nw ≤ 2, ∀ nb ≤ 2, 0 < nw + nb → Rows (tDr nb) tlU (cR nw nb)) : Tab3W lo hi L c := by
  intro tm htm td h1 h2 nw hnw nb hnb h0
  obtain ⟨e1, e2⟩ := hL td h1 h2
  have h := r_all (Nat.le_of_lt_succ hnw) (Nat.le_of_lt_succ hnb) (hM nw (by omega)) (hD nb (by omega)) (hR nw (by omega) nb (by omega) h0) htm (show td < 6 by omega)
  rw [e1, e2] at h
  exact h

end Chess.R5.T.Typ.Cr
