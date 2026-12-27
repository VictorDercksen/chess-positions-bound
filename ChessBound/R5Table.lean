import ChessBound.R5TableC30
import ChessBound.R5TableChkS
import ChessBound.R5TableCol
/-!
# Table of constants, part 8: the result

`table_ok : TableOK2 hh Sc`, and `pair_card_hh`, the bound for given squares of the kings without a hypothesis on the table.
`not_TableOK`: the condition `TableOK` of `R5Geo` is false for `hh`, because it includes impossible numbers of facing pairs.
-/

namespace Chess.R5
open Count T

set_option exponentiation.threshold 1000000

namespace T

theorem rows (m : Nat) (hm : m < 31) : ∃ X, XOk X m ∧ ∀ v < 225, m + sz v ≤ 30 → chkV X m (sz v) v = true := by
  match m, hm with
  | 0, _ => exact ⟨XL0, X0_ok, row0⟩
  | 1, _ => exact ⟨XL1, X1_ok, row1⟩
  | 2, _ => exact ⟨XL2, X2_ok, row2⟩
  | 3, _ => exact ⟨XL3, X3_ok, row3⟩
  | 4, _ => exact ⟨XL4, X4_ok, row4⟩
  | 5, _ => exact ⟨XL5, X5_ok, row5⟩
  | 6, _ => exact ⟨XL6, X6_ok, row6⟩
  | 7, _ => exact ⟨XL7, X7_ok, row7⟩
  | 8, _ => exact ⟨XL8, X8_ok, row8⟩
  | 9, _ => exact ⟨XL9, X9_ok, row9⟩
  | 10, _ => exact ⟨XL10, X10_ok, row10⟩
  | 11, _ => exact ⟨XL11, X11_ok, row11⟩
  | 12, _ => exact ⟨XL12, X12_ok, row12⟩
  | 13, _ => exact ⟨XL13, X13_ok, row13⟩
  | 14, _ => exact ⟨XL14, X14_ok, row14⟩
  | 15, _ => exact ⟨XL15, X15_ok, row15⟩
  | 16, _ => exact ⟨XL16, X16_ok, row16⟩
  | 17, _ => exact ⟨XL17, X17_ok, row17⟩
  | 18, _ => exact ⟨XL18, X18_ok, row18⟩
  | 19, _ => exact ⟨XL19, X19_ok, row19⟩
  | 20, _ => exact ⟨XL20, X20_ok, row20⟩
  | 21, _ => exact ⟨XL21, X21_ok, row21⟩
  | 22, _ => exact ⟨XL22, X22_ok, row22⟩
  | 23, _ => exact ⟨XL23, X23_ok, row23⟩
  | 24, _ => exact ⟨XL24, X24_ok, row24⟩
  | 25, _ => exact ⟨XL25, X25_ok, row25⟩
  | 26, _ => exact ⟨XL26, X26_ok, row26⟩
  | 27, _ => exact ⟨XL27, X27_ok, row27⟩
  | 28, _ => exact ⟨XL28, X28_ok, row28⟩
  | 29, _ => exact ⟨XL29, X29_ok, row29⟩
  | 30, _ => exact ⟨XL30, X30_ok, row30⟩
  | n + 31, h => exact absurd h (by omega)

/-- From the comparison of the digits to the weights. -/
theorem weights {T c n F v w : Nat} (hn : sz v + sz w + F = n) (hv : v < 225) (hw : w < 225) (h : lamD w * T ≤ lim v c) :
    T * 512 ^ n ≤ c * wt (canon (tri v) (tri w) F) := by
  have h1 : lamD w * T * (32 ^ (v / 45 + v / 9 % 5) * 64 ^ (v % 9)) ≤
      c * (29 ^ (v / 45 + v / 9 % 5) * 61 ^ (v % 9) * (3 ^ 8 * 7 ^ 8)) :=
    Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self _ _)
  rw [wt_canon]
  unfold lamD at h1
  unfold sz sz3 tri at hn
  unfold tri
  simp only at hn ⊢
  subst hn
  generalize hp1 : v / 45 + v / 9 % 5 = p1 at *
  generalize hp2 : v % 9 = p2 at *
  have hq1 : w / 45 + w / 9 % 5 ≤ 8 := by omega
  have hq2 : w % 9 ≤ 8 := by omega
  generalize w / 45 + w / 9 % 5 = q1 at *
  generalize w % 9 = q2 at *
  have e3 : (3 : Nat) ^ 8 = 3 ^ q1 * 3 ^ (8 - q1) := by rw [← Nat.pow_add]; congr 1; omega
  have e7 : (7 : Nat) ^ 8 = 7 ^ q2 * 7 ^ (8 - q2) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e3, e7] at h1
  have hK : 0 < 3 ^ (8 - q1) * 7 ^ (8 - q2) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have h2 : T * (4 ^ q1 * 8 ^ q2 * 32 ^ p1 * 64 ^ p2) ≤ c * (29 ^ p1 * 61 ^ p2 * 3 ^ q1 * 7 ^ q2) := by
    apply Nat.le_of_mul_le_mul_right _ hK
    calc _ = 4 ^ q1 * 8 ^ q2 * (3 ^ (8 - q1) * 7 ^ (8 - q2)) * T * (32 ^ p1 * 64 ^ p2) := by ac_rfl
      _ ≤ _ := h1
      _ = _ := by ac_rfl
  have h3 := Nat.mul_le_mul_right (16 ^ p1 * 8 ^ p2 * 128 ^ q1 * 64 ^ q2 * 512 ^ F) h2
  have a1 : (512 : Nat) = 32 * 16 := rfl
  have a2 : (512 : Nat) = 64 * 8 := rfl
  have a3 : (512 : Nat) = 4 * 128 := rfl
  have a4 : (512 : Nat) = 8 * 64 := rfl
  calc T * 512 ^ (p1 + p2 + (q1 + q2) + F) = T * (512 ^ p1 * 512 ^ p2 * (512 ^ q1 * 512 ^ q2) * 512 ^ F) := by simp only [Nat.pow_add]
    _ = T * ((32 * 16) ^ p1 * (64 * 8) ^ p2 * ((4 * 128) ^ q1 * (8 * 64) ^ q2) * 512 ^ F) := rfl
    _ = T * (4 ^ q1 * 8 ^ q2 * 32 ^ p1 * 64 ^ p2) * (16 ^ p1 * 8 ^ p2 * 128 ^ q1 * 64 ^ q2 * 512 ^ F) := by
      simp only [Nat.mul_pow]; ac_rfl
    _ ≤ _ := h3
    _ = c * ((29 * 16) ^ p1 * (61 * 8) ^ p2 * ((3 * 128) ^ q1 * (7 * 64) ^ q2) * 512 ^ F) := by
      simp only [Nat.mul_pow]; ac_rfl

/-- The table `cT` bounds the number of letterings divided by the weight. -/
theorem NN_le_cT (l : List Of) (a b f : Nat) (hF : Few l) (hC : Col l) (hg : good l = true) (hn : l.length + a + b ≤ 30)
    (ha : a ≤ 8) (hb : b ≤ 8) (hfa : f ≤ a) (hfb : f ≤ b) :
    NN a b f l * 512 ^ l.length ≤ ctab l.length a b f * (l.map fun x => W512 x.m x.d).prod := by
  obtain ⟨c, hc⟩ := hC.m
  obtain ⟨c', hc'⟩ := hC.d
  have ek : ∀ f, km (l.map fl2) f = l.countP fun x => decide (x.m = f) := by intro f; unfold km; rw [List.countP_map]; rfl
  have ed : ∀ f, kd (l.map fl2) f = l.countP fun x => decide (x.d = f) := by intro f; unfold kd; rw [List.countP_map]; rfl
  have h3 : Lim (km (l.map fl2)) := ⟨by rw [ek]; exact hF.mo, by rw [ek]; exact hF.mg, by rw [ek]; exact hF.mh⟩
  have h4 : Lim (kd (l.map fl2)) := ⟨by rw [ed]; exact hF.d.1, by rw [ed]; exact hF.d.2.1, by rw [ed]; exact hF.d.2.2⟩
  have hd : dbl (l.map fl2) ≤ fre (l.map fl2) := by
    unfold dbl fre; rw [List.countP_map, List.countP_map]
    exact Nat.le_of_ble_eq_true hg
  obtain ⟨i, j, F, l1, l2, e1, e2, h⟩ := NN_le_canon tb a b f l ha hb hc hc' h3 h4 hd
  have ew : wt (l.map fl2) = (l.map fun x => W512 x.m x.d).prod := by unfold wt; rw [List.map_map]; rfl
  rw [← ew, ← e2]
  by_cases hG : 2 * a + 2 * b + l.length ≤ 38 + f
  · rw [ite_eq_left hG] at h
    refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
    obtain ⟨t1, v1⟩ := tri_ix l1
    obtain ⟨t2, v2⟩ := tri_ix l2
    have s1 : sz (ix i) = i.1 + i.2.1 + i.2.2 := by unfold sz; rw [t1]; rfl
    have s2 : sz (ix j) = j.1 + j.2.1 + j.2.2 := by unfold sz; rw [t2]; rfl
    have hm : l.length = (sz (ix j) + F) + sz (ix i) := by omega
    obtain ⟨X, hX, hrow⟩ := rows (sz (ix j) + F) (by omega)
    have hk := chkV_ok hX cmP_small v1 (by omega) (hrow _ v1 (by omega)) ha hb f hfa hfb (by omega) (by omega) v2 (by omega)
    rw [← hm, t1, t2, Nat.add_sub_cancel_left] at hk
    have := weights (F := F) (n := l.length) (by omega) v1 v2 hk
    rwa [t1, t2] at this
  · rw [ite_eq_right hG] at h
    rw [Nat.le_zero.1 h, Nat.zero_mul]; exact Nat.zero_le _

end T

/-- The table of constants is correct for all shapes that occur on a board. -/
theorem table_ok : TableOK2 hh Sc := by
  intro l a b f hF hC hg hn ha hb hfa hfb
  have h := NN_le_cT l a b f hF hC hg hn ha hb hfa hfb
  generalize (l.map fun x => W512 x.m x.d).prod = w at h ⊢
  have hc : ctab l.length a b f * Sc ≤ hh l.length a b f * 8 ^ l.length := by
    unfold hh ctab
    simp only [nth_getD]
    generalize (((cT.getD l.length []).getD a []).getD b []).getD f 0 * Sc = x
    have hp : 0 < 8 ^ l.length := Nat.pow_pos (by decide)
    generalize 8 ^ l.length = d at hp ⊢
    have := Nat.div_add_mod (x + (d - 1)) d
    have h2 := Nat.mod_lt (x + (d - 1)) hp
    rw [Nat.mul_comm] at this; omega
  apply Nat.le_of_mul_le_mul_right (c := 8 ^ l.length) _ (Nat.pow_pos (by decide))
  have e : 64 ^ l.length * 8 ^ l.length = 512 ^ l.length := by rw [← Nat.mul_pow]
  calc NN a b f l * Sc * 64 ^ l.length * 8 ^ l.length = NN a b f l * (64 ^ l.length * 8 ^ l.length) * Sc := by ac_rfl
    _ = NN a b f l * 512 ^ l.length * Sc := by rw [e]
    _ ≤ ctab l.length a b f * w * Sc := Nat.mul_le_mul_right _ h
    _ = ctab l.length a b f * Sc * w := by ac_rfl
    _ ≤ hh l.length a b f * 8 ^ l.length * w := Nat.mul_le_mul_right _ hc
    _ = hh l.length a b f * w * 8 ^ l.length := by ac_rfl

/-- `pair_card` with the constants `hh`, without a hypothesis on the table. -/
theorem pair_card_hh {F R df dr c : Nat}
    (hc : S (List.range 8) (fun s => VF (Hv hh) (fileAt F R df dr) 8 ⟨0, 0, 0, 0⟩ s) ≤ c * Ew F R df dr) :
    CardLE (Pos F R df dr) (c / Sc) := pair_card2 (by decide) table_ok hc

/-- `TableOK` allows `f = 1` without pawns. The table has no such entry. -/
theorem not_TableOK : ¬ TableOK hh Sc := by
  intro h
  have := h [] 0 0 1 ⟨by decide, by decide, by decide, by decide⟩ rfl (by decide) (by decide) (by decide)
  revert this
  decide +kernel

end Chess.R5
