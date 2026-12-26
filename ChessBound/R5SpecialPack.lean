import ChessBound.R5SpecialEp
/-!
# Packed evaluation of the en passant sums, and the bound for a given mover
-/

namespace Chess.Count

set_option exponentiation.threshold 100000

/-! ## File polynomials -/

theorem cells_msk (m : Nat → Sh → Bool) (f : Nat → Sh → Nat) (h0 : f 0 .w = 0 ∧ f 0 .b = 0)
    (h7 : f 7 .w = 0 ∧ f 7 .b = 0) (h8 : ∀ y a, f y a ≤ 8) :
    Cells ((List.range 8).map (msk m f)) := by
  apply cells_of
  · unfold msk; rw [h0.1, h0.2]; simp
  · unfold msk; rw [h7.1, h7.2]; simp
  · intro y a; unfold msk; split
    · exact h8 y a
    · omega

theorem cells_L (c : Color) (r i : Nat) (m : Nat → Sh → Bool) :
    Cells ((List.range 8).map (msk m (cellL c r i))) := by
  apply cells_msk
  · constructor <;> simp [cellL, okS]
  · constructor <;> simp [cellL, okS]
  · intro y a
    unfold cellL
    repeat' split
    all_goals omega

theorem cells_KM (r d u : Nat) (m : Nat → Sh → Bool) :
    Cells ((List.range 8).map (msk m (kcW r d u))) := by
  apply cells_msk
  · constructor <;> simp [kcW, okK]
  · constructor <;> simp [kcW, okK]
  · intro y a
    simp only [kcW]
    repeat' split
    all_goals omega

def kingMN (r : Nat) (m : Nat → Sh → Bool) : P3 := sumP (guesses r) fun g =>
  (colN ((List.range 8).map (msk m (kcW r g.1 g.2)))).scale (endK r g.1 g.2)

theorem kingMN_rep (r : Nat) (m : Nat → Sh → Bool) : RepC (kingM r m) (kingMN r m) := by
  unfold kingM kingMN
  apply RepC.sum
  intro g _
  exact (colN_rep _ (cells_KM r _ _ m)).scale _

/-- File polynomials by distance from the king and by type. -/
def tabE (c : Color) (r : Nat) : List (List P3) :=
  (List.range 8).map fun i => (List.range 3).map fun t =>
    if i = 0 then kingMN r (epAl c t) else colN ((List.range 8).map (msk (epAl c t) (cellL c r i)))

def getE (tb : List (List P3)) (i t : Nat) : P3 := (tb.getD i []).getD t .zero

theorem tabE_rep (c : Color) (r : Nat) (f g : Fin 8) (t : Nat) (ht : t < 3) :
    RepC (FF c r f g (epAl c t)) (getE (tabE c r) (dst f.val g.val) t) := by
  have hd : dst f.val g.val < 8 := by unfold dst; split <;> omega
  unfold getE tabE
  rw [getD_map_range _ _ 0 hd, getD_map_range _ _ 0 ht]
  unfold FF
  by_cases h : g = f
  · have : dst f.val g.val = 0 := by subst h; unfold dst; simp
    rw [ite_eq_left h, ite_eq_left this]; exact kingMN_rep r _
  · have : dst f.val g.val ≠ 0 := by
      intro h0; apply h; apply Fin.ext; unfold dst at h0; split at h0 <;> omega
    rw [ite_eq_right h, ite_eq_right this]; exact colN_rep _ (cells_L c r _ _)

/-! ## The pass over the files -/

/-- Values for: no pattern, first half of either kind, full pattern. -/
def passN : List (Nat → P3) → List P3
  | [] => [⟨1, 0, 1⟩, .zero, .zero, .zero]
  | C :: l =>
    let v := passN l
    let e0 := v.getD 0 .zero
    [fin3 (sumP [()] fun _ => mulZ (C 0) e0),
     fin3 (sumP [()] fun _ => mulZ (C 1) e0),
     fin3 (sumP [()] fun _ => mulZ (C 2) e0),
     fin3 (sumP (List.range 3) fun t => mulZ (C t) (v.getD (3 - t) .zero))]

theorem passN_rep (Cs : Fin 8 → Nat → FP) (Ds : Fin 8 → Nat → P3)
    (h : ∀ g, ∀ t < 3, RepC (Cs g t) (Ds g t)) (gs : List (Fin 8)) :
    Rep (E0 (gs.map Cs)) ((passN (gs.map Ds)).getD 0 .zero) ∧
    Rep (EX 1 (gs.map Cs)) ((passN (gs.map Ds)).getD 1 .zero) ∧
    Rep (EX 2 (gs.map Cs)) ((passN (gs.map Ds)).getD 2 .zero) ∧
    Rep (E2 (gs.map Cs)) ((passN (gs.map Ds)).getD 3 .zero) := by
  induction gs with
  | nil => exact ⟨Rep.one, Rep.nil, Rep.nil, Rep.nil⟩
  | cons g gs ih =>
    have hC := h g
    simp only [List.map_cons]
    generalize Cs g = C at hC ⊢
    generalize Ds g = D at hC ⊢
    generalize gs.map Cs = l at ih ⊢
    generalize gs.map Ds = l' at ih ⊢
    obtain ⟨i0, i1, i2, i3⟩ := ih
    have one : ∀ t < 3, Rep (mulF (C t) (E0 l))
        (fin3 (sumP [()] fun _ => mulZ (D t) ((passN l').getD 0 .zero))) := by
      intro t ht
      have := step_rep [()] (fun _ => C t) (fun _ => E0 l) (fun _ => D t)
        (fun _ => (passN l').getD 0 .zero) (fun _ _ => hC t ht) (fun _ _ => i0)
      simpa using this
    refine ⟨one 0 (by omega), one 1 (by omega), one 2 (by omega), ?_⟩
    have := step_rep (List.range 3) C (fun t => match t with
        | 0 => E2 l | 1 => EX 2 l | _ => EX 1 l) D (fun t => (passN l').getD (3 - t) .zero)
      (fun t ht => hC t (List.mem_range.1 ht)) (by
        intro t ht
        rw [List.mem_range] at ht
        match t, ht with
        | 0, _ => exact i3
        | 1, _ => exact i2
        | 2, _ => exact i1)
    have e : (List.range 3).flatMap (fun t => mulF (C t) ((fun t => match t with
        | 0 => E2 l | 1 => EX 2 l | _ => EX 1 l : Nat → FP) t)) = E2 (C :: l) := by
      rw [show List.range 3 = [0, 1, 2] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, E2]
    rw [e] at this
    exact this

/-- Sum over the patterns for the king on rank `r` and the files `fs`. -/
def epN3 (c : Color) (r : Nat) (fs : List (Fin 8)) : P3 :=
  let tb := tabE c r
  sumP fs fun f => ((passN ((List.finRange 8).map fun g t => getE tb (dst f.val g.val) t)).getD 3
    .zero).scale (endL r (7 - f.val) * endL r f.val)

def epF (c : Color) (r : Nat) (fs : List (Fin 8)) : FP :=
  fs.flatMap fun f => scale (endL r (7 - f.val) * endL r f.val)
    (E2 ((List.finRange 8).map fun g t => FF c r f g (epAl c t)))

theorem endL_pos (r n : Nat) : 1 ≤ endL r n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem epN3_rep (c : Color) (r : Nat) (fs : List (Fin 8)) : Rep (epF c r fs) (epN3 c r fs) := by
  unfold epF epN3
  apply Rep.sum
  intro f _
  apply Rep.scale _ (Nat.mul_pos (endL_pos _ _) (endL_pos _ _))
  exact (passN_rep _ _ (fun g t ht => tabE_rep c r f g t ht) _).2.2.2

/-- Check of the contribution of one rank and some files. -/
def epOK (c : Color) (r : Nat) (fs : List (Fin 8)) (cc : Nat → Nat → Nat → Nat → Nat) (N : Nat) :
    Bool :=
  let p := epN3 c r fs
  Nat.blt p.t (BW - 1) && Nat.ble (valF p.t1 cc) N

theorem ep_le (c : Color) (r : Nat) (fs : List (Fin 8)) (cc : Nat → Nat → Nat → Nat → Nat) (N : Nat)
    (h0 : ∀ k w b m, 30 < k ∨ 8 < w ∨ 8 < b ∨ 8 < m → cc k w b m = 0)
    (h : epOK c r fs cc N = true) : ev (epF c r fs) (cS cc) ≤ N := by
  unfold epOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [Nat.blt_eq] at h1
  obtain ⟨_, a2, a3⟩ := epN3_rep c r fs h1
  rw [valN_eq _ cc (by omega) h0, ← a2, ← valF_eq]
  exact Nat.le_of_ble_eq_true h2

end Chess.Count
