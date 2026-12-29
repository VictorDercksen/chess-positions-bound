import ChessBound.E7Lump
import ChessBound.R7Shp2
/-!
# Files with a mark: one square where a pawn has the letter `true`, or the file has at least three pawns

`true` is white on most files; on the files of `φ` it is black. The types 7 to 9 of a file say "one pawn, marked", "two pawns, the lower (upper) one marked"; for three and
more pawns the types do not see the mark. So the exact value `fvM` counts also the contents with the letter `false` on the marked square, if the file has at
least three pawns. The flag `b` says that this has happened.
-/

namespace Chess.R7.W
open Count R5 R6

/-! ## Words with a flag -/

def evM (Φ : List Bool → Fn) (w : List Bool) (b : Bool) : Fn := fun j i => if b = true ∧ w.length < 3 then 0 else Φ w j i

theorem evM_false (Φ : List Bool → Fn) (w : List Bool) : evM Φ w false = Φ w := by funext j i; unfold evM; exact ite_eq_right (by simp)
theorem evM_le (Φ : List Bool → Fn) (w : List Bool) (b : Bool) (j i : Nat) : evM Φ w b j i ≤ Φ w j i := by
  unfold evM; split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

def vcM (Φ : List Bool → Fn) : List Cl → List Bool → Bool → Fn
  | [], w, b => evM Φ w b
  | c :: cs, w, b => dCl c (vcM Φ cs w b) (fun j i => vcM Φ cs (w ++ [true]) b j i + vcM Φ cs (w ++ [false]) b j i)
      (fun j i => vcM Φ cs (w ++ [true]) b j i + vcM Φ cs (w ++ [false]) true j i)

def ExtP (Q : Nat → List (List Bool × Bool)) : Prop :=
  ∀ t (f : List Bool × Bool → Nat), S (Q (t + 1)) f = S (Q t) fun p => f (p.1 ++ [true], p.2) + f (p.1 ++ [false], p.2)

/-- The first letter behind the words of `Q` is on the marked square. -/
def Mk0 (R0 Q : List (List Bool × Bool)) : Prop := ∀ f : List Bool × Bool → Nat, S R0 f = S Q fun p => f (p.1 ++ [true], p.2) + f (p.1 ++ [false], true)

theorem vcM_le (Φ : List Bool → Fn) (cs : List Cl) (Q : Nat → List (List Bool × Bool)) (hQ : ExtP Q) (N : Nat → Fn) (X : Nat → Nat → Fn)
    (hN : ∀ t j i, S (Q t) (fun p => evM Φ p.1 p.2 j i) ≤ N t j i)
    (hX : cs.any Cl.sp = false ∨ (one7 cs = true ∧ ∀ k t (R : Nat → List (List Bool × Bool)), ExtP R → Mk0 (R 0) (Q k) →
      ∀ j i, S (R t) (fun p => evM Φ p.1 p.2 j i) ≤ X k t j i))
    (j i : Nat) : S (Q 0) (fun p => vcM Φ cs p.1 p.2 j i) ≤ gG cs N X j i := by
  induction cs generalizing Q N X j i with
  | nil => exact hN 0 j i
  | cons c cs ih =>
    simp only [vcM, gG]
    rw [S_dCl]
    have tl : cs.any Cl.sp = false ∨ (one7 cs = true ∧ c.sp = false ∧ ∀ k t (R : Nat → List (List Bool × Bool)), ExtP R → Mk0 (R 0) (Q k) →
        ∀ j i, S (R t) (fun p => evM Φ p.1 p.2 j i) ≤ X k t j i) := by
      rcases hX with h | ⟨h, h'⟩
      · rw [List.any_cons, Bool.or_eq_false_iff] at h; exact .inl h.2
      · unfold one7 at h
        cases hc : c.sp with
        | true => rw [hc] at h; exact .inl (one7_none h)
        | false => rw [hc] at h; exact .inr ⟨h, rfl, h'⟩
    refine dCl_mono c (fun j i => ih Q hQ N X hN ?_ j i) (fun _ j i => ?_) (fun hs j i => ?_) j i
    · rcases tl with h | ⟨h, _, h'⟩
      · exact .inl h
      · exact .inr ⟨h, h'⟩
    · rw [← hQ 0 fun p => vcM Φ cs p.1 p.2 j i]
      refine ih (fun t => Q (t + 1)) (fun t => hQ (t + 1)) _ _ (fun t => hN (t + 1)) ?_ j i
      rcases tl with h | ⟨h, _, h'⟩
      · exact .inl h
      · exact .inr ⟨h, fun k t R h1 h2 => h' (k + 1) t R h1 h2⟩
    · have hx : one7 (c :: cs) = true ∧ ∀ k t (R : Nat → List (List Bool × Bool)), ExtP R → Mk0 (R 0) (Q k) →
          ∀ j i, S (R t) (fun p => evM Φ p.1 p.2 j i) ≤ X k t j i := by
        rcases hX with h | h
        · rw [List.any_cons, hs] at h; cases h
        · exact h
      have h0 : cs.any Cl.sp = false := by
        have := hx.1; unfold one7 at this; rw [hs] at this; exact one7_none this
      let R : Nat → List (List Bool × Bool) := fun t => Nat.rec ((Q 0).flatMap fun p => [(p.1 ++ [true], p.2), (p.1 ++ [false], true)])
        (fun _ l => l.flatMap fun p => [(p.1 ++ [true], p.2), (p.1 ++ [false], p.2)]) t
      have hR : ExtP R := fun t f => by
        show S ((R t).flatMap fun p => [(p.1 ++ [true], p.2), (p.1 ++ [false], p.2)]) f = _
        simp only [S_flatMap, S_cons, S_nil, Nat.add_zero]
      have hR0 : Mk0 (R 0) (Q 0) := fun f => by
        show S ((Q 0).flatMap fun p => [(p.1 ++ [true], p.2), (p.1 ++ [false], true)]) f = _
        simp only [S_flatMap, S_cons, S_nil, Nat.add_zero]
      rw [← hR0 fun p => vcM Φ cs p.1 p.2 j i]
      exact ih R hR _ _ (fun t => hx.2 0 t R hR hR0) (.inl h0) j i

/-! ## The words of the types -/

/-- Words of length `k + 1 + t` with `false` after `k` letters. -/
def Wf (k : Nat) : Nat → List (List Bool)
  | 0 => (Wd k).map fun w => w ++ [false]
  | t + 1 => (Wf k t).flatMap fun w => [w ++ [true], w ++ [false]]

theorem Wd_len (t : Nat) : ∀ w ∈ Wd t, w.length = t := by
  induction t with
  | zero => intro w hw; cases List.mem_singleton.1 hw; rfl
  | succ t ih =>
    intro w hw
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 hw
    have := ih v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [this]

theorem Wf_len (k t : Nat) : ∀ w ∈ Wf k t, w.length = k + t + 1 := by
  induction t with
  | zero =>
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    simp [Wd_len k v hv]
  | succ t ih =>
    intro w hw
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 hw
    have := ih v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [this] <;> omega

theorem Wx_Wf (k t : Nat) (f : List Bool → Nat) : S (Wx k t) f + S (Wf k t) f = S (Wd (k + t + 1)) f := by
  induction t generalizing f with
  | zero =>
    simp only [Wx, Wf, S_map, Nat.add_zero]
    rw [Wd_ext k f, S_add]
  | succ t ih =>
    have h1 := (Wx_ext k).1 t f
    have h2 : S (Wf k (t + 1)) f = S (Wf k t) fun w => f (w ++ [true]) + f (w ++ [false]) := by
      simp only [Wf, S_flatMap, S_cons, S_nil, Nat.add_zero]
    rw [h1, h2, ih, show k + (t + 1) + 1 = (k + t + 1) + 1 by omega, Wd_ext (k + t + 1) f]

def Qd (t : Nat) : List (List Bool × Bool) := (Wd t).map fun w => (w, false)

theorem Qd_ext : ExtP Qd := fun t f => by
  unfold Qd; rw [S_map, S_map, Wd_ext t]

theorem Mk_unique {R : Nat → List (List Bool × Bool)} {k : Nat} (hR : ExtP R) (h : Mk0 (R 0) (Qd k)) (t : Nat) (f : List Bool × Bool → Nat) :
    S (R t) f = S (Wx k t) (fun w => f (w, false)) + S (Wf k t) fun w => f (w, true) := by
  induction t generalizing f with
  | zero =>
    rw [h, (Wx_ext k).2]
    simp only [Wf, S_map, Qd]
    rw [S_add]
  | succ t ih =>
    rw [hR t f, ih, (Wx_ext k).1 t]
    congr 1
    simp only [Wf, S_flatMap, S_cons, S_nil, Nat.add_zero]

theorem Mk_xt {R : Nat → List (List Bool × Bool)} {k t : Nat} (hR : ExtP R) (h : Mk0 (R 0) (Qd k)) (ht : k + t ≤ 5) (Φ : List Bool → Fn) (j i : Nat) :
    S (R t) (fun p => evM Φ p.1 p.2 j i) ≤ S (tw (xt k t)) fun w => Φ w j i := by
  rw [Mk_unique hR h t]
  simp only [evM_false]
  by_cases h1 : k + t ≤ 1
  · have h2 : S (Wf k t) (fun w => evM Φ w true j i) = 0 := S_eq_zero fun w hw => by
      unfold evM; exact ite_eq_left ⟨rfl, by rw [Wf_len k t w hw]; omega⟩
    rw [h2, Nat.add_zero]
    exact Wx_xt k t ht _
  · have e : tw (xt k t) = Wd (k + t + 1) := by
      unfold xt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      unfold tw; exact ite_eq_left (by omega)
    rw [e, ← Wx_Wf]
    exact Nat.add_le_add_left (S_mono fun w _ => evM_le _ _ _ _ _) _

/-! ## A file -/

/-- The exact value of a file. -/
def fvM (f : Fr) (Φ : List Bool → Fn) (j i : Nat) : Nat :=
  S (f.inn.getD j []) fun s =>
    if f.kg then dOut (vcM (fun w s => dIn (f.o (Φ w) s)) f.cs [] false s) i else vcM (fun w => f.o (Φ w)) f.cs [] false s i

theorem fileM_le {f : Fr} (hc : Ep.okF f = true) (Φ : List Bool → Fn) (j i : Nat) :
    fvM f Φ j i ≤ Ep.ET7 f (fun τ j i => S (tw τ) fun w => Φ w j i) j i := by
  simp only [Ep.okF, Bool.and_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  have h1 := Nat.le_of_ble_eq_true h1
  have h7 : ∀ t < 7, tw t = Wd t := fun t ht => by unfold tw; exact ite_eq_left ht
  have n1 : ∀ t ≤ 6, ∀ s i, f.o (fun j i => S (Wd t) fun w => Φ w j i) s i ≤
      f.o (fun j i => if t < 7 then S (tw t) (fun w => Φ w j i) else 0) s i := fun t ht s i => f.o_mono (fun s j _ i => by
    rw [ite_eq_left (by omega), h7 t (by omega)]; exact Nat.le_refl _) s i
  have q0 : ∀ (Ψ : List Bool → Fn) t j i, S (Qd t) (fun p => evM Ψ p.1 p.2 j i) = S (Wd t) fun w => Ψ w j i := fun Ψ t j i => by
    unfold Qd; rw [S_map]; apply S_congr; intro w _; rw [evM_false]
  have q1 : ∀ (Ψ : List Bool → Fn) j i, S (Qd 0) (fun p => vcM Ψ f.cs p.1 p.2 j i) = vcM Ψ f.cs [] false j i := fun Ψ j i => by
    simp [Qd, Wd]
  refine S_mono fun s _ => ?_
  split
  · refine dOut_mono (fun i => ?_) i
    have := vcM_le (fun w s => dIn (f.o (Φ w) s)) f.cs Qd Qd_ext (fun t s => dIn (f.o (fun j i => S (Wd t) fun w => Φ w j i) s))
      (fun k t s => dIn (f.o (fun j i => if k + t ≤ 5 then S (tw (xt k t)) (fun w => Φ w j i) else S (Wd (k + t + 1)) fun w => Φ w j i) s)) (fun t s i => by
        rw [q0, S_dIn]; refine dIn_mono (fun i => ?_) i
        rw [Fr.S_o]; exact Nat.le_refl _) (.inr ⟨h2, fun k t R hR h0 s i => ?_⟩) s i
    · rw [q1] at this
      exact Nat.le_trans this (gG_mono _ 6 h1 (fun t ht s i => dIn_mono (n1 t ht s) i) (fun hs k t ht s i => dIn_mono (fun i => f.o_mono (fun s j _ i => by
        rw [ite_eq_left (by omega), ite_eq_left ⟨hs, by omega⟩]; exact Nat.le_refl _) s i) i) s i)
    · by_cases hk : k + t ≤ 5
      · refine Nat.le_trans (Mk_xt hR h0 hk _ s i) ?_
        rw [S_dIn]; refine dIn_mono (fun i => ?_) i
        rw [Fr.S_o]; exact f.o_mono (fun s j _ i => by rw [ite_eq_left hk]; exact Nat.le_refl _) s i
      · refine Nat.le_trans (S_mono fun p _ => evM_le _ _ _ _ _) ?_
        rw [Mk_unique hR h0 t]
        rw [Wx_Wf k t fun w => dIn (f.o (Φ w) s) i, S_dIn]; refine dIn_mono (fun i => ?_) i
        rw [Fr.S_o]; exact f.o_mono (fun s j _ i => by rw [ite_eq_right hk]; exact Nat.le_refl _) s i
  · have := vcM_le (fun w => f.o (Φ w)) f.cs Qd Qd_ext (fun t => f.o fun j i => S (Wd t) fun w => Φ w j i)
      (fun k t => f.o fun j i => if k + t ≤ 5 then S (tw (xt k t)) (fun w => Φ w j i) else S (Wd (k + t + 1)) fun w => Φ w j i) (fun t s i => by
        rw [q0, Fr.S_o]; exact Nat.le_refl _) (.inr ⟨h2, fun k t R hR h0 s i => ?_⟩) s i
    · rw [q1] at this
      exact Nat.le_trans this (gG_mono _ 6 h1 n1 (fun hs k t ht s i => f.o_mono (fun s j _ i => by
        rw [ite_eq_left (by omega), ite_eq_left ⟨hs, by omega⟩]; exact Nat.le_refl _) s i) s i)
    · by_cases hk : k + t ≤ 5
      · refine Nat.le_trans (Mk_xt hR h0 hk _ s i) ?_
        rw [Fr.S_o]; exact f.o_mono (fun s j _ i => by rw [ite_eq_left hk]; exact Nat.le_refl _) s i
      · refine Nat.le_trans (S_mono fun p _ => evM_le _ _ _ _ _) ?_
        rw [Mk_unique hR h0 t]
        rw [Wx_Wf k t fun w => f.o (Φ w) s i, Fr.S_o]; exact f.o_mono (fun s j _ i => by rw [ite_eq_right hk]; exact Nat.le_refl _) s i

/-! ## Several files -/

variable (φ : Nat → Bool)

/-- The real colors of a word on file `d`. -/
def fw (d : Nat) (w : List Bool) : List Bool := if φ d then w.map (!·) else w
def acW (d : Nat) (π : PS) (w : List Bool) : PS := act d π (fw φ d w)

/-- Values by the types of the files. -/
def UUW (H : PS → Nat → Nat) : Nat → PS → List Nat → Nat → Nat
  | 0, π, _, i => H π i
  | k + 1, π, κ, i => S (tw (κ.headD 0)) fun w => UUW H k (acW φ (7 - k) π w) κ.tail i

/-- Exact value of the last `k` files. -/
def VFM (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → PS → Fn
  | 0, π => fun _ i => H π i
  | k + 1, π => fvM (fl (7 - k)) fun w => VFM H fl k (acW φ (7 - k) π w)

theorem VFM_le (H : PS → Nat → Nat) {fl : Nat → Fr} (hf : Ep.FlOK7 fl) (k : Nat) (π : PS) (j i : Nat) :
    VFM φ H fl k π j i ≤ Ep.TT7 fl k (UUW φ H k π) j i := by
  induction k generalizing π j i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [VFM, Ep.TT7]
    refine Nat.le_trans (fileM_le (hf (7 - k) (by omega)) _ j i) (Ep.ET7_mono _ (fun τ _ j _ i => ?_) j i)
    refine Nat.le_trans (S_mono fun w _ => ih _ j i) ?_
    rw [Ep.S_TT7]
    exact Nat.le_refl _

theorem VFM_le_HC {H : PS → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl : Nat → Fr} (hf : Ep.FlOK7 fl) {k t E E' : Nat} {π : PS}
    (h : ∀ κ, Ep.Adm7 fl k κ → ∀ i, E * UUW φ H k π κ i ≤ E' * CC B top k t κ i) (j i : Nat) :
    E * VFM φ H fl k π j i ≤ E' * Ep.HC7 B top fl k t j i := by
  refine Nat.le_trans (Nat.mul_le_mul_left E (VFM_le φ H hf k π j i)) ?_
  rw [Ep.HC7_eq, ← Ep.TT7_smul, ← Ep.TT7_smul]
  exact Ep.TT7_mono fl k h j i

/-! ## Parts of the value -/

/-- Part of a term that belongs to the contents `y`; `Qf` is the value for the letter `false` on the marked square. -/
def tpM (p : Km) (tm : Tm) (y : Sh) (A P Q Qf : Nat → Nat) (i : Nat) : Nat :=
  if tm.pw then cst (tm.c p) y (fun _ => 0) P (if tm.sp then Qf else Q) i else cst (tm.c p) y A (fun _ => 0) (fun _ => 0) i

theorem valM_split (p : Km) (tm : Tm) (A P Q Qf : Nat → Nat) (i : Nat) :
    tm.val p A (fun j => P j + Q j) (fun j => P j + Qf j) i = S allSh fun y => tpM p tm y A P Q Qf i := by
  cases tm with
  | pn e j =>
    simp only [Tm.val, tpM, Tm.pw, Tm.sp, Tm.c, ite_true, Bool.false_eq_true, ite_false]
    rw [← dOp_split]; exact dOp_x _ _ _ _ _ _ _
  | wp e j =>
    simp only [Tm.val, tpM, Tm.pw, Tm.sp, Tm.c, ite_true]
    rw [← dOp_split]; exact dOp_x _ _ _ _ _ _ _
  | _ => simp only [Tm.val, tpM, Tm.pw, Tm.c, Bool.false_eq_true, ite_false]; exact dOp_zero _ _ _

theorem S_tpM {α : Type} (l : List α) (p : Km) (tm : Tm) (y : Sh) (A P Q Qf : α → Nat → Nat) (i : Nat) :
    S l (fun a => tpM p tm y (A a) (P a) (Q a) (Qf a) i) =
      tpM p tm y (fun j => S l fun a => A a j) (fun j => S l fun a => P a j) (fun j => S l fun a => Q a j) (fun j => S l fun a => Qf a j) i := by
  unfold tpM
  split
  · rw [S_cst]
    congr 1
    · funext j; exact S_zero l
    · funext j; split <;> rfl
  · rw [S_cst]
    congr 1 <;> funext j <;> exact S_zero l

def vpM (Φ : List Bool → Fn) : List Cl → List Sh → List Bool → Bool → Fn
  | [], _, w, b => evM Φ w b
  | _ :: _, [], _, _ => fun _ _ => 0
  | c :: cs, y :: ys, w, b => fun j i => S (c.tm j) fun tm =>
      tpM c.p tm y (vpM Φ cs ys w b tm.j) (vpM Φ cs ys (w ++ [true]) b tm.j) (vpM Φ cs ys (w ++ [false]) b tm.j) (vpM Φ cs ys (w ++ [false]) true tm.j) i

theorem vcM_eq (Φ : List Bool → Fn) (cs : List Cl) (w : List Bool) (b : Bool) (j i : Nat) :
    vcM Φ cs w b j i = S (pi (List.replicate cs.length allSh)) fun ys => vpM Φ cs ys w b j i := by
  induction cs generalizing w b j i with
  | nil => simp [vcM, vpM, pi]
  | cons c cs ih =>
    simp only [vcM, dCl, List.length_cons, List.replicate_succ, S_pi_cons, vpM]
    have h1 : ∀ tm : Tm, tm.val c.p (vcM Φ cs w b tm.j) (fun i => vcM Φ cs (w ++ [true]) b tm.j i + vcM Φ cs (w ++ [false]) b tm.j i)
        (fun i => vcM Φ cs (w ++ [true]) b tm.j i + vcM Φ cs (w ++ [false]) true tm.j i) i = S allSh fun y => S (pi (List.replicate cs.length allSh)) fun ys =>
          tpM c.p tm y (vpM Φ cs ys w b tm.j) (vpM Φ cs ys (w ++ [true]) b tm.j) (vpM Φ cs ys (w ++ [false]) b tm.j) (vpM Φ cs ys (w ++ [false]) true tm.j) i := by
      intro tm
      rw [valM_split]
      apply S_congr; intro y _
      rw [S_tpM]
      congr 1 <;> funext i <;> exact ih _ _ _ _
    simp only [h1]
    rw [S_comm]
    apply S_congr; intro y _
    rw [S_comm]

theorem S_evM {α : Type} (l : List α) (Φ : α → List Bool → Fn) (w : List Bool) (b : Bool) (j i : Nat) :
    S l (fun a => evM (Φ a) w b j i) = evM (fun w j i => S l fun a => Φ a w j i) w b j i := by
  unfold evM; split
  · exact S_zero l
  · rfl

theorem S_vpM {α : Type} (l : List α) (Φ : α → List Bool → Fn) (cs : List Cl) (ys : List Sh) (w : List Bool) (b : Bool) (j i : Nat) :
    S l (fun a => vpM (Φ a) cs ys w b j i) = vpM (fun w j i => S l fun a => Φ a w j i) cs ys w b j i := by
  induction cs generalizing ys w b j i with
  | nil => exact S_evM l Φ w b j i
  | cons c cs ih => cases ys with
    | nil => simp [vpM, S_zero]
    | cons y ys =>
      simp only [vpM]
      rw [S_comm]
      apply S_congr; intro tm _
      rw [S_tpM]
      congr 1 <;> funext i <;> exact ih _ _ _ _ _

/-- Part of the value of a file. -/
def fpM (f : Fr) (ys : List Sh) (Φ : List Bool → Fn) (j i : Nat) : Nat :=
  S (f.inn.getD j []) fun s =>
    if f.kg then dOut (vpM (fun w s => dIn (f.o (Φ w) s)) f.cs ys [] false s) i else vpM (fun w => f.o (Φ w)) f.cs ys [] false s i

theorem fvM_eq (f : Fr) (hc : f.cs.length = 8) (Φ : List Bool → Fn) (j i : Nat) : fvM f Φ j i = S Cols fun ys => fpM f ys Φ j i := by
  unfold fvM fpM Cols
  rw [S_comm]
  apply S_congr; intro s _
  split
  · rw [S_dOut]
    refine congrArg (fun g => dOut g i) (funext fun i => ?_)
    rw [vcM_eq, hc]
  · rw [vcM_eq, hc]

theorem S_fpM {α : Type} (l : List α) (f : Fr) (ys : List Sh) (Φ : α → List Bool → Fn) (j i : Nat) :
    S l (fun a => fpM f ys (Φ a) j i) = fpM f ys (fun w j i => S l fun a => Φ a w j i) j i := by
  unfold fpM
  rw [S_comm]
  apply S_congr; intro s _
  split
  · rw [S_dOut]
    refine congrArg (fun g => dOut g i) (funext fun i => ?_)
    rw [S_vpM]
    refine congrArg (fun Φ => vpM Φ f.cs ys [] false s i) (funext fun w => funext fun s => funext fun i => ?_)
    rw [S_dIn]
    refine congrArg (fun g => dIn g i) (funext fun i => ?_)
    exact Fr.S_o _ _ _ _ _
  · rw [S_vpM]
    refine congrArg (fun Φ => vpM Φ f.cs ys [] false s i) (funext fun w => funext fun s => funext fun i => ?_)
    exact Fr.S_o _ _ _ _ _

/-- Part of the value of the last `k` files that belongs to the contents `R`. -/
def bpM (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → List (List Sh) → PS → Fn
  | 0, _, π => fun _ i => H π i
  | _ + 1, [], _ => fun _ _ => 0
  | k + 1, ys :: R, π => fpM (fl (7 - k)) ys fun w => bpM H fl k R (acW φ (7 - k) π w)

theorem VFM_eq (H : PS → Nat → Nat) (fl : Nat → Fr) (hl : ∀ d < 8, (fl d).cs.length = 8) (k : Nat) (π : PS) (j i : Nat) :
    VFM φ H fl k π j i = S (pi (List.replicate k Cols)) fun R => bpM φ H fl k R π j i := by
  induction k generalizing π j i with
  | zero => simp [VFM, bpM, pi]
  | succ k ih =>
    simp only [VFM, bpM, List.replicate_succ, S_pi_cons]
    rw [fvM_eq _ (hl _ (by omega))]
    apply S_congr; intro ys _
    rw [S_fpM]
    refine congrArg (fun Φ => fpM _ ys Φ j i) (funext fun w => funext fun j => funext fun i => ?_)
    exact ih _ _ _

/-! ## Paths -/

/-- As `TStep`; the flag becomes `true` with the letter `false` on the marked square. -/
def TStepM (c : Cl) (y : Sh) (b : Bool) (j i j' i' : Nat) (b' : Bool) (g : Nat) : Prop :=
  ∃ tm ∈ c.tm j, tm.j = j' ∧ ((b' = b ∧ ∀ A P Q Qf : Nat → Nat, g * pick y A P Q i' ≤ tpM c.p tm y A P Q Qf i) ∨
    (y = .b ∧ b' = true ∧ ∀ A P Q Qf : Nat → Nat, g * Qf i' ≤ tpM c.p tm y A P Q Qf i))

theorem tpart_le (p : Km) (tm : Tm) (y : Sh) (A P Q Qf : Nat → Nat) (i : Nat) : tpart p tm y A P Q i ≤ tpM p tm y A P Q Qf i := by
  cases tm with
  | wp e j =>
    unfold tpart tpM
    simp only [Tm.pw, Tm.sp, ite_true]
    cases y with
    | b => cases p <;> simp [Tm.c, cP, cst, cst.pwn]
    | _ => exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem _root_.Chess.R7.TStep.toM {c : Cl} {y : Sh} {j i j' i' g : Nat} (h : TStep c y j i j' i' g) (b : Bool) : TStepM c y b j i j' i' b g := by
  obtain ⟨tm, h1, h2, h3⟩ := h
  exact ⟨tm, h1, h2, .inl ⟨rfl, fun A P Q Qf => Nat.le_trans (h3 A P Q) (tpart_le _ _ _ _ _ _ _ _)⟩⟩

inductive PthM : List Cl → List Sh → Bool → Nat → Nat → Nat → Nat → Bool → Nat → Prop
  | nil (b : Bool) (j i : Nat) : PthM [] [] b j i j i b 1
  | cons {c : Cl} {cs : List Cl} {y : Sh} {ys : List Sh} {b b' b'' : Bool} {j i j' i' j'' i'' g g' : Nat} (h : TStepM c y b j i j' i' b' g)
      (h' : PthM cs ys b' j' i' j'' i'' b'' g') : PthM (c :: cs) (y :: ys) b j i j'' i'' b'' (g * g')

theorem PthM.ge {cs : List Cl} {ys : List Sh} {b b' : Bool} {j i j' i' g : Nat} (h : PthM cs ys b j i j' i' b' g) (Φ : List Bool → Fn) (w : List Bool) :
    g * evM Φ (w ++ wd ys) b' j' i' ≤ vpM Φ cs ys w b j i := by
  induction h generalizing w with
  | nil b j i => simp [wd, vpM]
  | @cons c cs y ys b b' b'' j i j' i' j'' i'' g g' h h' ih =>
    obtain ⟨tm, h1, h2, h3⟩ := h
    simp only [vpM]
    refine Nat.le_trans ?_ (S_le_of_mem h1 fun tm => tpM c.p tm y (vpM Φ cs ys w b tm.j) (vpM Φ cs ys (w ++ [true]) b tm.j)
      (vpM Φ cs ys (w ++ [false]) b tm.j) (vpM Φ cs ys (w ++ [false]) true tm.j) i)
    subst h2
    rw [Nat.mul_assoc]
    rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, rfl, h3⟩
    · refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (h3 _ _ _ _)
      cases y with
      | w => have := ih (w ++ [true]); simpa [wd, pick] using this
      | b => have := ih (w ++ [false]); simpa [wd, pick] using this
      | _ => have := ih w; simpa [wd, pick] using this
    · refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (h3 _ _ _ _)
      have := ih (w ++ [false]); simpa [wd] using this

/-- A file without combinations: from state and digit before it to state and digit behind it. -/
def FPthM (f : Fr) (ys : List Sh) (j i j' i' g : Nat) : Prop :=
  f.mx = [] ∧ ∃ s ∈ f.inn.getD j [], ∃ s', f.out.getD s' none = some j' ∧ ∃ b, (b = true → 3 ≤ (wd ys).length) ∧
    if f.kg then ∃ v < 2, i % 8 = 7 ∧ ∃ l, l % 8 ≤ 1 ∧ i' = l / 8 * 8 + 7 ∧ PthM f.cs ys false s (i - 7 + v) s' l b g
    else PthM f.cs ys false s i s' i' b g

theorem FPthM.ge {f : Fr} {ys : List Sh} {j i j' i' g : Nat} (h : FPthM f ys j i j' i' g) (Φ : List Bool → Fn) :
    g * Φ (wd ys) j' i' ≤ fpM f ys Φ j i := by
  obtain ⟨hm, s, hs, s', ho, b, hb, h⟩ := h
  have ho' : ∀ N i, f.o N s' i = N j' i := by intro N i; unfold Fr.o; rw [ho, hm]; rfl
  have hev : ∀ Ψ : List Bool → Fn, evM Ψ (wd ys) b = Ψ (wd ys) := fun Ψ => by
    funext j i; unfold evM; exact ite_eq_right fun h => by have := hb h.1; omega
  unfold fpM
  refine Nat.le_trans ?_ (S_le_of_mem hs fun s => if f.kg = true then dOut (vpM (fun w s => dIn (f.o (Φ w) s)) f.cs ys [] false s) i
    else vpM (fun w => f.o (Φ w)) f.cs ys [] false s i)
  cases hk : f.kg with
  | false =>
    simp only [hk, Bool.false_eq_true, ite_false] at h ⊢
    have := h.ge (fun w => f.o (Φ w)) []
    rwa [List.nil_append, hev, ho'] at this
  | true =>
    simp only [hk, ite_true] at h ⊢
    obtain ⟨v, hv, h7, l, h1, rfl, hp⟩ := h
    have := hp.ge (fun w s => dIn (f.o (Φ w) s)) []
    rw [List.nil_append, hev] at this
    simp only [dIn, h1, ite_true, ho'] at this
    simp only [dOut, h7, ite_true]
    refine Nat.le_trans this ?_
    match v, hv with
    | 0, _ => exact Nat.le_add_right _ _
    | 1, _ => rw [show i - 7 + 1 = i - 6 by omega]; exact Nat.le_add_left _ _

theorem bpM_ge (H : PS → Nat → Nat) (fl : Nat → Fr) (co : Nat → List Sh) (J B g : Nat → Nat) (π : Nat → PS)
    (hπ : ∀ d < 8, π (d + 1) = acW φ d (π d) (wd (co d)))
    (hp : ∀ d < 8, FPthM (fl d) (co d) (J d) (B d) (J (d + 1)) (B (d + 1)) (g d)) (k : Nat) (hk : k ≤ 8) :
    ((List.range k).map fun j => g (7 - j)).prod * H (π 8) (B 8) ≤
      bpM φ H fl k ((List.range k).reverse.map fun j => co (7 - j)) (π (8 - k)) (J (8 - k)) (B (8 - k)) := by
  induction k with
  | zero => simp [bpM]
  | succ k ih =>
    have e1 : (List.range (k + 1)).reverse.map (fun j => co (7 - j)) =
        co (7 - k) :: (List.range k).reverse.map fun j => co (7 - j) := by
      rw [List.range_succ, List.reverse_append]; rfl
    have e2 : ((List.range (k + 1)).map fun j => g (7 - j)).prod =
        ((List.range k).map fun j => g (7 - j)).prod * g (7 - k) := by
      rw [List.range_succ, List.map_append, List.prod_append]; simp
    rw [e1, e2]
    show _ ≤ fpM (fl (7 - k)) (co (7 - k)) (fun w => bpM φ H fl k
      ((List.range k).reverse.map fun j => co (7 - j)) (acW φ (7 - k) (π (8 - (k + 1))) w)) (J (8 - (k + 1))) (B (8 - (k + 1)))
    have h1 := (hp (7 - k) (by omega)).ge fun w => bpM φ H fl k ((List.range k).reverse.map fun j => co (7 - j))
      (acW φ (7 - k) (π (7 - k)) w)
    rw [show 8 - (k + 1) = 7 - k by omega]
    refine Nat.le_trans ?_ h1
    have h2 := ih (by omega)
    rw [show 8 - k = 7 - k + 1 by omega, hπ (7 - k) (by omega)] at h2
    have h3 := Nat.mul_le_mul_left (g (7 - k)) h2
    refine Nat.le_trans (Nat.le_of_eq ?_) h3
    ac_rfl

end Chess.R7.W
