import ChessBound.R9Main
import ChessBound.R7Link
/-!
# Pawn run of stage C: files with a forced white pawn

One white pawn stands on the square `(q, r0)`, its file has at most two pawns. The files are those of the main table (`fileG`, `fileG1`), changed by `trF`: the
marked square takes a white pawn only; the marks of `M`'s king (white pawns only) are kept on the files next to `x`, on the others the square takes any pawn.
-/

namespace Chess.R7.W
open Count R5 R6 DC

/-! ## The pawn state: more than two pawns on file `q` are dead -/

def deadS : PS := ⟨17, 0, 0, 0⟩
def acP (q d : Nat) (π : PS) (w : List Bool) : PS := if d = q ∧ 3 ≤ w.length then deadS else act d π w

def UUP (q : Nat) (H : PS → Nat → Nat) : Nat → PS → List Nat → Nat → Nat
  | 0, π, _, i => H π i
  | k + 1, π, κ, i => S (tw (κ.headD 0)) fun w => UUP q H k (acP q (7 - k) π w) κ.tail i

def VFP (q : Nat) (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → PS → Fn
  | 0, π => fun _ i => H π i
  | k + 1, π => fv7 (fl (7 - k)) fun w => VFP q H fl k (acP q (7 - k) π w)

theorem VFP_le (q : Nat) (H : PS → Nat → Nat) {fl : Nat → Fr} (hf : Ep.FlOK7 fl) (k : Nat) (π : PS) (j i : Nat) :
    VFP q H fl k π j i ≤ Ep.TT7 fl k (UUP q H k π) j i := by
  induction k generalizing π j i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [VFP, Ep.TT7]
    refine Nat.le_trans (Ep.file7_le (hf (7 - k) (by omega)) _ j i) (Ep.ET7_mono _ (fun τ _ j _ i => ?_) j i)
    refine Nat.le_trans (S_mono fun w _ => ih _ j i) ?_
    rw [Ep.S_TT7]
    exact Nat.le_refl _

theorem VFP_le_HC (q : Nat) {H : PS → Nat → Nat} {B : Mch} {top : Nat → Nat → Nat} {fl : Nat → Fr} (hf : Ep.FlOK7 fl) {k t E E' : Nat} {π : PS}
    (h : ∀ κ, Ep.Adm7 fl k κ → ∀ i, E * UUP q H k π κ i ≤ E' * CC B top k t κ i) (j i : Nat) :
    E * VFP q H fl k π j i ≤ E' * Ep.HC7 B top fl k t j i := by
  refine Nat.le_trans (Nat.mul_le_mul_left E (VFP_le q H hf k π j i)) ?_
  rw [Ep.HC7_eq, ← Ep.TT7_smul, ← Ep.TT7_smul]
  exact Ep.TT7_mono fl k h j i

def bpP (q : Nat) (H : PS → Nat → Nat) (fl : Nat → Fr) : Nat → List (List Sh) → PS → Fn
  | 0, _, π => fun _ i => H π i
  | _ + 1, [], _ => fun _ _ => 0
  | k + 1, ys :: R, π => fp7 (fl (7 - k)) ys fun w => bpP q H fl k R (acP q (7 - k) π w)

theorem VFP_eq (q : Nat) (H : PS → Nat → Nat) (fl : Nat → Fr) (hl : ∀ d < 8, (fl d).cs.length = 8) (k : Nat) (π : PS) (j i : Nat) :
    VFP q H fl k π j i = S (pi (List.replicate k Cols)) fun R => bpP q H fl k R π j i := by
  induction k generalizing π j i with
  | zero => simp [VFP, bpP, pi]
  | succ k ih =>
    simp only [VFP, bpP, List.replicate_succ, S_pi_cons]
    rw [fv7_eq _ (hl _ (by omega))]
    apply S_congr; intro ys _
    rw [S_fp7]
    refine congrArg (fun Φ => fp7 _ ys Φ j i) (funext fun w => funext fun j => funext fun i => ?_)
    exact ih _ _ _

theorem bpP_ge (q : Nat) (H : PS → Nat → Nat) (fl : Nat → Fr) (co : Nat → List Sh) (J B g : Nat → Nat) (π : Nat → PS)
    (hπ : ∀ d < 8, π (d + 1) = acP q d (π d) (wd (co d)))
    (hp : ∀ d < 8, FPth7 (fl d) (co d) (J d) (B d) (J (d + 1)) (B (d + 1)) (g d)) (k : Nat) (hk : k ≤ 8) :
    ((List.range k).map fun j => g (7 - j)).prod * H (π 8) (B 8) ≤
      bpP q H fl k ((List.range k).reverse.map fun j => co (7 - j)) (π (8 - k)) (J (8 - k)) (B (8 - k)) := by
  induction k with
  | zero => simp [bpP]
  | succ k ih =>
    have e1 : (List.range (k + 1)).reverse.map (fun j => co (7 - j)) =
        co (7 - k) :: (List.range k).reverse.map fun j => co (7 - j) := by
      rw [List.range_succ, List.reverse_append]; rfl
    have e2 : ((List.range (k + 1)).map fun j => g (7 - j)).prod =
        ((List.range k).map fun j => g (7 - j)).prod * g (7 - k) := by
      rw [List.range_succ, List.map_append, List.prod_append]; simp
    rw [e1, e2]
    show _ ≤ fp7 (fl (7 - k)) (co (7 - k)) (fun w => bpP q H fl k
      ((List.range k).reverse.map fun j => co (7 - j)) (acP q (7 - k) (π (8 - (k + 1))) w)) (J (8 - (k + 1))) (B (8 - (k + 1)))
    have h1 := (hp (7 - k) (by omega)).ge fun w => bpP q H fl k ((List.range k).reverse.map fun j => co (7 - j))
      (acP q (7 - k) (π (7 - k)) w)
    rw [show 8 - (k + 1) = 7 - k by omega]
    refine Nat.le_trans ?_ h1
    have h2 := ih (by omega)
    rw [show 8 - k = 7 - k + 1 by omega, hπ (7 - k) (by omega)] at h2
    have h3 := Nat.mul_le_mul_left (g (7 - k)) h2
    refine Nat.le_trans (Nat.le_of_eq ?_) h3
    ac_rfl

/-! ## Changed cells -/

/-- Any pawn instead of a white one. -/
def rlx : Tm → Tm | .wp e j => .pn e j | tm => tm
/-- A white pawn only. -/
def frc : Tm → Option Tm | .wp e j => some (.wp e j) | .pn e j => some (.wp e j) | _ => none
def rlxC (c : Cl) : Cl := ⟨c.p, c.t.map fun l => l.map rlx⟩
def frcC (c : Cl) : Cl := ⟨c.p, c.t.map fun l => l.filterMap frc⟩
/-- Cell `r` of file `d`. -/
def trC (q r0 x d r : Nat) (c : Cl) : Cl :=
  if d = q then (if r = r0 then frcC c else rlxC c) else if d + 1 = x ∨ d = x + 1 then c else rlxC c
def trL (g : Nat → Cl → Cl) : Nat → List Cl → List Cl
  | _, [] => []
  | r, c :: cs => g r c :: trL g (r + 1) cs
def trF (q r0 x : Nat) (fl : Nat → Fr) (d : Nat) : Fr := { fl d with cs := trL (trC q r0 x d) 0 (fl d).cs }

theorem trL_length (g : Nat → Cl → Cl) (r : Nat) (cs : List Cl) : (trL g r cs).length = cs.length := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih => simp [trL, ih]

theorem getD_map_nil (t : List (List Tm)) (g : List Tm → List Tm) (h0 : g [] = []) (j : Nat) : (t.map g).getD j [] = g (t.getD j []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t[j]? <;> simp [h0]

theorem TStep.rlx {c : Cl} {y : Sh} {j i j' i' g : Nat} (h : TStep c y j i j' i' g) : TStep (rlxC c) y j i j' i' g := by
  obtain ⟨tm, h1, h2, h3⟩ := h
  refine ⟨W.rlx tm, ?_, ?_, fun A P Q => Nat.le_trans (h3 A P Q) ?_⟩
  · show W.rlx tm ∈ (c.t.map _).getD j []
    rw [getD_map_nil _ _ rfl]; exact List.mem_map.2 ⟨tm, h1, rfl⟩
  · rw [← h2]; cases tm <;> rfl
  · show tpart c.p tm y A P Q i ≤ tpart c.p (W.rlx tm) y A P Q i
    cases tm <;> try exact Nat.le_refl _
    unfold tpart W.rlx
    simp only [Tm.pw, Tm.sp, Tm.c, ite_true, Bool.false_eq_true, ite_false]
    cases y <;> first | exact Nat.le_refl _ | (simp only [cst, cst.pwn]; repeat' split) <;> first | exact Nat.zero_le _ | exact Nat.le_refl _

theorem TStep.frc {c : Cl} {j i j' i' g : Nat} (h : TStep c .w j i j' i' g) (hg : 0 < g) : TStep (frcC c) .w j i j' i' g := by
  obtain ⟨tm, h1, h2, h3⟩ := h
  have hpw : tm.pw = true := by
    cases hh : tm.pw with
    | true => rfl
    | false =>
      exfalso
      have := h3 (fun _ => 0) (fun _ => 1) fun _ => 0
      unfold tpart at this
      rw [hh] at this
      have e : cst (tm.c c.p) .w (fun _ => 0) (fun _ => 0) (fun _ => 0) i = 0   := by simp only [cst, cst.pwn]; cases tm.c c.p <;> simp
      simp only [Bool.false_eq_true, ite_false, e, pick] at this
      omega
  obtain ⟨tm', h4, h5, h6⟩ : ∃ tm', W.frc tm = some tm' ∧ tm'.j = tm.j ∧ ∀ A P Q, tpart c.p tm .w A P Q i ≤ tpart c.p tm' .w A P Q i := by
    cases tm with
    | pn e k =>
      refine ⟨.wp e k, rfl, rfl, fun A P Q => ?_⟩
      unfold tpart
      simp only [Tm.pw, Tm.sp, Tm.c, ite_true, Bool.false_eq_true, ite_false]
      exact Nat.le_of_eq (by simp [cst])
    | wp e k => exact ⟨.wp e k, rfl, rfl, fun _ _ _ => Nat.le_refl _⟩
    | _ => cases hpw
  refine ⟨tm', ?_, h5.trans h2, fun A P Q => Nat.le_trans (h3 A P Q) (h6 A P Q)⟩
  show tm' ∈ (c.t.map _).getD j []
  rw [getD_map_nil _ _ rfl]; exact List.mem_filterMap.2 ⟨tm, h1, h4⟩

theorem Pth7.tr {q r0 x d : Nat} {cs : List Cl} {ys : List Sh} {j i j' i' g : Nat} (h : Pth7 cs ys j i j' i' g) (hg : 0 < g) (r : Nat)
    (hw : d = q → r ≤ r0 → ∀ y, ys[r0 - r]? = some y → y = .w) : Pth7 (trL (trC q r0 x d) r cs) ys j i j' i' g := by
  induction h generalizing r with
  | nil j i => exact .nil j i
  | @cons c cs y ys j i j' i' j'' i'' g g' h h' ih =>
    have hg1 : 0 < g := Nat.pos_of_ne_zero fun h => by rw [h] at hg; simp at hg
    have hg2 : 0 < g' := Nat.pos_of_ne_zero fun h => by rw [h] at hg; simp at hg
    refine .cons ?_ (ih hg2 (r + 1) fun h1 h2 y hy => hw h1 (by omega) y ?_)
    · unfold trC
      split
      · rename_i hd
        split
        · rename_i hr
          have : y = .w := hw hd (by omega) y (by rw [hr, Nat.sub_self]; rfl)
          subst this; exact TStep.frc h hg1
        · exact TStep.rlx h
      · split
        · exact h
        · exact TStep.rlx h
    · rw [show r0 - r = (r0 - (r + 1)) + 1 by omega, List.getElem?_cons_succ]; exact hy

theorem FPth7.tr {q r0 x d : Nat} {fl : Nat → Fr} {ys : List Sh} {j i j' i' g : Nat} (h : FPth7 (fl d) ys j i j' i' g) (hg : 0 < g)
    (hw : d = q → ∀ y, ys[r0]? = some y → y = .w) : FPth7 (trF q r0 x fl d) ys j i j' i' g := by
  obtain ⟨h1, s, h2, s', h3, h4⟩ := h
  refine ⟨h1, s, h2, s', h3, ?_⟩
  show if (fl d).kg then _ else _
  cases hk : (fl d).kg with
  | true =>
    rw [hk] at h4
    simp only [ite_true] at h4 ⊢
    obtain ⟨v, a1, a2, l, a3, a4, a5⟩ := h4
    exact ⟨v, a1, a2, l, a3, a4, Pth7.tr a5 hg 0 fun h _ => hw h⟩
  | false =>
    rw [hk] at h4
    simp only [Bool.false_eq_true, ite_false] at h4 ⊢
    exact Pth7.tr h4 hg 0 fun h _ => hw h

/-! ## The run -/

/-- Paths for all shapes. -/
def Paths (F R df dr : Nat) (fl : Nat → Fr) (G : (Nat → Nat → Sh) → Nat → Nat) : Prop :=
  (∀ d < 8, (fl d).cs.length = 8) ∧ ∀ u, Shp u F R df dr → ∃ J : Nat → Nat, J 0 = 0 ∧
    ∀ d < 8, FPth7 (fl d) (colOf u d) (J d) (Bix u F R d) (J (d + 1)) (Bix u F R (d + 1)) (G u d)

/-- The shapes of the pawn run. -/
def AP (q r0 : Nat) (u : Nat → Nat → Sh) : Prop := u q r0 = .w ∧ (wd (colOf u q)).length ≤ 2

theorem prod_zero_of {l : List Nat} (h : 0 ∈ l) : l.prod = 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.1 h with h | h
    · rw [← h, Nat.zero_mul]
    · rw [ih h, Nat.mul_zero]

theorem RunA.ofP {q r0 x F R df dr : Nat} (hr0 : r0 < 8) {fl : Nat → Fr} {G : (Nat → Nat → Sh) → Nat → Nat} (hp : Paths F R df dr fl G) {H : PS → Nat → Nat} {X : Nat}
    (hX : S (List.range 8) (fun s => VFP q H (trF q r0 x fl) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RunA (AP q r0) F R df dr (fun u => ((List.range 8).map (G u)).prod) H X := fun Q g h => by
  refine Nat.le_trans ?_ hX
  have hl : ∀ d < 8, (trF q r0 x fl d).cs.length = 8 := fun d hd => (trL_length _ _ _).trans (hp.1 d hd)
  rw [show (fun s => VFP q H (trF q r0 x fl) 8 ⟨0, 0, 0, 0⟩ 0 s) = fun s => S (pi (List.replicate 8 Cols)) fun l =>
    bpP q H (trF q r0 x fl) 8 l ⟨0, 0, 0, 0⟩ 0 s from funext fun s => VFP_eq q H _ hl 8 _ 0 s]
  rw [S_comm]
  apply S_mono
  intro l hl'
  split
  · rename_i hq
    obtain ⟨u, rfl, h1, h3, h2⟩ := h l hl' hq
    by_cases h0 : ∃ d < 8, G u d = 0
    · obtain ⟨d, hd, h0⟩ := h0
      have : ((List.range 8).map (G u)).prod = 0 := prod_zero_of (List.mem_map.2 ⟨d, List.mem_range.2 hd, h0⟩)
      simp only [this, Nat.zero_mul] at h2
      exact Nat.le_trans h2 (Nat.zero_le _)
    obtain ⟨J, j0, hJ⟩ := hp.2 u h1
    have := bpP_ge q H (trF q r0 x fl) (colOf u) J (Bix u F R) (G u) (pst u) (fun d _ => by
        unfold acP
        rw [ite_eq_right]
        · rfl
        · rintro ⟨rfl, h⟩; exact absurd h3.2 (by omega))
      (fun d hd => FPth7.tr (hJ d hd) (Nat.pos_of_ne_zero fun h => h0 ⟨d, hd, h⟩) fun h y hy => by
        subst h
        unfold colOf at hy
        rw [List.getElem?_map, List.getElem?_range hr0] at hy
        injection hy with hy
        rw [← hy]; exact h3.1) 8 (Nat.le_refl _)
    rw [prod_reverse8] at this
    have e : Bix u F R (8 - 8) = enc (bord u F R 0) := by simp [Bix, offs]
    rw [e, Nat.sub_self, j0] at this
    refine Nat.le_trans (Nat.le_trans h2 this) ?_
    exact S_le_of_mem (List.mem_range.2 (enc_lt _)) fun s => bpP q H (trF q r0 x fl) 8 (cols u) ⟨0, 0, 0, 0⟩ 0 s
  · exact Nat.zero_le _

theorem paths_G {val : Of → Nat} (hv : ValOK val) (E : Nat → Nat → Nat) (K : Nat) {DK F R df dr : Nat} (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) :
    Paths F R df dr (fileG val E K DK F R df dr) fun u f => ((List.range 8).map (gwV E (VG val E K) u DK F R df dr f)).prod :=
  ⟨fun d _ => by simp [fileG, fileV], fun u h => ⟨fun f => enc (kF u DK df dr f), kF_zero, fun _ hd => fileV_pth h (VG_ok hv E K) hdf hdr hDK hd⟩⟩

theorem paths_1 {val : Of → Nat} (hv : ValOK val) (e K DK : Nat) {F R df dr : Nat} :
    Paths F R df dr (fileG1 val e K DK F R df dr) fun u f => ((List.range 8).map (gw1 u F R (fun _ _ => e) (W1 val DK df dr e K) (fun _ _ => 0) f)).prod :=
  ⟨fun d _ => by simp [fileG1, file1], fun _ h => ⟨fun _ => 0, rfl, fun _ hd => file1_pth (C := fun _ _ => 0) h (W1_g hv DK df dr e K) (fun _ _ _ _ => trivial) hd⟩⟩

theorem RBA.mkP {q r0 x DK F R df dr : Nat} {val : Of → Nat} {E : Nat → Nat → Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat} (hv : ValOK val)
    (hs : (Nat.ble 1 K && Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 DK && Nat.blt r0 8) = true)
    (hX : S (List.range 8) (fun s => VFP q H (trF q r0 x (fileG val E K DK F R df dr)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RBA (AP q r0) DK F R df dr val K (R5.PP (eK7 E F R df dr)) H X := by
  simp only [Bool.and_eq_true] at hs
  refine ⟨_, RunA.ofP (Nat.le_of_ble_eq_true hs.2) (paths_G hv E K (Nat.le_of_ble_eq_true hs.1.1.1.2) (Nat.le_of_ble_eq_true hs.1.1.2) (Nat.le_of_ble_eq_true hs.1.2)) hX, fun u h => ?_⟩
  rw [ofl_prod]
  refine PP_ge (g := gwV E (VG val E K) u DK F R df dr) fun f hf r hr => gwt_ge h hf hr fun _ => ?_
  exact ceil_ge _ (Nat.le_of_ble_eq_true hs.1.1.1.1)

theorem RBA.mkP1 {q r0 x DK F R df dr : Nat} {val : Of → Nat} {e : Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat} (hv : ValOK val)
    (hs : (Nat.ble 1 K && Nat.blt dr 8 && Nat.blt r0 8) = true)
    (hX : S (List.range 8) (fun s => VFP q H (trF q r0 x (fileG1 val e K DK F R df dr)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) :
    RBA (AP q r0) DK F R df dr val K (EwB F R df dr e) H X := by
  simp only [Bool.and_eq_true] at hs
  have hK := Nat.le_of_ble_eq_true hs.1.1
  have hdr : dr < 8 := Nat.le_of_ble_eq_true hs.1.2
  refine ⟨_, RunA.ofP (Nat.le_of_ble_eq_true hs.2) (paths_1 hv e K DK) hX, fun u h => ?_⟩
  -- as in `RB.ofG1`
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
  exact key _ _ (clP_or (u := u) (DK := DK) hdr hf hr hne)

/-! ## The machine: no functions for three and more pawns on file `q` -/

/-- `B'` is `B` without the types 3 to 6. -/
def EqZ (B B' : Mch) : Prop := ∀ d t, ∀ τ < 10, B' d t τ = if 3 ≤ τ ∧ τ < 7 then [] else B d t τ
/-- The machine of an evaluation. -/
def BZ (q : Nat) (B B' : Mch) : Mch := fun d => bif Nat.beq d q then B' d else B d

/-- Three to six pawns on file `q`. -/
def bdT (q : Nat) : Nat → List Nat → Prop
  | 0, _ => False
  | k + 1, κ => (7 - k = q ∧ 3 ≤ κ.headD 0 ∧ κ.headD 0 < 7) ∨ bdT q k κ.tail

theorem UUP_dead (q : Nat) {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (h : π.dead) (κ : List Nat)
    (i : Nat) : UUP q H k π κ i = 0 := by
  induction k generalizing π κ with
  | zero => exact hH π h i
  | succ k ih =>
    refine S_eq_zero fun w _ => ih _ ?_ _
    unfold acP
    split
    · unfold deadS PS.dead; simp
    · simp only [PS.dead, act, actG] at *
      omega

theorem UUP_bad (q : Nat) {H : PS → Nat → Nat} (hH : ∀ π, π.dead → ∀ i, H π i = 0) (k : Nat) (π : PS) (κ : List Nat) (h : bdT q k κ) (i : Nat) :
    UUP q H k π κ i = 0 := by
  induction k generalizing π κ with
  | zero => exact h.elim
  | succ k ih =>
    refine S_eq_zero fun w hw => ?_
    rcases h with ⟨h1, h2, h3⟩ | h
    · have hl := tw_len _ (by omega) w hw
      unfold lenT at hl; rw [ite_eq_left h3] at hl
      refine UUP_dead q hH k _ ?_ _ _
      unfold acP
      rw [ite_eq_left ⟨h1, by omega⟩]; unfold deadS PS.dead; simp
    · exact ih _ _ h

theorem UUP_good (q : Nat) (H : PS → Nat → Nat) (k : Nat) (π : PS) (κ : List Nat) (hl : κ.length = k) (hκ : ∀ τ ∈ κ, τ < 10) (h : ¬bdT q k κ) (i : Nat) :
    UUP q H k π κ i = UU H k π κ i := by
  induction k generalizing π κ with
  | zero => rfl
  | succ k ih =>
    cases κ with
    | nil => simp at hl
    | cons τ κ =>
      have h := not_or.1 h
      simp only [UUP, UU, List.headD_cons, List.tail_cons] at h ⊢
      apply S_congr; intro w hw
      have e : acP q (7 - k) π w = act (7 - k) π w := by
        unfold acP
        refine ite_eq_right ?_
        rintro ⟨h1, h2⟩
        have h3 := tw_len τ (hκ τ List.mem_cons_self) w hw
        refine h.1 ⟨h1, ?_⟩
        unfold lenT at h3
        split at h3
        · omega
        · split at h3 <;> omega
      rw [e]
      exact ih _ κ (by simpa using hl) (fun τ h => hκ τ (List.mem_cons_of_mem _ h)) h.2

theorem CC_BZ (q : Nat) {B B' : Mch} (hB : EqZ B B') (v : Nat → Nat → Nat) (k t : Nat) (κ : List Nat) (hl : κ.length = k) (hκ : ∀ τ ∈ κ, τ < 10)
    (h : ¬bdT q k κ) (i : Nat) : CC (BZ q B B') v k t κ i = CC B v k t κ i := by
  induction k generalizing t κ with
  | zero => rfl
  | succ k ih =>
    cases κ with
    | nil => simp at hl
    | cons τ κ =>
      have h := not_or.1 h
      simp only [CC, List.headD_cons, List.tail_cons] at h ⊢
      have e : BZ q B B' (7 - k) t τ = B (7 - k) t τ := by
        unfold BZ
        cases hq : Nat.beq (7 - k) q with
        | false => rfl
        | true =>
          simp only [Bool.cond_true]
          rw [hB _ _ _ (hκ τ List.mem_cons_self), ite_eq_right]
          exact fun h1 => h.1 ⟨Nat.eq_of_beq_eq_true hq, h1⟩
      rw [e]
      apply S_congr; intro z _
      rw [ih _ κ (by simpa using hl) (fun τ h => hκ τ (List.mem_cons_of_mem _ h)) h.2]

/-- Conditions on the files: squares for white pawns only stand next to file `x`. -/
def flP (x : Nat) (fl : Nat → Fr) : Bool :=
  (List.range 8).all fun d => Ep.okF (fl d) && (!(fl d).cs.any Cl.sp || (Nat.beq d (x + 1) || Nat.beq x (d + 1)))

theorem flP_sp {x : Nat} {fl : Nat → Fr} (h : flP x fl = true) (k : Nat) {κ : List Nat} (hk : Ep.Adm7 fl k κ) : SpL x k κ := by
  induction k generalizing κ with
  | zero => exact hk
  | succ k ih =>
    cases κ with
    | nil => exact hk.elim
    | cons τ κ =>
      refine ⟨?_, ih hk.2⟩
      have h1 := List.all_eq_true.1 h (7 - k) (List.mem_range.2 (by omega))
      rw [Bool.and_eq_true] at h1
      simp only [spB, Bool.or_eq_true, Bool.and_eq_true]
      rcases hk.1 with h2 | ⟨h3, h4, _⟩
      · exact .inl (Nat.ble_eq_true_of_le h2)
      · refine .inr ⟨Nat.ble_eq_true_of_le h4, ?_⟩
        have := h1.2
        rw [h3] at this
        simpa using this

theorem adm_len {fl : Nat → Fr} (k : Nat) {κ : List Nat} (h : Ep.Adm7 fl k κ) : κ.length = k ∧ ∀ τ ∈ κ, τ < 10 := by
  induction k generalizing κ with
  | zero => cases h; simp
  | succ k ih =>
    cases κ with
    | nil => exact h.elim
    | cons τ κ =>
      have := ih h.2
      refine ⟨by simp [this.1], fun x hx => ?_⟩
      cases hx with
      | head => rcases h.1 with h2 | ⟨_, h4, _⟩ <;> omega
      | tail _ hx => exact this.2 x hx

/-- The exact value of the pawn run from the evaluated one. -/
theorem runP {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {sg φ : Nat → Nat} {w lam n : Nat} {V : P Nat n} {B B' : Mch} {E E' : Nat}
    (M : Chess.R7.Mach7 c K sg w V B E E') (hZ : EqZ B B') {T : P (P Nat 5) n} (hT : topOK φ sg w lam V T) {q x : Nat} (hx : x < 8) {fl : Nat → Fr} (hfl : flP x fl = true)
    {e v X : Nat} (h : S (List.range 8) (fun i => Ep.HC7 (BZ q B B') (topG T) fl 8 0 0 i) ≤ e * v) (hX : E' * 2 ^ lam * (e * v) / E ≤ X) :
    S (List.range 8) (fun s => VFP q (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X := by
  obtain ⟨⟨T0, hR, hI⟩, hE⟩ := M
  have hok : Ep.FlOK7 fl := fun d hd => by
    have := List.all_eq_true.1 hfl d (List.mem_range.2 hd)
    rw [Bool.and_eq_true] at this; exact this.1
  have h1 : ∀ i, E * VFP q (Hv (Chess.R7.hF φ c K)) fl 8 ⟨0, 0, 0, 0⟩ 0 i ≤ E' * 2 ^ lam * Ep.HC7 (BZ q B B') (topG T) fl 8 0 0 i := fun i =>
    VFP_le_HC q hok (fun κ hκ i => by
      obtain ⟨hl, hκ10⟩ := adm_len 8 hκ
      by_cases hb : bdT q 8 κ
      · rw [UUP_bad q (Hv_dead _) 8 _ κ hb]; exact Nat.zero_le _
      rw [UUP_good q _ 8 _ κ hl hκ10 hb, CC_BZ q hZ _ 8 _ κ hl hκ10 hb]
      have h2 := hR x hx _ 0 hI κ (flP_sp hfl 8 hκ) i
      rw [S_cons, S_nil, Nat.one_mul, Nat.add_zero] at h2
      have e1 : Hv (Chess.R7.hF φ c K) = fun π i => φ (i / 8) * Hv (hC c K) π i := by funext π i; exact Hv_hF φ c K π i
      rw [e1, UU_scale]
      have h3 : φ (i / 8) * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i ≤ 2 ^ lam * CC B (topG T) 8 0 κ i := by
        rw [CC_scale B (dgT w V) sg, ← CC_smul B (topG T)]
        have := CC_scale B (dgT w V) (fun i => φ i * sg i) 8 0 κ i
        rw [show φ (i / 8) * (sg (i / 8) * CC B (dgT w V) 8 0 κ (i / 8)) = φ (i / 8) * sg (i / 8) * CC B (dgT w V) 8 0 κ (i / 8) by
          rw [Nat.mul_assoc], ← this]
        exact CC_mono (fun t i => by rw [Nat.mul_assoc]; exact hT.le t i) 8 0 κ i
      calc E * (φ (i / 8) * UU (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ i) = φ (i / 8) * (E * UU (Hv (hC c K)) 8 ⟨0, 0, 0, 0⟩ κ i) := by ac_rfl
        _ ≤ φ (i / 8) * (E' * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i) := Nat.mul_le_mul_left _ h2
        _ = E' * (φ (i / 8) * CC B (fun t i => sg (i / 8) * dgT w V t (i / 8)) 8 0 κ i) := by ac_rfl
        _ ≤ E' * (2 ^ lam * CC B (topG T) 8 0 κ i) := Nat.mul_le_mul_left _ h3
        _ = _ := by rw [Nat.mul_assoc]) 0 i
  have h2 := S_mono (l := List.range 8) fun i _ => h1 i
  rw [S_mul_left, S_mul_left] at h2
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left _ h)
  refine Nat.le_trans ?_ hX
  rw [Nat.le_div_iff_mul_le hE, Nat.mul_comm]
  exact h3

end Chess.R7.W
