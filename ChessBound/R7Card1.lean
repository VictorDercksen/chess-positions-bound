import ChessBound.R7Shp2
import ChessBound.R7Few
import ChessBound.R7Sym
/-!
# The number of boards of a pair of kings, at most one checker

Everything is stated for any table of constants `C` and any values `h` at the end; `R6.TableS1` is one case.
-/

namespace Chess.R7
open Count R5 R6 DC

/-! ## The pieces satisfy the conditions -/

theorem within_hits {b : Board} {DK df dr f r : Nat} (hdf : df < 8) (hdr : dr < 8) (hf : f < 8) (hr : r < 8) {c : Color} {kd : Kind}
    (hp : b (qs f r) = some ⟨c, kd⟩) (h : hits (dcl6 DK (ub b) df dr f r) kd = true) :
    hits (mcls (ub b) df dr f r) kd = true ∧ within b DK (qs df dr) (qs f r) = true := by
  have hd : distK (qs df dr) (qs f r) = max (absd f df) (absd r dr) := by
    have e1 : ∀ {f r}, f < 8 → r < 8 → file (qs f r) = f ∧ rank (qs f r) = r := by
      intro f r h1 h2; simp only [file, rank, qs]; omega
    unfold distK
    rw [(e1 hf hr).1, (e1 hf hr).2, (e1 hdf hdr).1, (e1 hdf hdr).2]
    unfold absd; omega
  unfold within
  rw [hp, hd]
  unfold dcl6 at h
  cases hm : mcls (ub b) df dr f r with
  | h =>
    rw [hm] at h
    refine ⟨h, ?_⟩
    cases kd <;> simp [hits] at h ⊢
  | _ =>
    rw [hm] at h; dsimp only at h
    split at h
    · rename_i h1; exact ⟨h, by simp [h1]⟩
    · cases kd <;> simp [hits] at h

/-- `okL` for the classes to distance `DK`. -/
theorem okL6 {DK : Nat} {b : Board} (h : Nrm b) (hr : One DK .white b) {F R df dr : Nat} (hk : Kg b F R df dr) :
    okL (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) (tau b) = true := by
  have h0 := okL_board h hk
  have hz : ∀ d : Nat × Nat → Fl, ((opos (ub b)).map fun p => (⟨mcls (ub b) F R p.1 p.2, d p, (p.1 + p.2) % 2 == 0⟩ : Of)).zip (tau b) =
      (opos (ub b)).map fun p => ((⟨mcls (ub b) F R p.1 p.2, d p, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    intro d; unfold tau; rw [List.zip_map']
  unfold okL ofl6 ofl at *
  dsimp only at h0 ⊢
  rw [hz] at h0 ⊢
  have hex : ∀ c, exL c ((opos (ub b)).map fun p => ((⟨mcls (ub b) F R p.1 p.2, dcl6 DK (ub b) df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) =
      exL c ((opos (ub b)).map fun p => ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p)) := by
    intro c; unfold exL; simp only [List.countP_map]; rfl
  simp only [Bool.and_eq_true, List.length_map, hex, List.all_map] at h0 ⊢
  obtain ⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩ := h0
  refine ⟨⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩, h5⟩
  rw [List.countP_map]
  refine Nat.ble_eq_true_of_le (countP_le_one _ (opos_nodup _) _ fun x hx y hy hqx hqy => ?_)
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq] at hqx hqy
  have g : ∀ p ∈ opos (ub b), (pcAt b p).color = .white → hits (dcl6 DK (ub b) df dr p.1 p.2) (pcAt b p).kind = true →
      atkFrom b .white (qs df dr) (qs p.1 p.2) = true ∧ within b DK (qs df dr) (qs p.1 p.2) = true := by
    intro p hp h1 h2
    have hm := mem_opos hp
    have pc : b (qs p.1 p.2) = some ⟨(pcAt b p).color, (pcAt b p).kind⟩ := (pcAt_mem hm.2.2).1
    have nk : ¬(p.1 = df ∧ p.2 = dr) := by
      rintro ⟨e1, e2⟩; have hm := hm.2.2; rw [e1, e2] at hm; unfold ub at hm; rw [hk.bk] at hm; cases hm
    obtain ⟨w1, w2⟩ := within_hits hk.hdf hk.hdr hm.1 hm.2.1 pc h2
    exact ⟨hits_attack (by rw [pc, h1]) (mcls_hits (b := b) (c := .white) hk.hdf hk.hdr hm.1 hm.2.1 nk w1), w2⟩
  have g1 := g x hx hqx.1 hqx.2
  have g2 := g y hy hqy.1 hqy.2
  have := hr _ _ _ hk.bk g1.1 g1.2 g2.1 g2.2
  have := qs_inj (mem_opos hx).1 (mem_opos hx).2.1 (mem_opos hy).1 (mem_opos hy).2.1 this
  exact Prod.ext this.1 this.2

/-! ## Weights -/

theorem PP_mono {g h : Nat → Nat → Nat} (e : ∀ f < 8, ∀ r < 8, g f r ≤ h f r) : R5.PP g ≤ R5.PP h := by
  have : ∀ (l : List Nat) (g h : Nat → Nat), (∀ x ∈ l, g x ≤ h x) → (l.map g).prod ≤ (l.map h).prod := by
    intro l g h
    induction l with
    | nil => intro _; exact Nat.le_refl _
    | cons a l ih =>
      intro hh; simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (hh a List.mem_cons_self) (ih fun x hx => hh x (List.mem_cons_of_mem _ hx))
  unfold R5.PP
  exact this _ _ _ fun f hf => this _ _ _ fun r hr => e f (List.mem_range.1 hf) r (List.mem_range.1 hr)

/-- From the cells to the product: `E` factors of the cells, `w` weights of the officers in units `1 / D`. -/
theorem PP_ge {u : Nat → Nat → Sh} {g E : Nat → Nat → Nat} {w : Nat × Nat → Nat} {D : Nat}
    (h : ∀ f < 8, ∀ r < 8, E f r * (if u f r = .m then w (f, r) else 1) ≤ g f r * D ^ R5.mm (u f r)) :
    R5.PP E * ((opos u).map w).prod ≤ R5.PP g * D ^ offs u 8 := by
  have e2 : D ^ offs u 8 = R5.PP fun f r => D ^ R5.mm (u f r) := by rw [PP_pow]; rfl
  rw [PP_opos, e2, ← PP_mul, ← PP_mul]
  exact PP_mono h

theorem ceil_ge (x : Nat) {D : Nat} (hD : 0 < D) : x ≤ (x + (D - 1)) / D * D := by
  have := Nat.div_add_mod (x + (D - 1)) D
  have h2 := Nat.mod_lt (x + (D - 1)) hD
  have h3 : D * ((x + (D - 1)) / D) = (x + (D - 1)) / D * D := Nat.mul_comm _ _
  omega

/-- Factor of a cell, 1 for the kings. -/
def eK7 (E : Nat → Nat → Nat) (F R df dr f r : Nat) : Nat := if (f = F ∧ r = R) ∨ (f = df ∧ r = dr) then 1 else E f r

theorem gwt_ge {u : Nat → Nat → Sh} {F R df dr : Nat} (h : Shp u F R df dr) {f r : Nat} (hf : f < 8) (hr : r < 8) {E : Nat → Nat → Nat} {W : Fl → Nat}
    {w D : Nat} (hw : u f r = .m → E f r * w ≤ W (mcls u F R f r) * D) :
    eK7 E F R df dr f r * (if u f r = .m then w else 1) ≤ gwt u F R f r (E f r) W * D ^ R5.mm (u f r) := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  unfold eK7 gwt
  cases hu : u f r with
  | m =>
    have : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
      rintro (h1 | h1)
      · rw [hk.2 h1] at hu; cases hu
      · rw [hx.2 h1] at hu; cases hu
    rw [ite_eq_right this]; simpa [R5.mm] using hw hu
  | o => rw [ite_eq_left (.inl (hk.1 hu))]; simp [R5.mm]
  | x => rw [ite_eq_left (.inr (hx.1 hu))]; simp [R5.mm]
  | e =>
    have : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
      rintro (h1 | h1)
      · rw [hk.2 h1] at hu; cases hu
      · rw [hx.2 h1] at hu; cases hu
    rw [ite_eq_right this]; simp [R5.mm]
  | w =>
    have : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
      rintro (h1 | h1)
      · rw [hk.2 h1] at hu; cases hu
      · rw [hx.2 h1] at hu; cases hu
    rw [ite_eq_right this]; simp [R5.mm]
  | b =>
    have : ¬((f = F ∧ r = R) ∨ (f = df ∧ r = dr)) := by
      rintro (h1 | h1)
      · rw [hk.2 h1] at hu; cases hu
      · rw [hx.2 h1] at hu; cases hu
    rw [ite_eq_right this]; simp [R5.mm]

/-- Common factor of the weights, at most one checker. -/
def EwS (DK F R df dr td : Nat) : Nat := R5.PP (eK7 (cellE DK df dr td) F R df dr)

theorem cellE_pos (DK df dr td f r : Nat) : 0 < cellE DK df dr td f r := by
  have h1 : 0 < eL td ∧ 0 < eH td := by
    unfold eL eH
    rcases td with _ | _ | _ | _ | _ | _ | t <;> simp
  unfold cellE
  split
  · exact h1.1
  · exact h1.1
  · decide
  · split
    · exact h1.2
    · decide

theorem EwS_pos (DK F R df dr td : Nat) : 0 < EwS DK F R df dr td := PP_pos fun f r => by
  unfold eK7; split
  · decide
  · exact cellE_pos _ _ _ _ _ _

theorem gA7_ge {u : Nat → Nat → Sh} {DK F R df dr td : Nat} (h : Shp u F R df dr) :
    EwS DK F R df dr td * wt6 td (ofl6 DK u F R df dr) ≤ gA7 u DK F R df dr td * 1000 ^ offs u 8 := by
  have e1 : wt6 td (ofl6 DK u F R df dr) = ((opos u).map fun p => wM (mcls u F R p.1 p.2) * wD td (dcl6 DK u df dr p.1 p.2)).prod := by
    unfold wt6 ofl6; rw [List.map_map]; rfl
  rw [e1]
  refine PP_ge (g := gw7 u DK F R df dr td) fun f hf r hr => gwt_ge h hf hr fun _ => ?_
  exact ceil_ge _ (by decide : 0 < 1000)

/-! ## Bad shapes -/

/-- `z` for every class. -/
def bet7 (z : Nat) : Fl → Fl → Nat | .n, .n => 1 | .n, _ => z | _, .n => z | _, _ => z * z

theorem bet7_prod (z : Nat) (l : List Of) : (l.map fun x => bet7 z x.m x.d).prod * z ^ fre6 l = z ^ (l.length + dbl6 l) := by
  unfold fre6 dbl6
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.countP_cons, List.countP_cons, List.length_cons]
    generalize (l.map fun x => bet7 z x.m x.d).prod = A at ih ⊢
    generalize l.countP (fun x => decide (x.m = .n) && decide (x.d = .n)) = p at ih ⊢
    generalize l.countP (fun x => decide (x.m ≠ .n) && decide (x.d ≠ .n)) = q at ih ⊢
    obtain ⟨m, d, k⟩ := x
    have a : bet7 z m d * A * z ^ (p + (if (decide (m = .n) && decide (d = .n)) = true then 1 else 0)) =
        bet7 z m d * z ^ (if (decide (m = .n) && decide (d = .n)) = true then 1 else 0) * (A * z ^ p) := by
      rw [Nat.pow_add]; ac_rfl
    rw [a, ih]
    cases m <;> cases d <;> simp [bet7, Nat.pow_succ, Nat.pow_add] <;> ac_rfl

theorem bad_le {z : Nat} (hz : 2 ≤ z) (l : List Of) : bad6 l * z ^ (l.length + 1) ≤ 2 * (l.map fun x => bet7 z x.m x.d).prod := by
  have h := bet7_prod z l
  unfold bad6
  split
  · rw [Nat.zero_mul]; exact Nat.zero_le _
  · rename_i h1
    obtain ⟨e, he⟩ : ∃ e, dbl6 l = fre6 l + (e + 1) := ⟨dbl6 l - fre6 l - 1, by omega⟩
    rw [he, show fre6 l + (e + 1) - fre6 l = e + 1 by omega]
    rw [he] at h
    generalize (l.map fun x => bet7 z x.m x.d).prod = A at h ⊢
    have hz0 : 0 < z ^ fre6 l := Nat.pow_pos (by omega)
    have h2 : A = z ^ (l.length + 1) * z ^ e := by
      apply Nat.eq_of_mul_eq_mul_right hz0
      rw [h, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [h2]
    have h3 : 2 ^ e ≤ z ^ e := Nat.pow_le_pow_left hz e
    calc 2 ^ (e + 1) * z ^ (l.length + 1) = 2 * (z ^ (l.length + 1) * 2 ^ e) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 2 * (z ^ (l.length + 1) * z ^ e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)

/-- The class that an officer can have at `D`'s king, by its square. -/
def clP (DK df dr f r : Nat) : Fl :=
  match kdP DK df dr f r with | .no => if absd f df * absd r dr = 2 then .h else .n | .kd => .n | _ => .o

theorem clP_or {u : Nat → Nat → Sh} {DK df dr : Nat} (hdr : dr < 8) {f r : Nat} (hf : f < 8) (hr : r < 8) (hne : ¬(f = df ∧ r = dr)) :
    dcl6 DK u df dr f r = .n ∨ dcl6 DK u df dr f r = clP DK df dr f r ∨ (dcl6 DK u df dr f r = .g ∧ clP DK df dr f r = .o) := by
  have key := kd_step (u := u) (DK := DK) hdr hf hr hne
  dsimp only at key
  unfold clP
  have ln : ∀ o, lnC (dcl6 DK u df dr f r) = o → (o = false → dcl6 DK u df dr f r = .n) →
      dcl6 DK u df dr f r = .n ∨ dcl6 DK u df dr f r = .o ∨ (dcl6 DK u df dr f r = .g ∧ Fl.o = .o) := by
    intro o h1 h2
    cases o with
    | false => exact .inl (h2 rfl)
    | true =>
      cases hd : dcl6 DK u df dr f r with
      | n => exact .inl rfl
      | o => exact .inr (.inl rfl)
      | g => exact .inr (.inr ⟨rfl, rfl⟩)
      | h => rw [hd] at h1; cases h1
  cases hp : kdP DK df dr f r with
  | kd => rw [hp] at key; exact key.elim
  | no => rw [hp] at key; exact .inr (.inl key.2)
  | rt b nx => rw [hp] at key; obtain ⟨o, _, k2, k3, _⟩ := key; exact ln o k2 k3
  | lt b nx => rw [hp] at key; obtain ⟨o, _, k2, k3, _⟩ := key; exact ln o k2 k3

/-- Weight of an officer in the run for the bad shapes: the larger one of the possible values. -/
def Wb (e z td : Nat) (d m : Fl) : Nat :=
  (e * max (wM m * wD td d * bet7 z m d) (wM m * wD td .n * bet7 z m .n) + (1000 * z - 1)) / (1000 * z)

theorem Wb_g (e z td : Nat) (d : Fl) : Wb e z td d .g = Wb e z td d .o := by cases d <;> rfl

/-- The files for the bad shapes. -/
def fileB (DK F R df dr td e z : Nat) : Nat → Fr := file1 F R df dr (fun _ _ => e) (fun f r => Wb e z td (clP DK df dr f r)) (fun _ _ => 0)

def EwB (F R df dr e : Nat) : Nat := R5.PP (eK7 (fun _ _ => e) F R df dr)

theorem gB_ge {u : Nat → Nat → Sh} {DK F R df dr td e z : Nat} (h : Shp u F R df dr) (hdr : dr < 8) (hz : 2 ≤ z) :
    EwB F R df dr e * wt6 td (ofl6 DK u F R df dr) * bad6 (ofl6 DK u F R df dr) * z ≤
      2 * gA1 u F R (fun _ _ => e) (fun f r => Wb e z td (clP DK df dr f r)) (fun _ _ => 0) * 1000 ^ offs u 8 := by
  have hlen : (ofl6 DK u F R df dr).length = offs u 8 := by unfold ofl6; rw [List.length_map, length_opos]
  have e1 : wt6 td (ofl6 DK u F R df dr) * ((ofl6 DK u F R df dr).map fun x => bet7 z x.m x.d).prod =
      ((opos u).map fun p => wM (mcls u F R p.1 p.2) * wD td (dcl6 DK u df dr p.1 p.2) * bet7 z (mcls u F R p.1 p.2) (dcl6 DK u df dr p.1 p.2)).prod := by
    unfold wt6 ofl6
    rw [List.map_map, List.map_map]
    generalize opos u = l
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, List.prod_cons, ← ih, Function.comp]; ac_rfl
  have h1 : EwB F R df dr e * (wt6 td (ofl6 DK u F R df dr) * ((ofl6 DK u F R df dr).map fun x => bet7 z x.m x.d).prod) ≤
      gA1 u F R (fun _ _ => e) (fun f r => Wb e z td (clP DK df dr f r)) (fun _ _ => 0) * (1000 * z) ^ offs u 8 := by
    rw [e1]
    refine PP_ge (g := gw1 u F R (fun _ _ => e) (fun f r => Wb e z td (clP DK df dr f r)) (fun _ _ => 0)) fun f hf r hr => ?_
    have e0 : gw1 u F R (fun _ _ => e) (fun f r => Wb e z td (clP DK df dr f r)) (fun _ _ => 0) f r = gwt u F R f r e (Wb e z td (clP DK df dr f r)) := by
      unfold gw1; exact ite_eq_right (fun h => by cases h)
    rw [e0]
    refine gwt_ge h hf hr fun hu => ?_
    have hne : ¬(f = df ∧ r = dr) := fun h1 => by rw [(h.other f hf r hr).2 h1] at hu; cases hu
    refine Nat.le_trans (Nat.mul_le_mul_left e ?_) (ceil_ge _ (by omega : 0 < 1000 * z))
    rcases clP_or (u := u) (DK := DK) hdr hf hr hne with h2 | h2 | ⟨h2, h3⟩
    · dsimp only; rw [h2]; exact Nat.le_max_right _ _
    · dsimp only; rw [h2]; exact Nat.le_max_left _ _
    · dsimp only; rw [h2, h3]
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_max_left _ _)
      cases mcls u F R f r <;> rfl
  have h2 := bad_le hz (ofl6 DK u F R df dr)
  rw [hlen] at h2
  generalize gA1 u F R (fun _ _ => e) (fun f r => Wb e z td (clP DK df dr f r)) (fun _ _ => 0) = G at h1 ⊢
  generalize ((ofl6 DK u F R df dr).map fun x => bet7 z x.m x.d).prod = A at h1 h2
  generalize wt6 td (ofl6 DK u F R df dr) = w at h1 ⊢
  generalize bad6 (ofl6 DK u F R df dr) = B at h2 ⊢
  generalize EwB F R df dr e = E at h1 ⊢
  have hz0 : 0 < z ^ offs u 8 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right (c := z ^ offs u 8) _ hz0
  calc E * w * B * z * z ^ offs u 8 = E * w * (B * z ^ (offs u 8 + 1)) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ E * w * (2 * A) := Nat.mul_le_mul_left _ h2
    _ = 2 * (E * (w * A)) := by ac_rfl
    _ ≤ 2 * (G * (1000 * z) ^ offs u 8) := Nat.mul_le_mul_left _ h1
    _ = 2 * G * 1000 ^ offs u 8 * z ^ offs u 8 := by rw [Nat.mul_pow]; ac_rfl

/-! ## The count -/

/-- Boards in normal form with the kings on these squares and at most one checker. -/
def PosS (DK F R df dr : Nat) (b : Board) : Prop := Nrm b ∧ Kg b F R df dr ∧ One DK .white b

/-- The table for one pair of types of the kings, constants `C`. -/
def TabS1 (tm td : Nat) (C : Nat → Nat → Nat → Nat → Nat) : Prop := ∀ (l : List Of) (c : Bool) (a b f : Nat), Few6 tm td l → Col6 c l →
  l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 32 * 2 ^ 20 * 8000 ^ l.length ≤ C l.length a b f * wt6 td l * (32 + 3 * bad6 l)

/-- `h` are values at the end for the constants `C`. -/
def EndOK (C h : Nat → Nat → Nat → Nat → Nat) (Z : Nat) : Prop := ∀ n a b f, C n a b f * Z ≤ 8 ^ n * h n a b f

/-- What every board gives for the table. -/
theorem board_data {b : Board} (hn : Nrm b) {F R df dr : Nat} (hk : Kg b F R df dr) :
    offs (ub b) 8 + (pst (ub b) 8).a + (pst (ub b) 8).b ≤ 30 ∧ (pst (ub b) 8).a ≤ 8 ∧ (pst (ub b) 8).b ≤ 8 ∧
    (pst (ub b) 8).f ≤ (pst (ub b) 8).a ∧ (pst (ub b) 8).f ≤ (pst (ub b) 8).b ∧ ub b F R ≠ .m ∧ ub b df dr ≠ .m ∧
    ∀ h, Hv h (pst (ub b) 8) (Bix (ub b) F R 8) = h (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f := by
  have ha : (pst (ub b) 8).a = num b .white .pawn := by rw [pst_a, pawn_sum b .white .w rfl]
  have hb' : (pst (ub b) 8).b = num b .black .pawn := by rw [pst_b, pawn_sum b .black .b rfl]
  have h1 := hn.inv.whitePawns
  have h2 := hn.inv.blackPawns
  have h3 := hn.kcond
  rw [men_sum hn.inv, ← pst_q] at h3
  have hf := pst_pairs (ub b) 8
  refine ⟨by omega, by omega, by omega, hf.1, hf.2, by unfold ub; rw [hk.wk]; simp [shOf], by unfold ub; rw [hk.bk]; simp [shOf], fun h => ?_⟩
  have hB : Bix (ub b) F R 8 / 8 = offs (ub b) 8 := by
    unfold Bix; have := enc_lt (bord (ub b) F R 8); omega
  unfold Hv; rw [hB, ite_eq_left (by omega)]

/-- One shape. -/
theorem shapeS {DK F R df dr e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hT : TabS1 (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z)
    (hz : 2 ≤ z) {b : Board} (hn : Nrm b) (hk : Kg b F R df dr) :
    NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl6 DK (ub b) F R df dr) *
        (2 ^ 25 * Z * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e) ≤
      32 * z * EwB F R df dr e * (gA7 (ub b) DK F R df dr (ktyp df dr) * Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) +
      6 * EwS DK F R df dr (ktyp df dr) * (gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb e z (ktyp df dr) (clP DK df dr f r)) (fun _ _ => 0) *
        Hv h (pst (ub b) 8) (Bix (ub b) F R 8)) := by
  have hs := shp_board hn hk
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := board_data hn hk
  have hlen : (ofl6 DK (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl6; rw [List.length_map, length_opos]
  have hfc := few_col hk.hF hk.hR hk.hdf hk.hdr d6 d7 (opos (ub b)) (List.Sublist.refl _) (fun p => dcl6 DK (ub b) df dr p.1 p.2)
    fun p _ c hc h => dcl6_mcls hc h
  have ht := hT _ _ _ _ _ hfc.1 hfc.2 (by show (ofl6 DK (ub b) F R df dr).length + _ + _ ≤ 30; rw [hlen]; exact d1) d2 d3 d4 d5
  change NN _ _ _ (ofl6 DK (ub b) F R df dr) * 32 * 2 ^ 20 * 8000 ^ (ofl6 DK (ub b) F R df dr).length ≤
    C (ofl6 DK (ub b) F R df dr).length _ _ _ * wt6 _ (ofl6 DK (ub b) F R df dr) * (32 + 3 * bad6 (ofl6 DK (ub b) F R df dr)) at ht
  rw [hlen] at ht
  rw [d8]
  have h1 := gA7_ge (DK := DK) (td := ktyp df dr) hs
  have h2 := gB_ge (DK := DK) (td := ktyp df dr) (e := e) hs hk.hdr hz
  have h3 := hE (offs (ub b) 8) (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f
  generalize gA7 (ub b) DK F R df dr (ktyp df dr) = G at h1 ⊢
  generalize gA1 (ub b) F R (fun _ _ => e) (fun f r => Wb e z (ktyp df dr) (clP DK df dr f r)) (fun _ _ => 0) = B at h2 ⊢
  generalize EwS DK F R df dr (ktyp df dr) = E at h1 ⊢
  generalize EwB F R df dr e = E' at h2 ⊢
  generalize wt6 (ktyp df dr) (ofl6 DK (ub b) F R df dr) = w at ht h1 h2
  generalize bad6 (ofl6 DK (ub b) F R df dr) = q at ht h2
  generalize NN _ _ _ _ = x at ht ⊢
  generalize C _ _ _ _ = c at ht h3
  generalize h _ _ _ _ = v at h3 ⊢
  generalize offs (ub b) 8 = n at ht h1 h2 h3
  apply Nat.le_of_mul_le_mul_right (c := 8000 ^ n) _ (Nat.pow_pos (by decide))
  have e8 : (8000 : Nat) ^ n = 8 ^ n * 1000 ^ n := by rw [← Nat.mul_pow]
  calc x * (2 ^ 25 * Z * z * E * E') * 8000 ^ n = (x * 32 * 2 ^ 20 * 8000 ^ n) * (Z * z * E * E') := by
        rw [show (2 : Nat) ^ 25 = 32 * 2 ^ 20 from rfl]; ac_rfl
    _ ≤ (c * w * (32 + 3 * q)) * (Z * z * E * E') := Nat.mul_le_mul_right _ ht
    _ = (c * Z) * (32 * z * E' * (E * w) + 3 * E * (E' * w * q * z)) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add]; congr 1 <;> ac_rfl
    _ ≤ (8 ^ n * v) * (32 * z * E' * (G * 1000 ^ n) + 3 * E * (2 * B * 1000 ^ n)) :=
        Nat.mul_le_mul h3 (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))
    _ = (32 * z * E' * (G * v) + 6 * E * (B * v)) * 8000 ^ n := by
        rw [e8, Nat.mul_add, Nat.add_mul, show (6 : Nat) = 3 * 2 from rfl]; congr 1 <;> ac_rfl

section
variable {DK F R df dr : Nat}

theorem ofl6_congr {u v : Nat → Nat → Sh} (e : ∀ f < 8, ∀ r < 8, u f r = v f r) (hF : F < 8) (hR : R < 8) (hdf : df < 8) (hdr : dr < 8) :
    ofl6 DK u F R df dr = ofl6 DK v F R df dr := by
  unfold ofl6
  rw [opos_congr e]
  apply List.map_congr_left
  intro p hp
  have := mem_opos hp
  rw [mcls_congr e hF hR this.1 this.2.1]
  unfold dcl6
  rw [mcls_congr e hdf hdr this.1 this.2.1]

theorem tau_mem6 (b : Board) : tau b ∈ pi ((ofl6 DK (ub b) F R df dr).map fun _ => Lt) := by
  unfold tau ofl6
  rw [List.map_map]
  exact mem_pi_map _ (fun _ => Lt) _ fun p hp => (pcAt_mem (mem_opos hp).2.2).2

/-- The number of boards of a pair of kings with at most one checker, from the values of the two runs. -/
theorem pairS {e z : Nat} {C h : Nat → Nat → Nat → Nat → Nat} {Z : Nat} (hDK : 1 ≤ DK) (hdf : df < 8) (hdr : dr < 8)
    (hT : TabS1 (ktyp F R) (ktyp df dr) C) (hE : EndOK C h Z) (hz : 2 ≤ z) (he : 0 < e) (hZ : 0 < Z) {X Y : Nat}
    (hX : S (List.range 8) (fun s => VF7 (Hv h) (fileS DK F R df dr (ktyp df dr)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv h) (fileB DK F R df dr (ktyp df dr) e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y) :
    CardLE (PosS DK F R df dr) ((32 * z * EwB F R df dr e * X + 6 * EwS DK F R df dr (ktyp df dr) * Y) /
      (2 ^ 25 * Z * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e)) := by
  classical
  let D := 2 ^ 25 * Z * z * EwS DK F R df dr (ktyp df dr) * EwB F R df dr e
  have hD : 0 < D := by
    have p1 : 0 < EwS DK F R df dr (ktyp df dr) := EwS_pos _ _ _ _ _ _
    have p2 : 0 < EwB F R df dr e := PP_pos fun f r => by
      unfold eK7; split
      · decide
      · exact he
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hZ) (by omega)) p1) p2
  let valid : List (List Sh) → Bool := fun l => decide (∃ b, PosS DK F R df dr b ∧ cols (ub b) = l)
  let lt : List (List Sh) → List (List Piece) := fun l => pi ((ofl6 DK (ofCols l) F R df dr).map fun _ => Lt)
  let ok : List (List Sh) → List Piece → Bool := fun l τ =>
    okL (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) τ
  let L : List (List (List Sh) × List Piece) := (pi (List.replicate 8 Cols)).flatMap fun l => (lt l).map fun τ => (l, τ)
  have hcols : ∀ (b : Board), PosS DK F R df dr b → pst (ofCols (cols (ub b))) 8 = pst (ub b) 8 ∧
      ofl6 DK (ofCols (cols (ub b))) F R df dr = ofl6 DK (ub b) F R df dr := fun b hb =>
    ⟨pst_congr (fun f hf r hr => ofCols_eq _ hf hr) 8 (Nat.le_refl _),
      ofl6_congr (fun f hf r hr => ofCols_eq _ hf hr) hb.2.1.hF hb.2.1.hR hdf hdr⟩
  have h1 : CardLE (PosS DK F R df dr) (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (cols (ub b), tau b)) (fun x => valid x.1 && ok x.1 x.2) ?_ ?_
    · intro x y _ _ hxy
      exact code_inj (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    · intro b hb
      obtain ⟨e1, e2⟩ := hcols b hb
      refine ⟨?_, ?_⟩
      · simp only [L, List.mem_flatMap, List.mem_map]
        refine ⟨_, cols_mem _, _, ?_, rfl⟩
        simp only [lt]; rw [e2]; exact tau_mem6 b
      · simp only [Bool.and_eq_true, valid, ok, decide_eq_true_eq]
        refine ⟨⟨b, hb, rfl⟩, ?_⟩
        rw [e1, e2]; exact okL6 hb.1 hb.2.2 hb.2.1
  refine h1.mono (fun _ h => h) ?_
  rw [Nat.le_div_iff_mul_le hD]
  have h2 : (S L fun x => if (valid x.1 && ok x.1 x.2) = true then 1 else 0) * D =
      S (pi (List.replicate 8 Cols)) fun l => if valid l = true then
        NN (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) * D else 0 := by
    rw [← S_mul_right]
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
  let gX : List (List Sh) → Nat := fun l => gA7 (ofCols l) DK F R df dr (ktyp df dr) * Hv h (pst (ofCols l) 8) (Bix (ofCols l) F R 8)
  let gY : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      gA1 (ub hl.choose) F R (fun _ _ => e) (fun f r => Wb e z (ktyp df dr) (clP DK df dr f r)) (fun _ _ => 0) *
        Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  let gX' : List (List Sh) → Nat := fun l =>
    if hl : ∃ b, PosS DK F R df dr b ∧ cols (ub b) = l then
      gA7 (ub hl.choose) DK F R df dr (ktyp df dr) * Hv h (pst (ub hl.choose) 8) (Bix (ub hl.choose) F R 8) else 0
  have s1 := shapesS DK F R df dr (ktyp df dr) hdf hdr hDK (Hv h) valid gX' fun l _ hv => by
    have hl := of_decide_eq_true hv
    refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, ?_⟩
    simp only [gX', hl, dite_true]; exact Nat.le_refl _
  have s2 := shapes1 F R df dr (fun _ _ => e) (fun f r => Wb e z (ktyp df dr) (clP DK df dr f r)) (fun _ _ => 0) (fun f r => Wb_g _ _ _ _)
    (Hv h) valid gY fun l _ hv => by
      have hl := of_decide_eq_true hv
      refine ⟨ub hl.choose, hl.choose_spec.2, shp_board hl.choose_spec.1.1 hl.choose_spec.1.2.1, fun _ _ _ _ => trivial, ?_⟩
      simp only [gY, hl, dite_true]; exact Nat.le_refl _
  have h3 : ∀ l, (if valid l = true then NN (pst (ofCols l) 8).a (pst (ofCols l) 8).b (pst (ofCols l) 8).f (ofl6 DK (ofCols l) F R df dr) * D else 0) ≤
      32 * z * EwB F R df dr e * (if valid l = true then gX' l else 0) + 6 * EwS DK F R df dr (ktyp df dr) * (if valid l = true then gY l else 0) := by
    intro l
    by_cases hv : valid l = true
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left hv]
      have hl := of_decide_eq_true hv
      have hb := hl.choose_spec
      obtain ⟨e1, e2⟩ := hcols _ hb.1
      have e3 : cols (ub hl.choose) = l := hb.2
      simp only [gX', gY, hl, dite_true]
      rw [e3] at e1 e2
      rw [e1, e2]
      exact shapeS hT hE hz hb.1.1 hb.1.2.1
    · rw [ite_eq_right hv]; exact Nat.zero_le _
  refine Nat.le_trans (S_mono fun l _ => h3 l) ?_
  rw [S_add, S_mul_left, S_mul_left]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans s1 hX)) (Nat.mul_le_mul_left _ (Nat.le_trans s2 hY))
end

end Chess.R7
