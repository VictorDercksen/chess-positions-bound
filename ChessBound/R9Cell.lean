import ChessBound.R9Path
import ChessBound.E7Count
/-!
# The files of the main run: marked squares, colors changed on the files of `φ`
-/

namespace Chess.R7.W
open Count R5 R6

/-- On a marked square a pawn has the letter `true`, or the file has at least three pawns. -/
def MkOK3 (mk : Nat → Nat → Bool) (u : Nat → Nat → Sh) : Prop :=
  ∀ f < 8, ∀ r < 8, mk f r = true → u f r = .b → 3 ≤ (wd (colOf u f)).length

/-- Flag before the cell `(f, r)`. -/
def flg (mk : Nat → Nat → Bool) (u : Nat → Nat → Sh) (f : Nat) : Nat → Bool
  | 0 => false
  | r + 1 => flg mk u f r || (mk f r && decide (u f r = .b))

theorem flg_ex {mk : Nat → Nat → Bool} {u : Nat → Nat → Sh} {f n : Nat} (h : flg mk u f n = true) : ∃ r < n, mk f r = true ∧ u f r = .b := by
  induction n with
  | zero => cases h
  | succ n ih =>
    unfold flg at h
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨r, h1, h2⟩ := ih h; exact ⟨r, by omega, h2⟩
    · exact ⟨n, by omega, h⟩

theorem cells_pthM (T : Nat → Cl) (ys : Nat → Sh) (J B G : Nat → Nat) (β : Nat → Bool)
    (h : ∀ r < 8, TStepM (T r) (ys r) (β r) (J r) (B r) (J (r + 1)) (B (r + 1)) (β (r + 1)) (G r)) :
    PthM ((List.range 8).map T) ((List.range 8).map ys) (β 0) (J 0) (B 0) (J 8) (B 8) (β 8) ((List.range 8).map G).prod := by
  have key : ∀ k r, r + k = 8 → PthM ((List.range' r k).map T) ((List.range' r k).map ys) (β r) (J r) (B r) (J 8) (B 8) (β 8) ((List.range' r k).map G).prod := by
    intro k
    induction k with
    | zero => intro r hr; obtain rfl : r = 8 := by omega
              exact PthM.nil _ _ _
    | succ k ih =>
      intro r hr
      simp only [List.range'_succ, List.map_cons, List.prod_cons]
      exact PthM.cons (h r (by omega)) (ih (r + 1) (by omega))
  have := key 8 0 rfl
  rwa [← List.range_eq_range'] at this

/-- A file, from the steps of its cells. -/
theorem file_pthM {u : Nat → Nat → Sh} {F R : Nat} (hR : R < 8) {mk : Nat → Nat → Bool} {f : Nat} (hm : ∀ r < 8, mk f r = true → u f r = .b → 3 ≤ (wd (colOf u f)).length) {fr : Fr} {T : Nat → Cl} (hcs : fr.cs = (List.range 8).map T)
    (hmx : fr.mx = []) (hkg : fr.kg = decide (f = F)) {Jc G : Nat → Nat} {j j' : Nat} (hi : Jc 0 ∈ fr.inn.getD j [])
    (ho : fr.out.getD (Jc 8) none = some j')
    (h : ∀ r < 8, ∀ n b, TStepM (T r) (u f r) b (Jc r) (8 * n + enc (bet u F R f r)) (Jc (r + 1)) (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (b || (mk f r && decide (u f r = .b))) (G r)) :
    FPthM fr (colOf u f) j (Bix u F R f) j' (Bix u F R (f + 1)) ((List.range 8).map G).prod := by
  have h1 : PthM fr.cs (colOf u f) false (Jc 0) (cix u F R f 0) (Jc 8) (cix u F R f 8) (flg mk u f 8) ((List.range 8).map G).prod := by
    rw [hcs]
    refine cells_pthM T (u f) Jc (cix u F R f) G (flg mk u f) fun r hr => ?_
    have := h r hr (offs u f + S (List.range' 0 r) fun r => R5.mm (u f r)) (flg mk u f r)
    unfold cix
    have e : S (List.range' 0 (r + 1)) (fun r => R5.mm (u f r)) = S (List.range' 0 r) (fun r => R5.mm (u f r)) + R5.mm (u f r) := by
      rw [← List.range_eq_range', ← List.range_eq_range', S_range_succ]
    rw [e, ← Nat.add_assoc]; exact this
  have c0 : cix u F R f 0 = 8 * offs u f + enc (bet u F R f 0) := by simp [cix]
  have c8 : cix u F R f 8 = 8 * offs u (f + 1) + enc (bet u F R f 8) := by
    unfold cix; rw [offs_succ, ← List.range_eq_range']
  rw [c0, c8] at h1
  refine ⟨hmx, _, hi, _, ho, flg mk u f 8, fun hb => ?_, ?_⟩
  · obtain ⟨r, hr, h2, h3⟩ := flg_ex hb
    exact hm r hr h2 h3
  rw [hkg]
  by_cases hF : f = F
  · subst hF
    simp only [decide_true, ite_true]
    have b7 : ∀ δ, enc (fun t => opn u f R δ t 0) = 7 := fun δ => rfl
    have e0 : Bix u f R f = 8 * offs u f + 7 := by
      unfold Bix
      rw [show bord u f R f = fun t => opn u f R false t 0 by
        funext t; simp only [bord, Nat.le_refl, ite_true, Nat.sub_self], b7]
    have e1 : Bix u f R (f + 1) = 8 * offs u (f + 1) + 7 := by
      unfold Bix
      rw [show bord u f R (f + 1) = fun t => opn u f R true t 0 by
        funext t; simp only [bord]; rw [ite_eq_right (by omega), show f + 1 - f - 1 = 0 by omega], b7]
    have small : ∀ r, enc (bet u f R f r) < 2 := by
      intro r
      unfold enc
      simp only [bet, ite_true, show ((1 : Nat) = 0) = False by simp, show ((2 : Nat) = 0) = False by simp, ite_false]
      cases (if r ≤ R then vert u f r R else vert u f (R + 1) r) <;> decide
    refine ⟨enc (bet u f R f 0), small 0, by omega, 8 * offs u (f + 1) + enc (bet u f R f 8), ?_, ?_, ?_⟩
    · have := small 8; omega
    · have := small 8; omega
    · rw [e0, show 8 * offs u f + 7 - 7 + enc (bet u f R f 0) = 8 * offs u f + enc (bet u f R f 0) by omega]
      exact h1
  · simp only [decide_eq_false hF, Bool.false_eq_true, ite_false]
    unfold Bix
    rw [← enc_congr (fun t _ => bet_zero (u := u) (R := R) hF), ← enc_congr (fun t ht => bet_eight (u := u) hR hF ht)]
    exact h1

/-! ## Terms -/

/-- Terms for a man. -/
def mnW (mk : Nat → Nat → Bool) (F R df dr e f r : Nat) (W : Fl → Nat) (j : Nat) : List Tm :=
  if f = F ∧ r = R then [.km j]
  else if f = df ∧ r = dr then [.kd j]
  else .of (W (if kmN F R f r then .h else .n)) (W .o) j :: (if pawnRk r then [if mk f r then .wp e j else .pn e j] else [])

def manW (mk : Nat → Nat → Bool) (V : Nat → Nat → Fl → Fl → Nat) (F R df dr e f r : Nat) (d : Fl) (j : Nat) : List Tm := mnW mk F R df dr e f r (fun m => V f r m d) j

section
variable {mk : Nat → Nat → Bool} {u : Nat → Nat → Sh} {F R df dr : Nat} (h : Ep.ShpE u F R df dr) (b : Bool) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8)
include h hf hr

theorem stepM_em {t : List (List Tm)} {j j' e : Nat} (W : Fl → Nat) (hu : u f r = .e) (ht : Tm.em e j' ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStepM ⟨kmP F R f r, t⟩ (u f r) b j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (b || (mk f r && decide (u f r = .b))) (gwt u F R f r e W) := by
  rw [show (b || (mk f r && decide (u f r = .b))) = b by rw [hu]; simp]
  exact (Ep.step_emE h n hf hr W hu ht).toM b

theorem stepM_man {t : List (List Tm)} {j j' e : Nat} {W : Fl → Nat} (hW : W .g = W .o) (hu : u f r ≠ .e)
    (ht : ∀ tm ∈ mnW mk F R df dr e f r W j', tm ∈ (Cl.mk (kmP F R f r) t).tm j) :
    TStepM ⟨kmP F R f r, t⟩ (u f r) b j (8 * n + enc (bet u F R f r)) j' (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (b || (mk f r && decide (u f r = .b))) (gwt u F R f r e W) := by
  by_cases hp : (u f r = .w ∨ u f r = .b) ∧ mk f r = true
  · -- a pawn on a marked square
    obtain ⟨hy, hm⟩ := hp
    have ho : u f r ≠ .o := by rcases hy with h | h <;> rw [h] <;> decide
    have hx' : u f r ≠ .x := by rcases hy with h | h <;> rw [h] <;> decide
    have h1 : ¬(f = F ∧ r = R) := fun h1 => ho ((h.king f hf r hr).2 h1)
    have h2 : ¬(f = df ∧ r = dr) := fun h1 => hx' ((h.other f hf r hr).2 h1)
    have hpr := h.pawn f hf r hr hy
    have key := Ep.km_transE h n hf hr e 0 0 ho hx'
    rw [hpr] at key
    refine ⟨.wp e j', ht _ ?_, rfl, ?_⟩
    · unfold mnW; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hpr, ite_eq_left hm]; simp
    · rcases hy with hy | hy
      · left
        refine ⟨by rw [hy]; simp, fun A P Q Qf => ?_⟩
        have := key A P Q
        rw [hy] at this ⊢
        refine Nat.le_trans ?_ (tpart_le _ _ _ _ _ _ _ _)
        rw [tp_wp _ e 0 0]
        simpa [gwt, hy, gy] using this
      · right
        refine ⟨hy, by rw [hy, hm]; simp, fun A P Q Qf => ?_⟩
        have := key A P Qf
        rw [hy] at this ⊢
        have e1 : tpM (kmP F R f r) (.wp e j') .b A P Q Qf (8 * n + enc (bet u F R f r)) = cst (rc (kmP F R f r) e 0 0 true) .b A P Qf (8 * n + enc (bet u F R f r)) := by
          simp only [tpM, Tm.pw, Tm.sp, Tm.c, ite_true]
          cases kmP F R f r <;> rfl
        show _ ≤ tpM (kmP F R f r) (.wp e j') .b A P Q Qf _
        rw [e1]
        simpa [gwt, hy, gy, pick] using this
  · have hb : (b || (mk f r && decide (u f r = .b))) = b := by
      cases hm : mk f r with
      | false => simp
      | true => rw [decide_eq_false fun h => hp ⟨.inr h, hm⟩]; simp
    rw [hb]
    by_cases hw : u f r = .w ∨ u f r = .b
    · have hm : mk f r = false := by
        cases hm : mk f r with
        | false => rfl
        | true => exact (hp ⟨hw, hm⟩).elim
      refine (Ep.step_manE (df := df) (dr := dr) h n hf hr hW hu fun tm htm => ht tm ?_).toM b
      unfold mnW; unfold Ep.mnTE at htm
      rw [hm]; simpa using htm
    · -- no pawn
      refine TStep.toM ?_ b
      by_cases h1 : f = F ∧ r = R
      · refine Ep.step_manE (df := df) (dr := dr) h n hf hr hW hu fun tm htm => ht tm ?_
        unfold mnW; unfold Ep.mnTE at htm
        rw [ite_eq_left h1] at htm ⊢; exact htm
      · by_cases h2 : f = df ∧ r = dr
        · refine Ep.step_manE (df := df) (dr := dr) h n hf hr hW hu fun tm htm => ht tm ?_
          unfold mnW; unfold Ep.mnTE at htm
          rw [ite_eq_right h1, ite_eq_left h2] at htm ⊢; exact htm
        · have ho : u f r ≠ .o := fun e => h1 ((h.king f hf r hr).1 e)
          have hx' : u f r ≠ .x := fun e => h2 ((h.other f hf r hr).1 e)
          have key := Ep.km_transE h n hf hr e (W (if kmN F R f r then .h else .n)) (W .o) ho hx'
          have hy : u f r = .m := by
            cases hy : u f r with
            | m => rfl
            | e => exact (hu hy).elim
            | o => exact (ho hy).elim
            | x => exact (hx' hy).elim
            | w => exact (hw (.inl hy)).elim
            | b => exact (hw (.inr hy)).elim
          refine ⟨.of (W (if kmN F R f r then .h else .n)) (W .o) j', ht _ ?_, rfl, fun A P Q => ?_⟩
          · unfold mnW; rw [ite_eq_right h1, ite_eq_right h2]; exact List.mem_cons_self
          · have := key A P Q
            rw [hy] at this
            rw [hy, tp_of _ e _ _ _ (pawnRk r)]
            refine Nat.le_trans (Nat.le_of_eq ?_) this
            simp only [gwt, hy, gy]
            rw [w_cls hW]
end

/-! ## Cells and files -/

def cellW (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (mk : Nat → Nat → Bool) (DK F R df dr f r j : Nat) : List Tm :=
  let em := empT F R df dr (E f r) f r
  let mn := manW mk V F R df dr (E f r) f r
  match kdP DK df dr f r with
  | .no => em j ++ mn (if absd f df * absd r dr = 2 then .h else .n) j
  | .rt b nx => if bitB j b then em (if nx then j else j - b) ++ mn .o (j - b) else em j ++ mn .n j
  | .lt b nx => if bitB j b then (if nx then em j else [])
      else em j ++ (if nx then [] else em (j + b)) ++ mn .n j ++ mn .o (j + b)
  | .kd => if j = (if 1 ≤ dr then 1 else 0) then mn .n (if dr ≤ 6 then 1 else 0) else []

def fileW (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (mk : Nat → Nat → Bool) (DK F R df dr f : Nat) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellW E V mk DK F R df dr f r)⟩
    inn := (List.range 8).map fun j => if f = df then (if j = liveL DK df dr f then [0] else []) else [j]
    out := if f = df then [some (liveL DK df dr (f + 1)), none] else (List.range 8).map fun j => if (states DK df dr (f + 1)).contains j then some j else none
    mx := [] }

section
variable {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {mk : Nat → Nat → Bool} {u : Nat → Nat → Sh} {DK df dr : Nat}

theorem cellW_step {F R : Nat} (h : Ep.ShpE u F R df dr) (bb : Bool) (hV : VOK V) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8) :
    TStepM ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellW E V mk DK F R df dr f r)⟩ (u f r) bb (enc (kb u DK df dr f r))
      (8 * n + enc (bet u F R f r)) (enc (kb u DK df dr f (r + 1))) (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (bb || (mk f r && decide (u f r = .b))) (gwV E V u DK F R df dr f r) := by
  have hlt : enc (kb u DK df dr f r) < if f = df then 2 else 8 := by
    split
    · rename_i h1; subst h1; rw [kb_king_enc]; cases kb u DK f dr f r 0 <;> decide
    · exact enc_lt _
  have htm : (Cl.mk (kmP F R f r) ((List.range (if f = df then 2 else 8)).map (cellW E V mk DK F R df dr f r))).tm (enc (kb u DK df dr f r)) =
      cellW E V mk DK F R df dr f r (enc (kb u DK df dr f r)) := getD_range_map _ _ hlt
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  have hW : ∀ d, (fun m => V f r m d) .g = (fun m => V f r m d) .o := fun d => hV.g f r d
  unfold gwV
  by_cases hD : f = df ∧ r = dr
  · -- the king of `D`
    have hu := hx.2 hD
    obtain ⟨rfl, rfl⟩ := hD
    have h0 : kdP DK f r f r = .kd := by unfold kdP; rw [ite_eq_left rfl, ite_eq_left rfl]
    have a : enc (kb u DK f r f r) = if 1 ≤ r then 1 else 0 := by
      rw [kb_king_enc]
      unfold kb lvC
      rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), Nat.sub_self, show Nat.blt 0 DK = true from Nat.ble_eq_true_of_le hDK]
      simp only [bet, ite_true, Nat.le_refl, vert_nil]
      by_cases h1 : 1 ≤ r
      · rw [Nat.ble_eq_true_of_le h1, ite_eq_left h1]; rfl
      · rw [show Nat.ble 1 r = false from Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), ite_eq_right h1]; rfl
    have b : enc (kb u DK f r f (r + 1)) = if r ≤ 6 then 1 else 0 := by
      rw [kb_king_enc]
      unfold kb lvC
      rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ r + 1 ≤ r), show Nat.ble (r + 1 - r) DK = true from Nat.ble_eq_true_of_le (by omega)]
      simp only [bet, ite_true]
      rw [ite_eq_right (by omega : ¬ r + 1 ≤ r), vert_nil]
      by_cases h1 : r ≤ 6
      · rw [show Nat.blt (r + 1) 8 = true from Nat.ble_eq_true_of_le (by omega), ite_eq_left h1]; rfl
      · rw [show Nat.blt (r + 1) 8 = false from Bool.eq_false_iff.2 fun h => by have := Nat.le_of_ble_eq_true h; omega, ite_eq_right h1]; rfl
    rw [gwt_congr (W' := fun m => V f r m .n) fun h1 => by rw [hu] at h1; cases h1]
    refine stepM_man (df := f) (dr := r) h bb n hf hr (hW _) (by rw [hu]; decide) fun tm ht => ?_
    rw [htm]
    unfold cellW
    rw [h0]
    dsimp only
    rw [ite_eq_left a, ← b]
    exact ht
  · have key := kd_step (u := u) (DK := DK) hdr hf hr hD
    dsimp only at key
    have em : ∀ j e, u f r = .e → empT F R df dr e f r j = [.em e j] := by
      intro j e hu
      unfold empT
      apply ite_eq_right
      rintro (h1 | h1)
      · rw [hk.2 h1] at hu; cases hu
      · exact hD h1
    cases hp : kdP DK df dr f r with
    | kd => rw [hp] at key; exact key.elim
    | no =>
      rw [hp] at key
      obtain ⟨k1, k2⟩ := key
      have hc : ∀ j, cellW E V mk DK F R df dr f r j = empT F R df dr (E f r) f r j ++
          manW mk V F R df dr (E f r) f r (dcl6 DK u df dr f r) j := by
        intro j; unfold cellW; rw [hp, k2]
      rw [k1]
      by_cases hu : u f r = .e
      · refine stepM_em h bb n hf hr _ hu ?_
        rw [htm, hc, em _ _ hu]; exact List.mem_cons_self
      · refine stepM_man (df := df) (dr := dr) h bb n hf hr (hW _) hu fun tm ht => ?_
        rw [htm, hc]; exact List.mem_append_right _ ht
    | rt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k3, k4, k5⟩ := key
      have hc : cellW E V mk DK F R df dr f r (enc (kb u DK df dr f r)) = if o then
          empT F R df dr (E f r) f r (if nx then enc (kb u DK df dr f r) else enc (kb u DK df dr f r) - b) ++
            manW mk V F R df dr (E f r) f r .o (enc (kb u DK df dr f r) - b)
          else empT F R df dr (E f r) f r (enc (kb u DK df dr f r)) ++
            manW mk V F R df dr (E f r) f r .n (enc (kb u DK df dr f r)) := by
        unfold cellW; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine stepM_em h bb n hf hr _ hu ?_
        rw [htm, hc, k5]
        cases o <;> cases nx <;> simp [hu, em _ _ hu]
      · cases o with
        | true =>
          rw [gwt_congr (W' := fun m => V f r m .o) fun _ m => hV.l k2 f r m]
          refine stepM_man (df := df) (dr := dr) h bb n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc, ite_eq_left rfl]
          rw [k5, ite_eq_right (by simp [hu]), ite_eq_left rfl] at ht
          exact List.mem_append_right _ ht
        | false =>
          rw [k3 rfl]
          refine stepM_man (df := df) (dr := dr) h bb n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_right (by simp [hu])] at ht
          exact List.mem_append_right _ ht
    | lt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k3, k5⟩ := key
      have hc : cellW E V mk DK F R df dr f r (enc (kb u DK df dr f r)) = if (o && decide (u f r = .e) && nx) then
          (if nx then empT F R df dr (E f r) f r (enc (kb u DK df dr f r)) else [])
          else empT F R df dr (E f r) f r (enc (kb u DK df dr f r)) ++
            (if nx then [] else empT F R df dr (E f r) f r (enc (kb u DK df dr f r) + b)) ++
            manW mk V F R df dr (E f r) f r .n (enc (kb u DK df dr f r)) ++
            manW mk V F R df dr (E f r) f r .o (enc (kb u DK df dr f r) + b) := by
        unfold cellW; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine stepM_em h bb n hf hr _ hu ?_
        rw [htm, hc, k5]
        cases o <;> cases nx <;> simp [hu, em _ _ hu]
      · rw [show (o && decide (u f r = .e) && nx) = false by simp [hu]] at hc
        cases o with
        | true =>
          rw [gwt_congr (W' := fun m => V f r m .o) fun _ m => hV.l k2 f r m]
          refine stepM_man (df := df) (dr := dr) h bb n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_left (by simp [hu])] at ht
          exact List.mem_append_right _ ht
        | false =>
          rw [k3 rfl]
          refine stepM_man (df := df) (dr := dr) h bb n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_right (by simp)] at ht
          exact List.mem_append_left _ (List.mem_append_right _ ht)

/-- A file of a shape. -/
theorem fileW_pth {F R : Nat} (h : Ep.ShpE u F R df dr) (hm : MkOK3 mk u) (hV : VOK V) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) {f : Nat} (hf : f < 8) :
    FPthM (fileW E V mk DK F R df dr f) (colOf u f) (enc (kF u DK df dr f)) (Bix u F R f) (enc (kF u DK df dr (f + 1))) (Bix u F R (f + 1))
      ((List.range 8).map (gwV E V u DK F R df dr f)).prod := by
  refine file_pthM h.hR (hm _ hf) (T := fun r => ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellW E V mk DK F R df dr f r)⟩) rfl rfl rfl
    (Jc := fun r => enc (kb u DK df dr f r)) ?_ ?_ fun r hr n b => cellW_step h b hV hdf hdr hDK n hf hr
  · show enc (kb u DK df dr f 0) ∈ ((List.range 8).map fun j => if f = df then (if j = liveL DK df dr f then [0] else []) else [j]).getD _ []
    rw [getD_range_map _ _ (enc_lt _)]
    by_cases hF : f = df
    · subst hF
      rw [ite_eq_left rfl, kF_king, ite_eq_left rfl, kb_king_zero]; exact List.mem_singleton.2 rfl
    · rw [ite_eq_right hF, enc_congr fun t _ => kb_zero hF t]; exact List.mem_singleton.2 rfl
  · show (if f = df then _ else _ : List (Option Nat)).getD (enc (kb u DK df dr f 8)) none = _
    by_cases hF : f = df
    · subst hF
      rw [ite_eq_left rfl, kb_king_eight hdr, kF_right]; rfl
    · rw [ite_eq_right hF, enc_congr fun t ht => kb_eight hdr hF ht]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (enc_lt _)]
      show (if _ then _ else _) = _
      exact ite_eq_left (List.contains_iff_mem.2 (kF_mem _))
end

end Chess.R7.W
