import ChessBound.R7Shp1
/-!
# The shapes of `R7Shp1` with any weights

`E f r`: factor of a cell; `V f r m d`: weight of an officer with the classes `m`, `d` at the kings. The states follow the lines of `D`'s king, so the class `d`
is the exact one.
-/

namespace Chess.R7
open Count R5 R6

/-- Conditions on the weights: an officer on a line has one weight. -/
structure VOK (V : Nat → Nat → Fl → Fl → Nat) : Prop where
  g : ∀ f r d, V f r .g d = V f r .o d
  l : ∀ {d : Fl}, lnC d = true → ∀ f r m, V f r m d = V f r m .o

def manV (V : Nat → Nat → Fl → Fl → Nat) (F R df dr e f r : Nat) (d : Fl) (j : Nat) : List Tm := mnT F R df dr e f r (fun m => V f r m d) j

def cellV (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (DK F R df dr f r j : Nat) : List Tm :=
  let em := empT F R df dr (E f r) f r
  let mn := manV V F R df dr (E f r) f r
  match kdP DK df dr f r with
  | .no => em j ++ mn (if absd f df * absd r dr = 2 then .h else .n) j
  | .rt b nx => if bitB j b then em (if nx then j else j - b) ++ mn .o (j - b) else em j ++ mn .n j
  | .lt b nx => if bitB j b then (if nx then em j else [])
      else em j ++ (if nx then [] else em (j + b)) ++ mn .n j ++ mn .o (j + b)
  | .kd => if j = (if 1 ≤ dr then 1 else 0) then mn .n (if dr ≤ 6 then 1 else 0) else []

def fileV (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (DK F R df dr f : Nat) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellV E V DK F R df dr f r)⟩
    inn := (List.range 8).map fun j => if f = df then (if j = liveL DK df dr f then [0] else []) else [j]
    out := if f = df then [some (liveL DK df dr (f + 1)), none] else (List.range 8).map fun j => if (states DK df dr (f + 1)).contains j then some j else none
    mx := [] }

section
variable {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {u : Nat → Nat → Sh} {DK df dr : Nat}

/-- Weight of the contents. -/
def gwV (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (u : Nat → Nat → Sh) (DK F R df dr f r : Nat) : Nat :=
  gwt u F R f r (E f r) fun m => V f r m (dcl6 DK u df dr f r)

theorem cellV_step {F R : Nat} (h : Shp u F R df dr) (hV : VOK V) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) (n : Nat) {f r : Nat} (hf : f < 8) (hr : r < 8) :
    TStep ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellV E V DK F R df dr f r)⟩ (u f r) (enc (kb u DK df dr f r))
      (8 * n + enc (bet u F R f r)) (enc (kb u DK df dr f (r + 1))) (8 * (n + R5.mm (u f r)) + enc (bet u F R f (r + 1)))
      (gwV E V u DK F R df dr f r) := by
  have hlt : enc (kb u DK df dr f r) < if f = df then 2 else 8 := by
    split
    · rename_i h1; subst h1; rw [kb_king_enc]; cases kb u DK f dr f r 0 <;> decide
    · exact enc_lt _
  have htm : (Cl.mk (kmP F R f r) ((List.range (if f = df then 2 else 8)).map (cellV E V DK F R df dr f r))).tm (enc (kb u DK df dr f r)) =
      cellV E V DK F R df dr f r (enc (kb u DK df dr f r)) := getD_range_map _ _ hlt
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
    refine step_man (df := f) (dr := r) h n hf hr (hW _) (by rw [hu]; decide) fun tm ht => ?_
    rw [htm]
    unfold cellV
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
      have hc : ∀ j, cellV E V DK F R df dr f r j = empT F R df dr (E f r) f r j ++
          manV V F R df dr (E f r) f r (dcl6 DK u df dr f r) j := by
        intro j; unfold cellV; rw [hp, k2]
      rw [k1]
      by_cases hu : u f r = .e
      · refine step_em h n hf hr _ hu ?_
        rw [htm, hc, em _ _ hu]; exact List.mem_cons_self
      · refine step_man (df := df) (dr := dr) h n hf hr (hW _) hu fun tm ht => ?_
        rw [htm, hc]; exact List.mem_append_right _ ht
    | rt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k3, k4, k5⟩ := key
      have hc : cellV E V DK F R df dr f r (enc (kb u DK df dr f r)) = if o then
          empT F R df dr (E f r) f r (if nx then enc (kb u DK df dr f r) else enc (kb u DK df dr f r) - b) ++
            manV V F R df dr (E f r) f r .o (enc (kb u DK df dr f r) - b)
          else empT F R df dr (E f r) f r (enc (kb u DK df dr f r)) ++
            manV V F R df dr (E f r) f r .n (enc (kb u DK df dr f r)) := by
        unfold cellV; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine step_em h n hf hr _ hu ?_
        rw [htm, hc, k5]
        cases o <;> cases nx <;> simp [hu, em _ _ hu]
      · cases o with
        | true =>
          rw [gwt_congr (W' := fun m => V f r m .o) fun _ m => hV.l k2 f r m]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc, ite_eq_left rfl]
          rw [k5, ite_eq_right (by simp [hu]), ite_eq_left rfl] at ht
          exact List.mem_append_right _ ht
        | false =>
          rw [k3 rfl]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_right (by simp [hu])] at ht
          exact List.mem_append_right _ ht
    | lt b nx =>
      rw [hp] at key
      obtain ⟨o, k1, k2, k3, k5⟩ := key
      have hc : cellV E V DK F R df dr f r (enc (kb u DK df dr f r)) = if (o && decide (u f r = .e) && nx) then
          (if nx then empT F R df dr (E f r) f r (enc (kb u DK df dr f r)) else [])
          else empT F R df dr (E f r) f r (enc (kb u DK df dr f r)) ++
            (if nx then [] else empT F R df dr (E f r) f r (enc (kb u DK df dr f r) + b)) ++
            manV V F R df dr (E f r) f r .n (enc (kb u DK df dr f r)) ++
            manV V F R df dr (E f r) f r .o (enc (kb u DK df dr f r) + b) := by
        unfold cellV; rw [hp]; dsimp only; rw [k1]
      by_cases hu : u f r = .e
      · refine step_em h n hf hr _ hu ?_
        rw [htm, hc, k5]
        cases o <;> cases nx <;> simp [hu, em _ _ hu]
      · rw [show (o && decide (u f r = .e) && nx) = false by simp [hu]] at hc
        cases o with
        | true =>
          rw [gwt_congr (W' := fun m => V f r m .o) fun _ m => hV.l k2 f r m]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_left (by simp [hu])] at ht
          exact List.mem_append_right _ ht
        | false =>
          rw [k3 rfl]
          refine step_man (df := df) (dr := dr) h n hf hr (hW _) hu fun tm ht => ?_
          rw [htm, hc]
          rw [k5, ite_eq_right (by simp)] at ht
          exact List.mem_append_left _ (List.mem_append_right _ ht)

/-- A file of a shape. -/
theorem fileV_pth {F R : Nat} (h : Shp u F R df dr) (hV : VOK V) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) {f : Nat} (hf : f < 8) :
    FPth7 (fileV E V DK F R df dr f) (colOf u f) (enc (kF u DK df dr f)) (Bix u F R f) (enc (kF u DK df dr (f + 1))) (Bix u F R (f + 1))
      ((List.range 8).map (gwV E V u DK F R df dr f)).prod := by
  refine file_pth7 h.hR (T := fun r => ⟨kmP F R f r, (List.range (if f = df then 2 else 8)).map (cellV E V DK F R df dr f r)⟩) rfl rfl rfl
    (Jc := fun r => enc (kb u DK df dr f r)) ?_ ?_ fun r hr n => cellV_step h hV hdf hdr hDK n hf hr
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

/-- Weight of a shape. -/
def gAV (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (u : Nat → Nat → Sh) (DK F R df dr : Nat) : Nat := ((List.range 8).map fun f => ((List.range 8).map (gwV E V u DK F R df dr f)).prod).prod

/-- The sum over a selection of shapes, at most one checker. -/
theorem shapesV {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} (hV : VOK V) (DK F R df dr : Nat) (hdf : df < 8) (hdr : dr < 8) (hDK : 1 ≤ DK) (H : PS → Nat → Nat) (Q : List (List Sh) → Bool)
    (g : List (List Sh) → Nat)
    (h : ∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧
      g l ≤ gAV E V u DK F R df dr * H (pst u 8) (Bix u F R 8)) :
    S (pi (List.replicate 8 Cols)) (fun l => if Q l then g l else 0) ≤
      S (List.range 8) fun s => VF7 H (fileV E V DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s :=
  shapes_le7 F R _ (fun d _ => by simp [fileV]) H Q g fun l hl hq => by
    obtain ⟨u, h1, h2, h3⟩ := h l hl hq
    exact ⟨u, fun f => enc (kF u DK df dr f), _, h1, kF_zero, fun d hd => fileV_pth h2 hV hdf hdr hDK hd, h3⟩

end Chess.R7
