import ChessBound.R8Lin
/-!
# A file with forced contents and the bit of the rank of `D`'s king
-/

namespace Chess.R7.V
open Count R5 R6

/-- Inner state for the state `b` before file `f`; `c`: forced contents on the rank of the king. -/
def innL (DK df dr c f b : Nat) : List Nat :=
  if f = df then (if b = (lnX DK df dr false 1 1).toNat then [0] else [])
  else if b = 1 ∧ f < df ∧ (c = 1 ∨ c = 4) then [] else [b]

/-- State behind file `f`. -/
def outL (DK df dr c f b : Nat) : Option Nat :=
  if f = df then (if b = 0 then some (lnX DK df dr true 1 1).toNat else none)
  else if b = 1 ∧ (lvF DK df dr (f + 1) 1 = false ∨ df < f ∧ (c = 1 ∨ c = 4)) then none else some b

def fileL (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (DK F R df dr : Nat) (C : Nat → Nat → Nat) (f : Nat) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range 2).map (cellC E V DK F R df dr (C f r) f r)⟩
    inn := (List.range 2).map (innL DK df dr (C f dr) f)
    out := (List.range 2).map (outL DK df dr (C f dr) f)
    mx := [] }

theorem getD_rangeN {α : Type} (n : Nat) (g : Nat → α) (d : α) {j : Nat} (hj : j < n) : ((List.range n).map g).getD j d = g j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

section
variable {u : Nat → Nat → Sh} {DK df dr : Nat}

theorem man_ne {c : Nat} {y : Sh} (h : fitC c y) (hc : c = 1 ∨ c = 4) : y ≠ .e := by
  rcases hc with rfl | rfl
  · have h : y = .m := h; rw [h]; decide
  · have h : y = .w := h; rw [h]; decide

theorem toNat_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem kFV_left {f : Nat} (hf : f < df) (h : kFV u DK df dr f = true) : u f dr = .e := by
  unfold kFV kF bord at h
  rw [ite_eq_left (by omega : f ≤ df), Bool.and_eq_true] at h
  have := opn_all h.2 (df - f) (by omega) (Nat.le_refl _) dr rfl
  rwa [show fl' df false (df - f) = f by simp only [fl', Bool.false_eq_true, ite_false]; omega] at this

theorem kFV_right {f : Nat} (hf : df < f) (h : kFV u DK df dr (f + 1) = true) : u f dr = .e := by
  unfold kFV kF bord at h
  rw [ite_eq_right (by omega : ¬ f + 1 ≤ df), Bool.and_eq_true] at h
  have := opn_all h.2 (f - df) (by omega) (by omega) dr rfl
  rwa [show fl' df true (f - df) = f by simp only [fl', ite_true]; omega] at this

theorem fileL_pth {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} {F R : Nat} {C : Nat → Nat → Nat} (h : Shp u F R df dr) (hV : WOK V) (hdr : dr < 8)
    (hDK : 1 ≤ DK) (hC : ∀ f < 8, ∀ r < 8, fitC (C f r) (u f r)) {f : Nat} (hf : f < 8) :
    FPth7 (fileL E V DK F R df dr C f) (colOf u f) (kFV u DK df dr f).toNat (Bix u F R f) (kFV u DK df dr (f + 1)).toNat (Bix u F R (f + 1))
      ((List.range 8).map (gwC E V C u DK F R df dr f)).prod := by
  have hk1 : f = df → kFV u DK df dr f = lnX DK df dr false 1 1 := by
    rintro rfl
    unfold kFV kF bord lvF
    rw [ite_eq_left (Nat.le_refl _), ite_eq_left (Nat.le_refl _), Nat.sub_self, show f + 1 - f = 1 by omega]; simp [R5.opn]
  have hk2 : f = df → kFV u DK df dr (f + 1) = lnX DK df dr true 1 1 := by
    rintro rfl
    unfold kFV kF bord lvF
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show f + 1 - f - 1 = 0 by omega, show f + 1 - f = 1 by omega]; simp [R5.opn]
  refine file_pth7 h.hR (T := fun r => ⟨kmP F R f r, (List.range 2).map (cellC E V DK F R df dr (C f r) f r)⟩) rfl rfl rfl
    (Jc := fun r => (kbV u DK df dr f r).toNat) ?_ ?_ fun r hr n => cellC_step h hV hdr hDK C n hf hr (hC f hf r hr)
  · show (kbV u DK df dr f 0).toNat ∈ ((List.range 2).map (innL DK df dr (C f dr) f)).getD _ []
    rw [getD_range_map _ _ (toNat_lt _)]
    unfold innL kbV
    by_cases hF : f = df
    · rw [ite_eq_left hF, hk1 hF, ite_eq_left rfl, ite_eq_left hF]
      have : kb u DK df dr f 0 0 = false := by subst hF; unfold kb lvC; simp
      rw [this]; exact List.mem_singleton.2 rfl
    · rw [ite_eq_right hF, ite_eq_right hF, kb_zero hF]
      rw [ite_eq_right]
      · exact List.mem_singleton.2 rfl
      · rintro ⟨h1, h2, h3⟩
        refine man_ne (hC f hf dr hdr) h3 (kFV_left (DK := DK) h2 ?_)
        cases hh : kFV u DK df dr f
        · rw [hh] at h1; cases h1
        · rfl
  · show ((List.range 2).map (outL DK df dr (C f dr) f)).getD (kbV u DK df dr f 8).toNat none = _
    rw [getD_rangeN _ _ _ (toNat_lt _)]
    unfold outL kbV
    by_cases hF : f = df
    · rw [ite_eq_left hF, hk2 hF, ite_eq_left hF]
      have : kb u DK df dr f 8 0 = false := by
        subst hF; unfold kb lvC; rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ 8 ≤ dr)]; simp
      rw [this]; rfl
    · rw [ite_eq_right hF, ite_eq_right hF, kb_eight hdr hF (by decide)]
      rw [ite_eq_right]
      · rfl
      · rintro ⟨h1, h2⟩
        have hh : kFV u DK df dr (f + 1) = true := by
          cases hh : kFV u DK df dr (f + 1)
          · have h1 : (kFV u DK df dr (f + 1)).toNat = 1 := h1
            rw [hh] at h1; cases h1
          · rfl
        rcases h2 with h2 | ⟨h2, h3⟩
        · unfold kFV kF at hh; rw [h2] at hh; cases hh
        · exact man_ne (hC f hf dr hdr) h3 (kFV_right (DK := DK) h2 hh)
end

/-- Weight of a shape. -/
def gAC (E : Nat → Nat → Nat) (V : Nat → Nat → Fl → Fl → Nat) (C : Nat → Nat → Nat) (u : Nat → Nat → Sh) (DK F R df dr : Nat) : Nat :=
  ((List.range 8).map fun f => ((List.range 8).map (gwC E V C u DK F R df dr f)).prod).prod

/-- The sum over a selection of shapes that fit the forced contents. -/
theorem shapesC {E : Nat → Nat → Nat} {V : Nat → Nat → Fl → Fl → Nat} (hV : WOK V) (C : Nat → Nat → Nat) (DK F R df dr : Nat) (hdr : dr < 8)
    (hDK : 1 ≤ DK) (H : PS → Nat → Nat) (Q : List (List Sh) → Bool) (g : List (List Sh) → Nat)
    (h : ∀ l ∈ pi (List.replicate 8 Cols), Q l = true → ∃ u : Nat → Nat → Sh, cols u = l ∧ Shp u F R df dr ∧
      (∀ f < 8, ∀ r < 8, fitC (C f r) (u f r)) ∧ g l ≤ gAC E V C u DK F R df dr * H (pst u 8) (Bix u F R 8)) :
    S (pi (List.replicate 8 Cols)) (fun l => if Q l then g l else 0) ≤
      S (List.range 8) fun s => VF7 H (fileL E V DK F R df dr C) 8 ⟨0, 0, 0, 0⟩ 0 s :=
  shapes_le7 F R _ (fun d _ => by simp [fileL]) H Q g fun l hl hq => by
    obtain ⟨u, h1, h2, h3, h4⟩ := h l hl hq
    refine ⟨u, fun f => (kFV u DK df dr f).toNat, _, h1, ?_, fun d hd => fileL_pth h2 hV hdr hDK h3 hd, h4⟩
    have := kF_zero (u := u) (DK := DK) (df := df) (dr := dr)
    show (kF u DK df dr 0 1).toNat = 0
    have e := bitB_enc (t := 1) (by decide) (kF u DK df dr 0)
    rw [this] at e; rw [← e]; decide

end Chess.R7.V
