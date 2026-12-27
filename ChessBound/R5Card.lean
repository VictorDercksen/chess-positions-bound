import ChessBound.R5Count
import ChessBound.CountSafeCard
/-!
# The number of boards with given squares of the kings
-/

namespace Chess.R5
open Count

/-! ## The pieces of a board satisfy the conditions -/

theorem hits_attack {b : Board} {c : Color} {s x : Sq} {kd : Kind} (hx : b x = some ⟨c, kd⟩)
    (h : Hits b c s x kd) : atkFrom b c s x = true := atkFrom_iff.2 ⟨kd, hx, h⟩

theorem not_attacked {b : Board} (hs : kingSafe b .white = true) {s : Sq} (hk : b s = some ⟨.white, .king⟩) :
    attacked b .black s = false := by
  unfold kingSafe at hs
  have := List.all_eq_true.1 hs s (by simp [allSq])
  rw [hk] at this
  simpa [Color.opp] using this

theorem okL_board {b : Board} (h : Nrm b) {F R df dr : Nat} (hk : Kg b F R df dr) :
    okL (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (ofl (ub b) F R df dr) (tau b) = true := by
  have hz : (ofl (ub b) F R df dr).zip (tau b) = (opos (ub b)).map fun p =>
      ((⟨mcls (ub b) F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ : Of), pcAt b p) := by
    unfold ofl tau; rw [List.zip_map']
  have hlen : (ofl (ub b) F R df dr).length = offs (ub b) 8 := by unfold ofl; rw [List.length_map, length_opos]
  have ha : (pst (ub b) 8).a = num b .white .pawn := by rw [pst_a, pawn_sum b .white .w rfl]
  have hb : (pst (ub b) 8).b = num b .black .pawn := by rw [pst_b, pawn_sum b .black .b rfl]
  have hex : ∀ c, exL c ((ofl (ub b) F R df dr).zip (tau b)) = excess b c := by
    intro c
    rw [hz]
    unfold exL excess
    simp only [List.countP_map]
    rw [num_off b c .queen rfl, num_off b c .rook rfl, num_off b c .knight rfl, bish_off b c true, bish_off b c false]
    have e1 : ∀ dk : Bool, (opos (ub b)).countP (fun p => decide (pcAt b p = ⟨c, .bishop⟩) && (((p.1 + p.2) % 2 == 0) == dk)) =
        (opos (ub b)).countP fun p => decide (pcAt b p = ⟨c, .bishop⟩ ∧ ((p.1 + p.2) % 2 == 0) = dk) := by
      intro dk; apply List.countP_congr; intro p _; simp
    rw [e1 true, e1 false]
    rfl
  have nk : ∀ p ∈ opos (ub b), ¬(p.1 = F ∧ p.2 = R) ∧ ¬(p.1 = df ∧ p.2 = dr) := by
    intro p hp
    have hm := (mem_opos hp).2.2
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2] at hm; unfold ub at hm; rw [hk.wk] at hm; cases hm
    · rintro ⟨h1, h2⟩; rw [h1, h2] at hm; unfold ub at hm; rw [hk.bk] at hm; cases hm
  have pc : ∀ p ∈ opos (ub b), b (qs p.1 p.2) = some ⟨(pcAt b p).color, (pcAt b p).kind⟩ := fun p hp =>
    (pcAt_mem (mem_opos hp).2.2).1
  have hi := h.inv
  have hwp := hi.whitePawns
  have hbp := hi.blackPawns
  have hbu := hi.budget
  rw [men_sum hi, facing_sum] at hbu
  unfold okL
  dsimp only
  rw [hex, hex, hlen]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hz, List.all_eq_true]
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hc : (pcAt b p).color = .black
    · right
      apply Classical.byContradiction; intro hh
      have hh : hits (mcls (ub b) F R p.1 p.2) (pcAt b p).kind = true := by simpa using hh
      have h1 := mcls_hits (b := b) (c := .black) hk.hF hk.hR (mem_opos hp).1 (mem_opos hp).2.1 (nk p hp).1 hh
      have h2 := attacked_of (b := b) (by rw [pc p hp, hc]) h1
      rw [not_attacked h.safe hk.wk] at h2; cases h2
    · left; exact hc
  · rw [hz, List.countP_map]
    refine Nat.ble_eq_true_of_le (countP_le_one _ (opos_nodup _) _ fun x hx y hy hqx hqy => ?_)
    simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq] at hqx hqy
    have g : ∀ p ∈ opos (ub b), (pcAt b p).color = .white → hits (dcls df dr p.1 p.2) (pcAt b p).kind = true →
        atkFrom b .white (qs df dr) (qs p.1 p.2) = true ∧ nearSq (qs df dr) (qs p.1 p.2) = true := by
      intro p hp h1 h2
      have h3 := dcls_hits (b := b) (c := .white) hk.hdf hk.hdr (mem_opos hp).1 (mem_opos hp).2.1 (nk p hp).2 h2
      exact ⟨hits_attack (by rw [pc p hp, h1]) h3.1, h3.2⟩
    have g1 := g x hx hqx.1 hqx.2
    have g2 := g y hy hqy.1 hqy.2
    have := h.near.unique (k := qs df dr) hk.bk g1.1 g2.1 g1.2 g2.2
    have := qs_inj (mem_opos hx).1 (mem_opos hx).2.1 (mem_opos hy).1 (mem_opos hy).2.1 this
    exact Prod.ext this.1 this.2
  · exact Nat.ble_eq_true_of_le (by rw [ha]; exact hwp)
  · exact Nat.ble_eq_true_of_le (by rw [hb]; exact hbp)
  · apply Nat.ble_eq_true_of_le; omega

/-! ## The shape -/

theorem shp_board {b : Board} (h : Nrm b) {F R df dr : Nat} (hk : Kg b F R df dr) : Shp (ub b) F R df dr := by
  have hi := h.inv
  refine ⟨hk.hF, hk.hR, fun f hf r hr => ?_, fun f hf r hr => ?_, fun f hf r hr hp => ?_, fun f hf r hr h1 h2 h3 => ?_⟩
  · constructor
    · intro h1
      exact qs_inj hf hr hk.hF hk.hR (king_unique hi.whiteKing (shOf_o h1) hk.wk)
    · rintro ⟨rfl, rfl⟩; unfold ub; rw [hk.wk]; rfl
  · constructor
    · intro h1
      exact qs_inj hf hr hk.hdf hk.hdr (king_unique hi.blackKing (shOf_x h1) hk.bk)
    · rintro ⟨rfl, rfl⟩; unfold ub; rw [hk.bk]; rfl
  · have : ∃ c, b (qs f r) = some ⟨c, .pawn⟩ := by
      rcases hp with hp | hp
      · exact ⟨.white, shOf_w hp⟩
      · exact ⟨.black, shOf_b hp⟩
    obtain ⟨c, hc⟩ := this
    have := hi.pawnRanks _ c hc
    simp only [rank, qs] at this
    unfold pawnRk
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩
  · have hb := shOf_b h3
    have hh : Hits b .black (qs F R) (qs f r) .pawn := by
      refine .inr (.inr (.inl ⟨rfl, ?_⟩))
      unfold absd at h1
      by_cases h4 : F < f
      · left; exact shift_qs hk.hF hk.hR hf hr (by simp only; omega) (by simp only [fwd]; omega)
      · right; exact shift_qs hk.hF hk.hR hf hr (by simp only; omega) (by simp only [fwd]; omega)
    have := attacked_of hb hh
    rw [not_attacked h.safe hk.wk] at this; cases this

/-! ## Weights -/

theorem prod_mul (l : List Nat) (f g : Nat → Nat) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

/-- Product over all squares. -/
def PP (g : Nat → Nat → Nat) : Nat := ((List.range 8).map fun f => ((List.range 8).map (g f)).prod).prod

theorem PP_mul (g h : Nat → Nat → Nat) : PP (fun f r => g f r * h f r) = PP g * PP h := by
  unfold PP; rw [← prod_mul]; congr 1
  apply List.map_congr_left; intro f _; exact prod_mul _ _ _

theorem PP_congr {g h : Nat → Nat → Nat} (e : ∀ f < 8, ∀ r < 8, g f r = h f r) : PP g = PP h := by
  unfold PP; congr 1
  apply List.map_congr_left; intro f hf
  congr 1
  apply List.map_congr_left; intro r hr
  exact e f (List.mem_range.1 hf) r (List.mem_range.1 hr)

theorem prod_pow (l : List Nat) (c : Nat) (e : Nat → Nat) : (l.map fun a => c ^ e a).prod = c ^ S l e := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, S_cons, Nat.pow_add]

theorem PP_pow (c : Nat) (e : Nat → Nat → Nat) :
    PP (fun f r => c ^ e f r) = c ^ S (List.range 8) fun f => S (List.range 8) (e f) := by
  unfold PP
  rw [← prod_pow]; congr 1
  apply List.map_congr_left; intro f _; exact prod_pow _ _ _

theorem PP_opos (u : Nat → Nat → Sh) (w : Nat × Nat → Nat) :
    ((opos u).map w).prod = PP fun f r => if u f r = .m then w (f, r) else 1 := by
  unfold opos PP
  have h1 : ∀ (l : List Nat) (f : Nat), ((l.filterMap fun r => if u f r = .m then some (f, r) else none).map w).prod =
      (l.map fun r => if u f r = .m then w (f, r) else 1).prod := by
    intro l f
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.filterMap_cons, List.map_cons, List.prod_cons]
      by_cases h : u f r = .m
      · simp only [h, ite_true, List.map_cons, List.prod_cons]; rw [ih]
      · simp only [h, ite_false]; rw [ih, Nat.one_mul]
  generalize List.range 8 = l at h1 ⊢
  have h2 : ∀ m : List Nat, ((m.flatMap fun f => l.filterMap fun r => if u f r = .m then some (f, r) else none).map w).prod =
      (m.map fun f => (l.map fun r => if u f r = .m then w (f, r) else 1).prod).prod := by
    intro m
    induction m with
    | nil => rfl
    | cons f m ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, h1, List.map_cons, List.prod_cons]
  exact h2 l

theorem PP_pos {g : Nat → Nat → Nat} (h : ∀ f r, 0 < g f r) : 0 < PP g := by
  have : ∀ l : List Nat, (∀ x ∈ l, 0 < x) → 0 < l.prod := by
    intro l
    induction l with
    | nil => intro _; exact Nat.one_pos
    | cons a l ih =>
      intro hl; rw [List.prod_cons]
      exact Nat.mul_pos (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  apply this; intro x hx
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 hx
  apply this; intro x hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
  exact h f r

/-- Factor of a cell without the kings. -/
def eK (F R df dr f r : Nat) : Nat :=
  if (f = F ∧ r = R) ∨ (f = df ∧ r = dr) then 1 else ecl F R df dr f r

/-- Common factor of the weights of all shapes for this pair of kings. -/
def Ew (F R df dr : Nat) : Nat := PP (eK F R df dr)

theorem eOf_pos (x : Bool) (d : Fl) : 0 < eOf x d := by cases x <;> cases d <;> decide

theorem Ew_pos (F R df dr : Nat) : 0 < Ew F R df dr := PP_pos fun f r => by
  unfold eK; split
  · decide
  · exact eOf_pos _ _

theorem oOf_64 (x : Bool) (m d : Fl) (h : x = true ∨ m = .n) : oOf (eOf x d) m d * 64 = eOf x d * W512 m d := by
  cases x <;> cases m <;> cases d <;> first | rfl | simp at h

theorem gw_64 {u : Nat → Nat → Sh} {F R df dr : Nat} (h : Shp u F R df dr) {f r : Nat} (hf : f < 8) (hr : r < 8) :
    gw u F R df dr f r * 64 ^ mm (u f r) = eK F R df dr f r *
      if u f r = .m then W512 (mcls u F R f r) (dcls df dr f r) else 1 := by
  have hk := h.king f hf r hr
  have hx := h.other f hf r hr
  have hno : u f r ≠ .o → u f r ≠ .x → eK F R df dr f r = ecl F R df dr f r := by
    intro h1 h2
    unfold eK
    apply ite_eq_right
    rintro (h3 | h3)
    · exact h1 (hk.2 h3)
    · exact h2 (hx.2 h3)
  have hK : (u f r = .o ∨ u f r = .x) → eK F R df dr f r = 1 := by
    intro h1
    unfold eK
    apply ite_eq_left
    rcases h1 with h1 | h1
    · exact .inl (hk.1 h1)
    · exact .inr (hx.1 h1)
  cases hu : u f r with
  | m =>
    rw [hno (by simp [hu]) (by simp [hu])]
    simp only [gw, hu, mm, ite_true, Nat.pow_one]
    unfold ecl
    apply oOf_64
    by_cases h1 : (decide (f = F) || (lineOf F R f r).isSome || decide (absd f F * absd r R = 2)) = true
    · exact .inl h1
    · right
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at h1
      unfold mcls
      rw [ite_eq_right h1.1.1, h1.1.2]
      dsimp only
      rw [ite_eq_right h1.2]
  | o => rw [hK (.inl hu)]; simp [gw, hu, mm]
  | x => rw [hK (.inr hu)]; simp [gw, hu, mm]
  | e => rw [hno (by simp [hu]) (by simp [hu])]; simp [gw, hu, mm]
  | w => rw [hno (by simp [hu]) (by simp [hu])]; simp [gw, hu, mm]
  | b => rw [hno (by simp [hu]) (by simp [hu])]; simp [gw, hu, mm]

theorem gA_64 {u : Nat → Nat → Sh} {F R df dr : Nat} (h : Shp u F R df dr) :
    gA u F R df dr * 64 ^ offs u 8 = Ew F R df dr * ((ofl u F R df dr).map fun x => W512 x.m x.d).prod := by
  have e1 : ((ofl u F R df dr).map fun x => W512 x.m x.d).prod =
      PP fun f r => if u f r = .m then W512 (mcls u F R f r) (dcls df dr f r) else 1 := by
    unfold ofl; rw [List.map_map]
    exact PP_opos u fun p => W512 (mcls u F R p.1 p.2) (dcls df dr p.1 p.2)
  have e2 : 64 ^ offs u 8 = PP fun f r => 64 ^ mm (u f r) := by rw [PP_pow]; rfl
  rw [e1, e2]
  show PP (gw u F R df dr) * _ = _
  unfold Ew
  rw [← PP_mul, ← PP_mul]
  exact PP_congr fun f hf r hr => gw_64 h hf hr

/-! ## Shapes as lists -/

theorem filterMap_congr' {α β : Type} {l : List α} {g h : α → Option β} (e : ∀ a ∈ l, g a = h a) :
    l.filterMap g = l.filterMap h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, e a List.mem_cons_self,
      ih fun b hb => e b (List.mem_cons_of_mem _ hb)]

theorem ofCols_eq (u : Nat → Nat → Sh) {f r : Nat} (hf : f < 8) (hr : r < 8) : ofCols (cols u) f r = u f r := by
  have h1 : (cols u).getD f [] = colOf u f := by
    unfold cols
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hf]; rfl
  unfold ofCols
  rw [h1]
  unfold colOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl

section
variable {u v : Nat → Nat → Sh} (e : ∀ f < 8, ∀ r < 8, u f r = v f r)
include e

theorem pst_congr (f : Nat) (hf : f ≤ 8) : pst u f = pst v f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    have : colOf u f = colOf v f := by
      unfold colOf; apply List.map_congr_left; intro r hr; exact e f (by omega) r (List.mem_range.1 hr)
    simp only [pst, ih (by omega), this]

theorem opos_congr : opos u = opos v := by
  have : ∀ f ∈ List.range 8, ((List.range 8).filterMap fun r => if u f r = .m then some (f, r) else none) =
      (List.range 8).filterMap fun r => if v f r = .m then some (f, r) else none := by
    intro f hf
    apply filterMap_congr'
    intro r hr
    rw [e f (List.mem_range.1 hf) r (List.mem_range.1 hr)]
  unfold opos
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left this]

theorem opn_congr {F R : Nat} (hR : R < 8) (δ : Bool) (t : Nat) (ht : t < 3) (i : Nat)
    (hi : ∀ j ≤ i, 1 ≤ j → fl' F δ j < 8) : opn u F R δ t i = opn v F R δ t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [opn, ih fun j hj => hi j (by omega)]
    cases hk : rk R t (i + 1) with
    | none => rfl
    | some y => simp only [e _ (hi (i + 1) (Nat.le_refl _) (by omega)) y (rk_lt hR ht hk)]

theorem vert_congr {F x y : Nat} (hF : F < 8) : vert u F x y = vert v F x y := by
  unfold vert
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h z hz; have := h z hz; rwa [e F hF z (List.mem_range.1 hz)] at this
  · intro h z hz; have := h z hz; rwa [← e F hF z (List.mem_range.1 hz)] at this

theorem mcls_congr {F R f r : Nat} (hF : F < 8) (hR : R < 8) (hf : f < 8) (hr : r < 8) :
    mcls u F R f r = mcls v F R f r := by
  unfold mcls
  by_cases h : f = F
  · rw [ite_eq_left h, ite_eq_left h, vert_congr e hF, vert_congr e hF]
  · rw [ite_eq_right h, ite_eq_right h]
    cases hl : lineOf F R f r with
    | none => rfl
    | some t =>
      dsimp only
      rw [opn_congr e hR _ t (lineOf_rk F R h hr hl).1 (absd f F - 1) fun j h1 h2 => by
        unfold fl' absd at *
        by_cases h3 : F < f
        · simp only [decide_eq_true h3, ite_true]; omega
        · simp only [decide_eq_false h3, Bool.false_eq_true, ite_false]; omega]

theorem ofl_congr {F R df dr : Nat} (hF : F < 8) (hR : R < 8) : ofl u F R df dr = ofl v F R df dr := by
  unfold ofl
  rw [opos_congr e]
  apply List.map_congr_left
  intro p hp
  have := mem_opos hp
  rw [mcls_congr e hF hR this.1 this.2.1]
end

theorem tau_mem {b : Board} (F R df dr : Nat) : tau b ∈ pi ((ofl (ub b) F R df dr).map fun _ => Lt) := by
  unfold tau ofl
  rw [List.map_map]
  exact mem_pi_map _ (fun _ => Lt) _ fun p hp => (pcAt_mem (mem_opos hp).2.2).2

theorem code_inj {b b' : Board} (h1 : cols (ub b) = cols (ub b')) (h2 : tau b = tau b') : b = b' := by
  have hu : ∀ f < 8, ∀ r < 8, ub b f r = ub b' f r := by
    intro f hf r hr; rw [← ofCols_eq (ub b) hf hr, h1, ofCols_eq (ub b') hf hr]
  funext s
  obtain ⟨f, hf, r, hr, rfl⟩ := qs_surj s
  have h3 := hu f hf r hr
  by_cases hm : ub b' f r = .m
  · unfold tau at h2
    rw [opos_congr hu] at h2
    have hp : (f, r) ∈ opos (ub b') := by
      unfold opos
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
      exact ⟨f, hf, r, hr, by rw [ite_eq_left hm]⟩
    have h4 := List.map_inj_left.1 h2 (f, r) hp
    have a1 := (pcAt_mem (p := (f, r)) (h3.trans hm)).1
    have a2 := (pcAt_mem (p := (f, r)) hm).1
    simp only at a1 a2
    rw [a1, a2, h4]
  · exact shOf_cases h3 hm

/-! ## The bound -/

/-- Boards in normal form with the kings on these squares and a good shape. -/
def Pos (F R df dr : Nat) (b : Board) : Prop :=
  Nrm b ∧ Kg b F R df dr ∧ good (ofl (ub b) F R df dr) = true

/-- One shape: letters times scale times common factor at most weight times value. -/
theorem shape_table {h : Nat → Nat → Nat → Nat → Nat} {Sc : Nat} (hT : TableOK h Sc) {F R df dr : Nat} {b : Board}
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
    (few_ofl (ub b) hk.hF hk.hR hk.hdf hk.hdr hMk hDk) hg (by rw [hlen]; omega) (by omega) (by omega)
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

theorem pair_card {h : Nat → Nat → Nat → Nat → Nat} {Sc : Nat} (hSc : 0 < Sc) (hT : TableOK h Sc) {F R df dr c : Nat}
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
  exact shape_table hT hb

end Chess.R5
