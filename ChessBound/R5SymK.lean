import ChessBound.R5Sym
/-!
# Mirror and color flip: facing pairs and condition K
-/

namespace Chess.R5
open Count

/-- Pawns of a list of cells, `true` = white. -/
def wl (L : List (Option Piece)) : List Bool := wd (L.map (shOf .white))

theorem wl_cons (v : Option Piece) (L : List (Option Piece)) : wl (v :: L) = wl [v] ++ wl L := by
  unfold wl; rw [List.map_cons, wd_cons, List.map_cons, List.map_nil, wd_cons]; simp [wd]

theorem wl_append (L L' : List (Option Piece)) : wl (L ++ L') = wl L ++ wl L' := by
  unfold wl wd; rw [List.map_append, List.filterMap_append]

theorem facingOn_wl (b : Board) (f : Fin 8) : facingOn b f = ((wl (fileCells b f)).foldl mstep (0, 0)).2 := by
  unfold facingOn wl; rw [fold_match]

theorem column_wl (b : Board) (f : Fin 8) : column b f = (wl (fileCells b f)).map bc := by
  unfold column
  generalize fileCells b f = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [wl_cons, List.map_append, ← ih, List.filterMap_cons]
    rcases v with _ | ⟨d, k⟩
    · rfl
    · cases d <;> cases k <;> rfl

theorem wl_single_length (v : Option Piece) : (wl [v]).length ≤ 1 := by
  rcases v with _ | ⟨d, k⟩
  · decide
  · cases d <;> cases k <;> decide

theorem wl_length (L : List (Option Piece)) : (wl L).length ≤ L.length := by
  induction L with
  | nil => decide
  | cons v L ih =>
    rw [wl_cons, List.length_append, List.length_cons]
    have := wl_single_length v; omega

theorem file_length {b : Board} (h : BoardInv b) (f : Fin 8) : (wl (fileCells b f)).length ≤ 6 := by
  have h0 : ∀ s : Sq, rank s = 0 ∨ rank s = 7 → wl [b s] = [] := by
    intro s hs
    rcases hb : b s with _ | ⟨d, k⟩
    · rfl
    · cases k with
      | pawn => have := h.pawnRanks s d hb; omega
      | _ => cases d <;> rfl
  unfold fileCells
  rw [show List.finRange 8 = [0] ++ [1, 2, 3, 4, 5, 6] ++ [7] from by decide, List.map_append, List.map_append,
    wl_append, wl_append]
  simp only [List.map_cons (l := []), List.map_nil]
  rw [h0 _ (.inl (by simp [rank] <;> omega)), h0 _ (.inr (by simp [rank] <;> omega))]
  have := wl_length (([1, 2, 3, 4, 5, 6] : List (Fin 8)).map fun r => b ⟨8 * r.val + f.val, by omega⟩)
  simpa using this

theorem mem_Wd (w : List Bool) : ∀ t, w.length = t → w ∈ Wd t := by
  intro t
  induction t generalizing w with
  | zero => intro h; cases w with
    | nil => exact List.mem_singleton.2 rfl
    | cons _ _ => simp at h
  | succ t ih =>
    intro h
    have hne : w ≠ [] := by intro e; rw [e] at h; simp at h
    rw [← List.dropLast_concat_getLast hne]
    unfold Wd
    rw [List.mem_flatMap]
    refine ⟨w.dropLast, ih _ (by rw [List.length_dropLast]; omega), ?_⟩
    cases w.getLast hne <;> simp

/-- Reversed word with exchanged colors. -/
def rv (w : List Bool) : List Bool := (w.reverse).map (!·)

/-- Check a property of all words up to length 6. -/
theorem words6 {q : List Bool → Bool} (h : ((List.range 7).all fun t => (Wd t).all q) = true) (w : List Bool)
    (hw : w.length ≤ 6) : q w = true :=
  List.all_eq_true.1 (List.all_eq_true.1 h w.length (List.mem_range.2 (by omega))) w (mem_Wd w _ rfl)

theorem match_rv (w : List Bool) (hw : w.length ≤ 6) :
    ((rv w).foldl mstep (0, 0)).2 = (w.foldl mstep (0, 0)).2 := by
  have : ((List.range 7).all fun t => (Wd t).all fun w =>
      Nat.beq ((rv w).foldl mstep (0, 0)).2 (w.foldl mstep (0, 0)).2) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (words6 this w hw)

/-! ## Edges -/

def eLR : Edge → Edge | .one c r => .one c (!r) | e => e
def eC : Edge → Edge | .one c r => .one c.opp r | e => e

theorem X_rv (w : List Bool) (hw : w.length ≤ 6) (l r : Edge) :
    X ((rv w).map bc) (eC l) (eC r) = X (w.map bc) l r := by
  have : ((List.range 7).all fun t => (Wd t).all fun w => Edge.all.all fun l => Edge.all.all fun r =>
      Nat.beq (X ((rv w).map bc) (eC l) (eC r)) (X (w.map bc) l r)) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (words6 this w hw) l (Edge.mem_all l)) r
    (Edge.mem_all r))

theorem X_mir (w : List Color) (l r : Edge) : X w (eLR r) (eLR l) = X w l r := by
  have : ((List.range 15).all fun k => Edge.all.all fun l => Edge.all.all fun r =>
      Nat.beq (XC k (eLR r).ix (eLR l).ix) (XC k l.ix r.ix)) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 this _
    (List.mem_range.2 (ccls_lt (wcode w)))) l (Edge.mem_all l)) r (Edge.mem_all r))

theorem KCol_flip {w w' : Fin 8 → List Color} {n : Nat} (h : KCol w n)
    (hw : ∀ i l r, X (w' i) (eC l) (eC r) = X (w i) l r) : KCol w' n := by
  obtain ⟨e, h0, h8, hs⟩ := h
  refine ⟨fun i => eC (e i), by show eC (e 0) = _; rw [h0]; rfl, by show eC (e 8) = _; rw [h8]; rfl, ?_⟩
  have : ∀ i : Fin 8, kcost (w' i) (eC (e i.val)) (eC (e (i.val + 1))) = kcost (w i) (e i.val) (e (i.val + 1)) := by
    intro i; unfold kcost; rw [hw]
    congr 1; cases e (i.val + 1) <;> rfl
  simp only [this]; exact hs

theorem KCol_mirror {w w' : Fin 8 → List Color} {n : Nat} (h : KCol w n)
    (hw : ∀ i : Fin 8, w' i = w ⟨7 - i.val, by omega⟩) : KCol w' n := by
  obtain ⟨e, h0, h8, hs⟩ := h
  refine ⟨fun i => eLR (e (8 - i)), by show eLR (e 8) = _; rw [h8]; rfl, by show eLR (e 0) = _; rw [h0]; rfl, ?_⟩
  have hc : ∀ x : Edge, (eLR x).cost = x.cost := by intro x; cases x <;> rfl
  rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from by decide] at hs ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, kcost, hc] at hs ⊢
  simp only [hw, X_mir] at hs ⊢
  have c0 : (e 0).cost = 0 := by rw [h0]; rfl
  have c8 : (e 8).cost = 0 := by rw [h8]; rfl
  change X (w 0) (e 0) (e 1) + (e 1).cost + (X (w 1) (e 1) (e 2) + (e 2).cost + (X (w 2) (e 2) (e 3) + (e 3).cost +
    (X (w 3) (e 3) (e 4) + (e 4).cost + (X (w 4) (e 4) (e 5) + (e 5).cost + (X (w 5) (e 5) (e 6) + (e 6).cost +
    (X (w 6) (e 6) (e 7) + (e 7).cost + (X (w 7) (e 7) (e 8) + (e 8).cost + 0))))))) ≤ n at hs
  show X (w 7) (e 7) (e 8) + (e 7).cost + (X (w 6) (e 6) (e 7) + (e 6).cost +
    (X (w 5) (e 5) (e 6) + (e 5).cost + (X (w 4) (e 4) (e 5) + (e 4).cost +
    (X (w 3) (e 3) (e 4) + (e 3).cost + (X (w 2) (e 2) (e 3) + (e 2).cost +
    (X (w 1) (e 1) (e 2) + (e 1).cost + (X (w 0) (e 0) (e 1) + (e 0).cost + 0))))))) ≤ n
  omega

/-! ## Boards -/

/-- Condition K for a board. -/
def KB (b : Board) : Prop := ∃ n, men b + n = 32 ∧ KCol (column b) n

/-- Conditions on the board when the side `c` has just moved. -/
structure GB (c : Color) (b : Board) : Prop where
  inv : BoardInv b
  safe : kingSafe b c = true
  near : NearCheck ⟨b, c.opp, ⟨false, false, false, false⟩, none⟩
  kb : KB b

theorem GB.nrm {b : Board} (h : GB .white b) : Nrm b := by
  refine ⟨h.inv, h.safe, h.near, ?_⟩
  obtain ⟨n, h1, h2⟩ := h.kb
  have := kaut_le kA5_chk (by decide) h2
  omega

theorem mir_cells (b : Board) (f : Fin 8) : fileCells (mir.act b) f = fileCells b ⟨7 - f.val, by omega⟩ := by
  unfold fileCells
  apply List.map_congr_left; intro r _
  have : mir.σ ⟨8 * r.val + f.val, by omega⟩ = ⟨8 * r.val + (7 - f.val), by omega⟩ := by
    apply Fin.ext; simp only [mir]; omega
  unfold Sy.act
  rw [this]
  have e : (fun p : Piece => (⟨mir.κ p.color, p.kind⟩ : Piece)) = id := by funext p; rfl
  rw [e]; simp

theorem flp_cells (b : Board) (f : Fin 8) : fileCells (flp.act b) f =
    (fileCells b f).reverse.map (Option.map fun p => ⟨p.color.opp, p.kind⟩) := by
  have h : ∀ r : Fin 8, flp.act b ⟨8 * r.val + f.val, by omega⟩ =
      (b ⟨8 * (7 - r.val) + f.val, by omega⟩).map fun p => ⟨p.color.opp, p.kind⟩ := by
    intro r
    have : flp.σ ⟨8 * r.val + f.val, by omega⟩ = ⟨8 * (7 - r.val) + f.val, by omega⟩ := by
      apply Fin.ext; simp only [flp]; omega
    unfold Sy.act; rw [this]; rfl
  unfold fileCells
  rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from by decide]
  simp only [List.map_cons, List.map_nil, h, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  rfl

theorem wl_flip (L : List (Option Piece)) :
    wl (L.reverse.map (Option.map fun p => ⟨p.color.opp, p.kind⟩)) = rv (wl L) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.reverse_cons, List.map_append, wl_append, ih, wl_cons v L]
    unfold rv
    rw [List.reverse_append, List.map_append]
    congr 1
    rcases v with _ | ⟨d, k⟩
    · rfl
    · cases d <;> cases k <;> rfl

theorem facing_mir (b : Board) : facing (mir.act b) = facing b := by
  unfold facing
  have h : ∀ f, facingOn (mir.act b) f = facingOn b ⟨7 - f.val, by omega⟩ := by
    intro f; unfold facingOn; rw [mir_cells]
  rw [List.map_congr_left fun f _ => h f]
  rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from by decide]
  show facingOn b 7 + (facingOn b 6 + (facingOn b 5 + (facingOn b 4 + (facingOn b 3 + (facingOn b 2 +
    (facingOn b 1 + (facingOn b 0 + 0))))))) = facingOn b 0 + (facingOn b 1 + (facingOn b 2 + (facingOn b 3 +
    (facingOn b 4 + (facingOn b 5 + (facingOn b 6 + (facingOn b 7 + 0)))))))
  omega

theorem facing_flp {b : Board} (hb : BoardInv b) : facing (flp.act b) = facing b := by
  unfold facing
  have h : ∀ f, facingOn (flp.act b) f = facingOn b f := by
    intro f; rw [facingOn_wl, facingOn_wl, flp_cells, wl_flip, match_rv _ (file_length hb f)]
  rw [List.map_congr_left fun f _ => h f]

theorem GB_mir {b : Board} {c : Color} (h : GB c b) : GB c (mir.act b) := by
  refine ⟨inv_act mir_ok h.inv (facing_mir b), safe_act mir_ok h.safe, near_act mir_ok h.near, ?_⟩
  obtain ⟨n, h1, h2⟩ := h.kb
  refine ⟨n, by rw [men_act mir_ok]; exact h1, KCol_mirror h2 fun i => ?_⟩
  unfold column; rw [mir_cells]

theorem GB_flp {b : Board} {c : Color} (h : GB c b) : GB c.opp (flp.act b) := by
  have e : flp.κ c.opp = c := by cases c <;> rfl
  have e' : flp.κ c.opp.opp = c.opp := by cases c <;> rfl
  refine ⟨inv_act flp_ok h.inv (facing_flp h.inv), safe_act flp_ok (by rw [e]; exact h.safe),
    near_act flp_ok (by rw [e']; exact h.near), ?_⟩
  obtain ⟨n, h1, h2⟩ := h.kb
  refine ⟨n, by rw [men_act flp_ok]; exact h1, KCol_flip h2 fun i l r => ?_⟩
  rw [column_wl, column_wl, flp_cells, wl_flip]
  exact X_rv _ (file_length h.inv i) l r

/-! ## The number of boards -/

theorem CardLE.of_inj {α : Type} {P Q : α → Prop} {N : Nat} (h : CardLE Q N) (g : α → α)
    (h1 : ∀ x, P x → Q (g x)) (h2 : ∀ x, g (g x) = x) : CardLE P N := by
  obtain ⟨f, f1, f2⟩ := h
  refine ⟨fun x => f (g x), fun x hx => f1 _ (h1 x hx), fun x y hx hy hxy => ?_⟩
  have := f2 _ _ (h1 x hx) (h1 y hy) hxy
  rw [← h2 x, this, h2]

/-- Boards in normal form with Black's king on files a to d. -/
def Half (b : Board) : Prop := Nrm b ∧ ∃ df < 4, ∃ dr < 8, b (qs df dr) = some ⟨.black, .king⟩

theorem king_at {b : Board} (h : num b c .king = 1) : ∃ f < 8, ∃ r < 8, b (qs f r) = some ⟨c, .king⟩ := by
  unfold num Chess.cnt at h
  have : 0 < allSq.countP fun s => b s == some ⟨c, .king⟩ := by omega
  obtain ⟨s, _, hs⟩ := List.countP_pos_iff.1 this
  obtain ⟨f, hf, r, hr, rfl⟩ := qs_surj s
  exact ⟨f, hf, r, hr, by simpa using hs⟩

theorem half_total {N : Nat} (h : CardLE Half N) (c : Color) : CardLE (GB c) (2 * N) := by
  have h1 : CardLE (GB .white) (2 * N) := by
    have h2 : CardLE (fun b => GB .white b ∧ ∃ df < 4, ∃ dr < 8, b (qs df dr) = some ⟨.black, .king⟩) N :=
      h.mono (fun b hb => ⟨hb.1.nrm, hb.2⟩) (Nat.le_refl _)
    have h3 := CardLE.of_inj (P := fun b => GB .white b ∧ ∃ df < 8, 4 ≤ df ∧ ∃ dr < 8, b (qs df dr) = some ⟨.black, .king⟩)
      h2 mir.act (fun b hb => by
        obtain ⟨hb, df, hdf, h4, dr, hdr, hk⟩ := hb
        refine ⟨GB_mir hb, 7 - df, by omega, dr, hdr, (act_some mir_ok).2 ?_⟩
        have : mir.σ (qs (7 - df) dr) = qs df dr := by apply Fin.ext; simp only [mir, qs]; omega
        rw [this]; exact hk) (act_act mir_ok)
    refine (h2.or h3).mono (fun b hb => ?_) (by omega)
    obtain ⟨f, hf, r, hr, hk⟩ := king_at hb.inv.blackKing
    by_cases h4 : f < 4
    · exact .inl ⟨hb, f, h4, r, hr, hk⟩
    · exact .inr ⟨hb, f, hf, by omega, r, hr, hk⟩
  cases c with
  | white => exact h1
  | black => exact CardLE.of_inj h1 flp.act (fun b hb => GB_flp hb) (act_act flp_ok)

end Chess.R5
