import ChessBound.R5Card
/-!
# Mirror and color flip

Both leave the conditions on the board invariant. `σ` moves the squares, `κ` the colors, `D` the directions.
-/

namespace Chess.R5
open Count

structure Sy where
  σ : Sq → Sq
  κ : Color → Color
  D : Int × Int → Int × Int

/-- Files a and h exchanged. -/
def mir : Sy := ⟨fun s => ⟨8 * (s.val / 8) + (7 - s.val % 8), by omega⟩, id, fun d => (-d.1, d.2)⟩
/-- Ranks 1 and 8 and the colors exchanged. -/
def flp : Sy := ⟨fun s => ⟨8 * (7 - s.val / 8) + s.val % 8, by omega⟩, Color.opp, fun d => (d.1, -d.2)⟩

/-- The transformed board. -/
def Sy.act (g : Sy) (b : Board) : Board := fun s => (b (g.σ s)).map fun p => ⟨g.κ p.color, p.kind⟩

structure Sy.OK (g : Sy) : Prop where
  σσ : ∀ s, g.σ (g.σ s) = s
  κκ : ∀ c, g.κ (g.κ c) = c
  opp : ∀ c, g.κ c.opp = (g.κ c).opp
  mul : ∀ (j : Int) d, g.D (j * d.1, j * d.2) = (j * (g.D d).1, j * (g.D d).2)
  sh : ∀ s d, shift (g.σ s) (g.D d) = (shift s d).map g.σ
  DD : ∀ d, g.D (g.D d) = d
  rook : ∀ d ∈ rookDirs, g.D d ∈ rookDirs
  bish : ∀ d ∈ bishopDirs, g.D d ∈ bishopDirs
  knight : ∀ d ∈ knightDirs, g.D d ∈ knightDirs
  pawn : ∀ c, (g.D (1, -fwd c) = (1, -fwd (g.κ c)) ∧ g.D (-1, -fwd c) = (-1, -fwd (g.κ c))) ∨
    (g.D (1, -fwd c) = (-1, -fwd (g.κ c)) ∧ g.D (-1, -fwd c) = (1, -fwd (g.κ c)))
  dark : ∀ s, isDark (g.σ s) = !isDark s
  perm : (allSq.map g.σ).Perm allSq
  prk : ∀ s, 1 ≤ rank s ∧ rank s ≤ 6 → 1 ≤ rank (g.σ s) ∧ rank (g.σ s) ≤ 6

theorem mkSq_some {f r : Int} {s : Sq} : mkSq f r = some s ↔ (s.val % 8 : Int) = f ∧ (s.val / 8 : Int) = r := by
  unfold mkSq
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; simp only; omega
    · rintro ⟨h1, h2⟩; apply Fin.ext; simp only; omega
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    omega

theorem shift_some {s t : Sq} {d : Int × Int} : shift s d = some t ↔
    (t.val % 8 : Int) = s.val % 8 + d.1 ∧ (t.val / 8 : Int) = s.val / 8 + d.2 := by
  unfold shift; rw [mkSq_some]; simp only [file, rank]; omega

theorem opt_ext {α : Type} {x y : Option α} (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some a => exact absurd ((h a).2 rfl) (by simp)
  | some a => exact ((h a).1 rfl).symm

theorem mir_ok : mir.OK := by
  have h1 : ∀ s, mir.σ (mir.σ s) = s := by decide
  refine ⟨h1, fun _ => rfl, fun _ => rfl, fun j d => ?_, fun s d => ?_, fun d => ?_, by decide, by decide, by decide,
    fun c => ?_, by decide, by decide, by decide⟩
  · simp only [mir, Int.mul_neg]
  · apply opt_ext; intro t
    rw [shift_some, Option.map_eq_some_iff]
    constructor
    · intro h
      refine ⟨mir.σ t, ?_, h1 t⟩
      rw [shift_some]
      simp only [mir] at h ⊢; omega
    · rintro ⟨x, hx, rfl⟩
      rw [shift_some] at hx
      simp only [mir] at hx ⊢; omega
  · simp only [mir, Int.neg_neg]
  · right; exact ⟨rfl, rfl⟩

theorem flp_ok : flp.OK := by
  have h1 : ∀ s, flp.σ (flp.σ s) = s := by decide
  refine ⟨h1, fun c => by cases c <;> rfl, fun _ => rfl, fun j d => ?_, fun s d => ?_, fun d => ?_, by decide, by decide,
    by decide, fun c => ?_, by decide, by decide, by decide⟩
  · simp only [flp, Int.mul_neg]
  · apply opt_ext; intro t
    rw [shift_some, Option.map_eq_some_iff]
    constructor
    · intro h
      refine ⟨flp.σ t, ?_, h1 t⟩
      rw [shift_some]
      simp only [flp] at h ⊢; omega
    · rintro ⟨x, hx, rfl⟩
      rw [shift_some] at hx
      simp only [flp] at hx ⊢; omega
  · simp only [flp, Int.neg_neg]
  · left; cases c <;> exact ⟨rfl, rfl⟩

section
variable {g : Sy} (hg : g.OK)
include hg

theorem act_some {b : Board} {s : Sq} {c : Color} {k : Kind} :
    g.act b s = some ⟨c, k⟩ ↔ b (g.σ s) = some ⟨g.κ c, k⟩ := by
  unfold Sy.act
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨d, k'⟩, h1, h2⟩
    cases h2; rw [h1, hg.κκ]
  · intro h; exact ⟨_, h, by rw [hg.κκ]⟩

theorem act_none {b : Board} {s : Sq} : g.act b s = none ↔ b (g.σ s) = none := by
  unfold Sy.act; simp

theorem act_act (b : Board) : g.act (g.act b) = b := by
  funext s
  unfold Sy.act
  rw [hg.σσ, Option.map_map]
  have : ((fun p : Piece => (⟨g.κ p.color, p.kind⟩ : Piece)) ∘ fun p => ⟨g.κ p.color, p.kind⟩) = id := by
    funext p; simp [Function.comp, hg.κκ]
  rw [this]; simp

theorem shift_back {s t : Sq} {d : Int × Int} (h : shift s d = some t) : shift (g.σ s) (g.D d) = some (g.σ t) := by
  rw [hg.sh, h]; rfl

theorem line_back {b : Board} {k x : Sq} {d : Int × Int} {n : Int} (h : LineAt (g.act b) k x d n) :
    LineAt b (g.σ k) (g.σ x) (g.D d) n := by
  refine ⟨h.1, ?_, fun j h1 h2 u hu => ?_⟩
  · rw [← hg.mul]; exact shift_back hg h.2.1
  · rw [← hg.mul] at hu
    have h3 := shift_back hg hu
    rw [hg.σσ, hg.DD] at h3
    have := h.2.2 j h1 h2 _ h3
    rwa [act_none hg, hg.σσ] at this

theorem hits_back {b : Board} {c : Color} {k x : Sq} {kd : Kind} (h : Hits (g.act b) c k x kd) :
    Hits b (g.κ c) (g.σ k) (g.σ x) kd := by
  have king : ∀ d ∈ kingDirs, g.D d ∈ kingDirs := by
    intro d hd
    unfold kingDirs at *
    rcases List.mem_append.1 hd with h | h
    · exact List.mem_append_left _ (hg.rook d h)
    · exact List.mem_append_right _ (hg.bish d h)
  rcases h with ⟨h0, d, hd, h⟩ | ⟨h0, d, hd, h⟩ | ⟨h0, h⟩ | ⟨d, n, hs, h⟩
  · exact .inl ⟨h0, _, hg.knight d hd, shift_back hg h⟩
  · exact .inr (.inl ⟨h0, _, king d hd, shift_back hg h⟩)
  · refine .inr (.inr (.inl ⟨h0, ?_⟩))
    rcases hg.pawn c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h | h <;> have h := shift_back hg h
    · left; rwa [h1] at h
    · right; rwa [h2] at h
    · right; rwa [h1] at h
    · left; rwa [h2] at h
  · refine .inr (.inr (.inr ⟨g.D d, n, ?_, line_back hg h⟩))
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, hg.rook d h2⟩
    · exact .inr ⟨h1, hg.bish d h2⟩

theorem atk_back {b : Board} {c : Color} {k x : Sq} (h : atkFrom (g.act b) c k x = true) :
    atkFrom b (g.κ c) (g.σ k) (g.σ x) = true := by
  obtain ⟨kd, h1, h2⟩ := atkFrom_iff.1 h
  exact atkFrom_iff.2 ⟨kd, (act_some hg).1 h1, hits_back hg h2⟩

theorem near_back {k x : Sq} (h : nearSq k x = true) : nearSq (g.σ k) (g.σ x) = true := by
  unfold nearSq at *
  rw [List.any_eq_true] at *
  obtain ⟨d, hd, h⟩ := h
  refine ⟨g.D d, ?_, by have := shift_back hg (by simpa using h); simp [this]⟩
  rcases List.mem_append.1 hd with h | h
  · apply List.mem_append_left
    unfold kingDirs at *
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (hg.rook d h)
    · exact List.mem_append_right _ (hg.bish d h)
  · exact List.mem_append_right _ (hg.knight d h)

theorem safe_act {b : Board} {c : Color} (h : kingSafe b (g.κ c) = true) : kingSafe (g.act b) c = true := by
  unfold kingSafe at *
  rw [List.all_eq_true] at *
  intro s hs
  have h1 := h (g.σ s) (by simp [allSq])
  by_cases hk : g.act b s = some ⟨c, .king⟩
  · have h2 := (act_some hg).1 hk
    rw [h2] at h1
    simp only [bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at h1
    rw [hk]
    simp only [bne_self_eq_false, Bool.false_or, Bool.not_eq_true']
    apply Classical.byContradiction; intro h3
    have h3 : attacked (g.act b) c.opp s = true := by simpa using h3
    obtain ⟨x, hx⟩ := attacked_iff.1 h3
    have := attacked_iff.2 ⟨_, atk_back hg hx⟩
    rw [hg.opp, h1] at this; cases this
  · simp [hk]

theorem cnt_act (f : Sq → Bool) : cnt (fun s => f (g.σ s)) = cnt f := by
  unfold Chess.cnt
  have := hg.perm.countP_eq f
  rw [List.countP_map] at this
  exact this

theorem num_act (b : Board) (c : Color) (k : Kind) : num (g.act b) c k = num b (g.κ c) k := by
  unfold num
  rw [← cnt_act hg fun s => b s == some ⟨g.κ c, k⟩]
  congr 1; funext s
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact act_some hg

theorem bish_act (b : Board) (c : Color) (dk : Bool) : bishopsOn (g.act b) c dk = bishopsOn b (g.κ c) (!dk) := by
  unfold bishopsOn
  rw [← cnt_act hg fun s => b s == some ⟨g.κ c, .bishop⟩ && isDark s == !dk]
  congr 1; funext s
  rw [hg.dark]
  have : (g.act b s == some ⟨c, .bishop⟩) = (b (g.σ s) == some ⟨g.κ c, .bishop⟩) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact act_some hg
  rw [this]; cases isDark s <;> cases dk <;> rfl

theorem excess_act (b : Board) (c : Color) : excess (g.act b) c = excess b (g.κ c) := by
  unfold excess
  rw [num_act hg, num_act hg, num_act hg, bish_act hg, bish_act hg]
  simp only [Bool.not_true, Bool.not_false]; omega

theorem men_act (b : Board) : men (g.act b) = men b := by
  unfold men
  rw [← cnt_act hg fun s => (b s).isSome]
  congr 1; funext s; unfold Sy.act; simp

/-- `BoardInv` follows if the facing pairs agree. -/
theorem inv_act {b : Board} (h : BoardInv b) (hf : facing (g.act b) = facing b) : BoardInv (g.act b) := by
  have hc : g.κ .white = .white ∧ g.κ .black = .black ∨ g.κ .white = .black ∧ g.κ .black = .white := by
    have h1 := hg.opp .white
    cases h2 : g.κ .white <;> rw [h2] at h1 <;> simp [Color.opp] at h1 <;> simp [h1]
  have h1 := h.whitePawns; have h2 := h.blackPawns; have h3 := h.budget
  have hr : ∀ s c, g.act b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6 := by
    intro s c hs
    have := hg.prk _ (h.pawnRanks _ _ ((act_some hg).1 hs))
    rwa [hg.σσ] at this
  rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, hr⟩ <;> (try rw [men_act hg, hf]) <;>
      simp only [num_act hg, excess_act hg, e1, e2]
    · exact h.whiteKing
    · exact h.blackKing
    · exact h1
    · exact h2
    · exact h3
  · refine ⟨?_, ?_, ?_, ?_, ?_, hr⟩ <;> (try rw [men_act hg, hf]) <;>
      simp only [num_act hg, excess_act hg, e1, e2]
    · exact h.blackKing
    · exact h.whiteKing
    · exact h2
    · exact h1
    · omega

theorem near_act {b : Board} {t : Color} {c : Castling} {e : Option Sq} (h : NearCheck ⟨b, g.κ t, c, e⟩) :
    NearCheck ⟨g.act b, t, c, e⟩ := by
  unfold NearCheck atKing
  rw [List.all_eq_true]
  intro k _
  by_cases hk : g.act b k = some ⟨t, .king⟩
  · have hk' := (act_some hg).1 hk
    simp only [hk, bne_self_eq_false, Bool.false_or, decide_eq_true_eq]
    refine countP_le_one _ (List.Nodup.sublist List.filter_sublist (by unfold allSq; decide)) _ fun x hx y hy h1 h2 => ?_
    have h3 := atk_back hg (mem_checkers.1 hx)
    have h4 := atk_back hg (mem_checkers.1 hy)
    rw [hg.opp] at h3 h4
    have := h.unique hk' h3 h4 (near_back hg h1) (near_back hg h2)
    have := congrArg g.σ this
    rwa [hg.σσ, hg.σσ] at this
  · simp [hk]
end

end Chess.R5
