import ChessBound.R5TableCol
import ChessBound.R5TableKer
/-!
# The bad shapes, part 1

A shape is bad if more officers have a class at both kings than officers have no class. The number of boards with a bad shape is
bounded by a sum over pairs of kings, sets of officers and placements of pawns: the pawns are ignored as blockers for the classes,
and the letters are bounded by the entry of the table of constants for officers without classes.
-/

namespace Chess.R5
open Count T
set_option linter.constructorNameAsVariable false

/-! ## Letters without classes -/

theorem ite_iff' {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : (if p then 1 else 0) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.2 hq))]

/-- The officers without their classes. -/
def noCls (l : List Of) : List Of := l.map fun x => ⟨.n, .n, x.dark⟩

theorem okL_plain {a b f : Nat} {l : List Of} {τ : List Piece} (h : okL a b f l τ = true) : okL a b f (noCls l) τ = true := by
  have hz : (noCls l).zip τ = (l.zip τ).map fun y => ((⟨.n, .n, y.1.dark⟩ : Of), y.2) := by
    unfold noCls; rw [List.zip_map_left]; rfl
  have hex : ∀ c, exL c ((l.zip τ).map fun y => ((⟨.n, .n, y.1.dark⟩ : Of), y.2)) = exL c (l.zip τ) := by
    intro c; unfold exL; simp only [List.countP_map]; rfl
  have hlen : (noCls l).length = l.length := by unfold noCls; rw [List.length_map]
  unfold okL at h ⊢
  dsimp only at h ⊢
  rw [hz, hex, hex, hlen]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨⟨?_, ?_⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · rw [List.all_eq_true]; intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy
    simp [hits]
  · rw [List.countP_map]
    have : ((fun y : Of × Piece => decide (y.2.color = .white) && hits y.1.d y.2.kind) ∘ fun y : Of × Piece => ((⟨.n, .n, y.1.dark⟩ : Of), y.2)) =
        fun _ => false := by funext y; simp [hits]
    rw [this]; simp

/-! ## Rays of `M`'s king -/

/-- Number of the ray through a square, 8 for the squares that are on no ray. -/
def rc (F R : Nat) (p : Nat × Nat) : Nat :=
  if p.1 = F then (if p.2 = R then 8 else if p.2 < R then 0 else 1)
  else match lineOf F R p.1 p.2 with
    | none => 8
    | some t => 2 + 2 * t + (if p.1 < F then 0 else 1)

theorem rc_lt (F R : Nat) (p : Nat × Nat) : rc F R p < 9 := by
  unfold rc
  split
  · repeat' split
    all_goals omega
  · split
    · omega
    · rename_i t h
      have : t < 3 := by unfold lineOf at h; repeat' split at h
                         all_goals first | (cases h; omega) | cases h
      split <;> omega

/-- On every ray at most one officer has a class of a line. -/
theorem first_unique {u : Nat → Nat → Sh} {F R : Nat} {x y : Nat × Nat} (x2 : x.2 < 8) (y2 : y.2 < 8) (xm : u x.1 x.2 = .m)
    (ym : u y.1 y.2 = .m) (kx : ¬(x.1 = F ∧ x.2 = R)) (ky : ¬(y.1 = F ∧ y.2 = R)) (hx : mcls u F R x.1 x.2 = .o ∨ mcls u F R x.1 x.2 = .g)
    (hy : mcls u F R y.1 y.2 = .o ∨ mcls u F R y.1 y.2 = .g) (hc : rc F R x = rc F R y) : x = y := by
  obtain ⟨xf, xr⟩ := x; obtain ⟨yf, yr⟩ := y
  simp only at *
  have col : ∀ {f r : Nat}, f = F → (mcls u F R f r = .o ∨ mcls u F R f r = .g) →
      (if r < R then vert u F (r + 1) R else vert u F (R + 1) r) = true := by
    intro f r hf h
    rcases h with h | h
    · rcases mcls_o h with h | h
      · exact h.2
      · exact absurd hf h.1
    · exact absurd hf (mcls_g h).1
  have lin : ∀ {f r : Nat}, f ≠ F → (mcls u F R f r = .o ∨ mcls u F R f r = .g) →
      ∃ t, lineOf F R f r = some t ∧ opn u F R (decide (F < f)) t (absd f F - 1) = true := by
    intro f r hf h
    rcases h with h | h
    · rcases mcls_o h with h | h
      · exact absurd h.1 hf
      · exact ⟨1, h.2.1, h.2.2⟩
    · obtain ⟨_, t, _, h1, h2⟩ := mcls_g h
      exact ⟨t, h1, h2⟩
  by_cases h1 : xf = F
  · by_cases h2 : yf = F
    · have a := col h1 hx
      have b := col h2 hy
      subst h1; subst h2
      have hs : xr < R ↔ yr < R := by
        unfold rc at hc; simp only [ite_true] at hc
        repeat' split at hc
        all_goals omega
      have : xr = yr := by
        apply Classical.byContradiction; intro hne
        by_cases hr : xr < R
        · rw [ite_eq_left hr] at a
          rw [ite_eq_left (hs.1 hr)] at b
          by_cases h10 : xr < yr
          · have := vert_all a yr y2 (by omega) (hs.1 hr); rw [ym] at this; cases this
          · have := vert_all b xr x2 (by omega) hr; rw [xm] at this; cases this
        · rw [ite_eq_right hr] at a
          rw [ite_eq_right (fun h => hr (hs.2 h))] at b
          by_cases h10 : xr < yr
          · have := vert_all b xr x2 (by omega) h10; rw [xm] at this; cases this
          · have := vert_all a yr y2 (by omega) (by omega); rw [ym] at this; cases this
      rw [this]
    · obtain ⟨t, b1, _⟩ := lin h2 hy
      exfalso; unfold rc at hc; simp only [h1, h2, b1, ite_true, ite_false] at hc
      repeat' split at hc
      all_goals omega
  · obtain ⟨t, a1, a2⟩ := lin h1 hx
    by_cases h2 : yf = F
    · exfalso; unfold rc at hc; simp only [h1, h2, a1, ite_true, ite_false] at hc
      repeat' split at hc
      all_goals omega
    · obtain ⟨t', b1, b2⟩ := lin h2 hy
      unfold rc at hc; simp only [h1, h2, a1, b1, ite_false] at hc
      have hs : xf < F ↔ yf < F := by repeat' split at hc
                                      all_goals omega
      have ht : t = t' := by repeat' split at hc
                             all_goals omega
      subst ht
      obtain ⟨e1, e2⟩ := line_unique x2 y2 h1 h2 hs a1 b1 a2 b2 xm ym
      rw [e1, e2]

theorem rc_flag {u : Nat → Nat → Sh} {F R : Nat} {x : Nat × Nat} (kx : ¬(x.1 = F ∧ x.2 = R))
    (hx : mcls u F R x.1 x.2 = .o ∨ mcls u F R x.1 x.2 = .g) : rc F R x < 8 := by
  unfold rc
  by_cases h1 : x.1 = F
  · rw [ite_eq_left h1, ite_eq_right (fun h => kx ⟨h1, h⟩)]; split <;> omega
  · rw [ite_eq_right h1]
    have : ∃ t, lineOf F R x.1 x.2 = some t := by
      rcases hx with h | h
      · rcases mcls_o h with h | h
        · exact absurd h.1 h1
        · exact ⟨1, h.2.1⟩
      · obtain ⟨_, t, _, h1, _⟩ := mcls_g h; exact ⟨t, h1⟩
    obtain ⟨t, h⟩ := this
    rw [h]
    have : t < 3 := by unfold lineOf at h; repeat' split at h
                       all_goals first | (cases h; omega) | cases h
    simp only; split <;> omega

theorem flags_le_rays (u : Nat → Nat → Sh) {F R : Nat} (hM : u F R ≠ .m) :
    (opos u).countP (fun p => decide (mcls u F R p.1 p.2 = .o ∨ mcls u F R p.1 p.2 = .g)) ≤
      S (List.range 8) fun i => if (opos u).any (fun p => Nat.beq (rc F R p) i) = true then 1 else 0 := by
  have notK : ∀ p ∈ opos u, ¬(p.1 = F ∧ p.2 = R) := by
    rintro p hp ⟨h1, h2⟩; have := (mem_opos hp).2.2; rw [h1, h2] at this; exact hM this
  have h3 : (opos u).countP (fun p => decide (mcls u F R p.1 p.2 = .o ∨ mcls u F R p.1 p.2 = .g)) =
      S (List.range 8) fun i => (opos u).countP fun p => decide (mcls u F R p.1 p.2 = .o ∨ mcls u F R p.1 p.2 = .g) && Nat.beq (rc F R p) i := by
    simp only [countP_eq_S]
    rw [S_comm]
    apply S_congr; intro p hp
    by_cases h : mcls u F R p.1 p.2 = .o ∨ mcls u F R p.1 p.2 = .g
    · have := S_ite_eq (List.range 8) List.nodup_range (rc F R p) fun _ => 1
      rw [ite_eq_left (List.mem_range.2 (rc_flag (notK p hp) h))] at this
      simp only [h, decide_true, Bool.true_and, ite_true, beq_iff]
      exact this.symm
    · simp [h, S_zero]
  rw [h3]
  apply S_mono; intro i _
  by_cases ha : (opos u).any (fun p => Nat.beq (rc F R p) i) = true
  · rw [ite_eq_left ha]
    refine countP_le_one _ (opos_nodup u) _ fun x hx y hy hqx hqy => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff] at hqx hqy
    exact first_unique (mem_opos hx).2.1 (mem_opos hy).2.1 (mem_opos hx).2.2 (mem_opos hy).2.2 (notK x hx) (notK y hy) hqx.1 hqy.1
      (hqx.2.trans hqy.2.symm)
  · rw [ite_eq_right ha, Nat.le_zero, List.countP_eq_zero]
    intro p hp h
    rw [Bool.and_eq_true] at h
    exact ha (List.any_eq_true.2 ⟨p, hp, h.2⟩)

/-! ## Sets of officers -/

def sq_64 : List (Nat × Nat) := (List.range 8).flatMap fun f => (List.range 8).map fun r => (f, r)

theorem mem_sq64 {p : Nat × Nat} (h1 : p.1 < 8) (h2 : p.2 < 8) : p ∈ sq_64 := by
  unfold sq_64
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨p.1, h1, p.2, h2, rfl⟩

/-- Factor of the number of officers in the exponents. -/
def Zz : Nat := 40

/-- The squares of ray `i`; `i = 8`: the others. -/
def segF (F R i : Nat) : List (Nat × Nat) := sq_64.filter fun p => Nat.beq (rc F R p) i

/-- Exponent of an officer on a square, 0 for the squares of the kings. -/
def ce (F R df dr : Nat) (p : Nat × Nat) : Nat :=
  if (p.1 = F ∧ p.2 = R) ∨ (p.1 = df ∧ p.2 = dr) then 0
  else Zz + (if dcls df dr p.1 p.2 = .n then 0 else 1) + (if absd p.1 F * absd p.2 R = 2 then 1 else 0)

def eS (c : Nat × Nat → Nat) (cs : List (Nat × Nat)) (w : List Bool) : Nat := S (cs.zip w) fun y => if y.2 = true then c y.1 else 0
def eT (c : Nat × Nat → Nat) (F R i : Nat) (w : List Bool) : Nat :=
  eS c (segF F R i) w + if (Nat.blt i 8 && w.any id) = true then 1 else 0
def eO (c : Nat × Nat → Nat) (F R : Nat) (o : List (List Bool)) : Nat := S ((List.range 9).zip o) fun y => eT c F R y.1 y.2

def alph (c : Nat × Nat → Nat) (p : Nat × Nat) : List Bool := if c p = 0 then [false] else [false, true]
def Ow (c : Nat × Nat → Nat) (F R : Nat) : List (List (List Bool)) := pi ((List.range 9).map fun i => pi ((segF F R i).map (alph c)))

def isM (u : Nat → Nat → Sh) (p : Nat × Nat) : Bool := decide (u p.1 p.2 = .m)
def encO (F R : Nat) (u : Nat → Nat → Sh) : List (List Bool) := (List.range 9).map fun i => (segF F R i).map (isM u)

theorem zip_self_map {α β : Type} (l : List α) (g : α → β) : l.zip (l.map g) = l.map fun a => (a, g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem S_filter {α : Type} (l : List α) (q : α → Bool) (g : α → Nat) : S (l.filter q) g = S l fun a => if q a = true then g a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, S_cons, ← ih]
    by_cases h : q a = true
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h, Nat.zero_add]

theorem S_segs (F R : Nat) (g : Nat × Nat → Nat) : (S (List.range 9) fun i => S (segF F R i) g) = S sq_64 g := by
  rw [S_key sq_64 (rc F R) 9 (fun p _ => rc_lt F R p) fun _ => g]
  apply S_congr; intro i _
  unfold segF; rw [S_filter]; simp only [beq_iff]

theorem S_sq64_M (u : Nat → Nat → Sh) (g : Nat × Nat → Nat) : (S sq_64 fun p => if isM u p = true then g p else 0) = S (opos u) g := by
  rw [S_opos]
  unfold sq_64
  rw [S_flatMap]
  apply S_congr; intro f _
  rw [S_map]
  apply S_congr; intro r _
  simp only [isM, decide_eq_true_eq]

theorem knight_h (u : Nat → Nat → Sh) {F R f r : Nat} (h : absd f F * absd r R = 2) : mcls u F R f r = .h := by
  have h2 := mul_two h
  unfold mcls
  rw [ite_eq_right (by unfold absd at h2; omega)]
  have : lineOf F R f r = none := by
    unfold lineOf
    rw [ite_eq_right (by unfold absd at *; omega), ite_eq_right (by unfold absd at *; omega), ite_eq_right (by unfold absd at *; omega)]
  rw [this]; simp only; rw [ite_eq_left h]

/-- The exponent of the officers of a bad shape: the part below `Zz` is larger than the number of officers. -/
theorem eO_bad {u : Nat → Nat → Sh} {F R df dr : Nat} (hF : F < 8) (hR : R < 8) (hdf : df < 8) (hdr : dr < 8) (hM : u F R ≠ .m)
    (hD : u df dr ≠ .m) (hb : good (ofl u F R df dr) = false) :
    eO (ce F R df dr) F R (encO F R u) / Zz = (opos u).length ∧
      (opos u).length < eO (ce F R df dr) F R (encO F R u) % Zz := by
  have hfew := few_ofl u hF hR hdf hdr hM hD
  have cnt : ∀ q : Of → Bool, (ofl u F R df dr).countP q =
      (opos u).countP fun p => q ⟨mcls u F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩ := by
    intro q; unfold ofl; rw [List.countP_map]; rfl
  have notK : ∀ p ∈ opos u, ¬((p.1 = F ∧ p.2 = R) ∨ (p.1 = df ∧ p.2 = dr)) := by
    rintro p hp (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := (mem_opos hp).2.2; rw [h1, h2] at this; exact hM this
    · have := (mem_opos hp).2.2; rw [h1, h2] at this; exact hD this
  -- the exponent
  have e1 : eO (ce F R df dr) F R (encO F R u) = Zz * (opos u).length +
      ((opos u).countP (fun p => decide (dcls df dr p.1 p.2 ≠ .n)) + (opos u).countP (fun p => decide (absd p.1 F * absd p.2 R = 2)) +
        S (List.range 8) fun i => if (opos u).any (fun p => Nat.beq (rc F R p) i) = true then 1 else 0) := by
    unfold eO encO eT eS
    rw [zip_self_map, S_map]
    simp only
    rw [S_add]
    have a1 : (S (List.range 9) fun i => S ((segF F R i).zip ((segF F R i).map (isM u))) fun y => if y.2 = true then ce F R df dr y.1 else 0) =
        S (opos u) (ce F R df dr) := by
      rw [← S_sq64_M, ← S_segs F R]
      apply S_congr; intro i _
      rw [zip_self_map, S_map]
    have a2 : S (opos u) (ce F R df dr) = Zz * (opos u).length +
        ((opos u).countP (fun p => decide (dcls df dr p.1 p.2 ≠ .n)) + (opos u).countP (fun p => decide (absd p.1 F * absd p.2 R = 2))) := by
      rw [countP_eq_S, countP_eq_S, ← S_add, Nat.mul_comm, ← S_const, ← S_add]
      apply S_congr; intro p hp
      unfold ce
      rw [ite_eq_right (notK p hp)]
      by_cases h1 : dcls df dr p.1 p.2 = .n <;> by_cases h2 : absd p.1 F * absd p.2 R = 2 <;> simp [h1, h2]
    have a3 : (S (List.range 9) fun i => if (Nat.blt i 8 && ((segF F R i).map (isM u)).any id) = true then 1 else 0) =
        S (List.range 8) fun i => if (opos u).any (fun p => Nat.beq (rc F R p) i) = true then 1 else 0 := by
      rw [S_range_succ]
      simp only [show Nat.blt 8 8 = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
      apply S_congr; intro i hi
      rw [List.mem_range] at hi
      apply ite_iff'
      rw [show Nat.blt i 8 = true by rw [Nat.blt_eq]; exact hi, Bool.true_and, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨x, hx, hx2⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        unfold segF at hp
        rw [List.mem_filter] at hp
        have hp1 := hp.1
        unfold sq_64 at hp1
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp1
        obtain ⟨f, hf, r, hr, rfl⟩ := hp1
        refine ⟨(f, r), ?_, hp.2⟩
        unfold opos
        simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
        have : u f r = .m := by simpa [isM] using hx2
        exact ⟨f, hf, r, hr, by rw [ite_eq_left this]⟩
      · rintro ⟨p, hp, hp2⟩
        have hm := mem_opos hp
        refine ⟨isM u p, List.mem_map.2 ⟨p, ?_, rfl⟩, by simp [isM, hm.2.2]⟩
        unfold segF; rw [List.mem_filter]
        exact ⟨mem_sq64 hm.1 hm.2.1, hp2⟩
    rw [a1, a2, a3]; omega
  have k1 : (opos u).countP (fun p => decide (absd p.1 F * absd p.2 R = 2)) =
      (opos u).countP fun p => decide (mcls u F R p.1 p.2 = .h) := by
    apply List.countP_congr; intro p _
    simp only [decide_eq_true_eq]
    exact ⟨fun h => knight_h u h, fun h => mcls_h h⟩
  have k2 := flags_le_rays u (R := R) hM
  have k3 : (S (List.range 8) fun i => if (opos u).any (fun p => Nat.beq (rc F R p) i) = true then 1 else 0) ≤ 8 := by
    refine Nat.le_trans (S_le_const _ _ 1 fun i _ => by split <;> omega) (by simp)
  have k4 := hfew.mh
  have k5 := hfew.d
  rw [cnt] at k4
  rw [cnt, cnt, cnt] at k5
  have k6 : (opos u).countP (fun p => decide (dcls df dr p.1 p.2 ≠ .n)) =
      (opos u).countP (fun p => decide (dcls df dr p.1 p.2 = .o)) + (opos u).countP (fun p => decide (dcls df dr p.1 p.2 = .g)) +
        (opos u).countP (fun p => decide (dcls df dr p.1 p.2 = .h)) := by
    simp only [countP_eq_S]; rw [← S_add, ← S_add]
    apply S_congr; intro p _; cases dcls df dr p.1 p.2 <;> simp
  have hb' : ¬ (ofl u F R df dr).countP (fun x => decide (x.m ≠ .n) && decide (x.d ≠ .n)) ≤
      (ofl u F R df dr).countP fun x => decide (x.m = .n) && decide (x.d = .n) := by
    intro h; unfold good at hb; rw [Nat.ble_eq_true_of_le h] at hb; cases hb
  rw [cnt, cnt] at hb'
  have k7 : (opos u).countP (fun p => decide (mcls u F R p.1 p.2 ≠ .n) && decide (dcls df dr p.1 p.2 ≠ .n)) + (opos u).length =
      (opos u).countP (fun p => decide (mcls u F R p.1 p.2 = .n) && decide (dcls df dr p.1 p.2 = .n)) +
      ((opos u).countP (fun p => decide (mcls u F R p.1 p.2 = .o ∨ mcls u F R p.1 p.2 = .g)) +
        (opos u).countP (fun p => decide (mcls u F R p.1 p.2 = .h)) + (opos u).countP (fun p => decide (dcls df dr p.1 p.2 ≠ .n))) := by
    have : (opos u).length = S (opos u) fun _ => 1 := by rw [S_const, Nat.mul_one]
    simp only [countP_eq_S]; rw [this, ← S_add, ← S_add, ← S_add, ← S_add]
    apply S_congr; intro p _; cases mcls u F R p.1 p.2 <;> cases dcls df dr p.1 p.2 <;> simp
  rw [e1]
  unfold Zz
  simp only at hb' k4 k5
  omega

theorem encO_mem {u : Nat → Nat → Sh} {F R df dr : Nat} (hM : u F R ≠ .m) (hD : u df dr ≠ .m) :
    encO F R u ∈ Ow (ce F R df dr) F R := by
  unfold encO Ow
  refine mem_pi_map (List.range 9) (fun i => pi ((segF F R i).map (alph (ce F R df dr)))) _ fun i _ => ?_
  refine mem_pi_map _ (alph (ce F R df dr)) _ fun p _ => ?_
  unfold alph
  by_cases h : ce F R df dr p = 0
  · rw [ite_eq_left h]
    have : (p.1 = F ∧ p.2 = R) ∨ (p.1 = df ∧ p.2 = dr) := by
      apply Classical.byContradiction; intro h2
      unfold ce at h; rw [ite_eq_right h2] at h; unfold Zz at h; omega
    have h3 : u p.1 p.2 ≠ .m := by
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact hM
      · exact hD
    simp [isM, h3]
  · rw [ite_eq_right h]; cases isM u p <;> simp

theorem encO_inj {u v : Nat → Nat → Sh} {F R : Nat} (h : encO F R u = encO F R v) {f r : Nat} (hf : f < 8) (hr : r < 8) :
    u f r = .m ↔ v f r = .m := by
  unfold encO at h
  have h1 := List.map_inj_left.1 h (rc F R (f, r)) (List.mem_range.2 (rc_lt F R _))
  have h2 := List.map_inj_left.1 h1 (f, r) (by unfold segF; rw [List.mem_filter]; exact ⟨mem_sq64 hf hr, (beq_iff _ _).2 rfl⟩)
  simp only [isM, decide_eq_decide] at h2
  exact h2

/-! ## Placements of the pawns -/

def pcs : Sh → Option Bool | .w => some true | .b => some false | _ => none

/-- White pawns, black pawns and pairs of a file in one number. -/
def ky (c : List (Option Bool)) : Nat :=
  (c.filterMap id).countP (· = true) + 49 * (c.filterMap id).countP (· = false) + 2401 * ((c.filterMap id).foldl mstep (0, 0)).2

def encP (u : Nat → Nat → Sh) : List (List (Option Bool)) := (List.range 8).map fun f => (List.range 6).map fun r => pcs (u f (r + 1))
def Pc : List (List (Option Bool)) := pi (List.replicate 6 [none, some true, some false])
def Pw : List (List (List (Option Bool))) := pi (List.replicate 8 Pc)

theorem encP_mem (u : Nat → Nat → Sh) : encP u ∈ Pw := by
  unfold encP Pw
  have h1 : List.replicate 8 Pc = (List.range 8).map fun _ => Pc := rfl
  rw [h1]
  refine mem_pi_map _ (fun _ => Pc) _ fun f _ => ?_
  unfold Pc
  have h2 : List.replicate 6 [none, some true, some false] = (List.range 6).map fun _ => [none, some true, some false] := rfl
  rw [h2]
  refine mem_pi_map _ (fun _ => [none, some true, some false]) _ fun r _ => ?_
  cases u f (r + 1) <;> simp [pcs]

theorem wd_col {u : Nat → Nat → Sh} {f : Nat} (h0 : pcs (u f 0) = none) (h7 : pcs (u f 7) = none) :
    wd (colOf u f) = ((List.range 6).map fun r => pcs (u f (r + 1))).filterMap id := by
  have e : ∀ l : List Sh, wd l = l.filterMap pcs := by
    intro l; unfold wd; congr 1
  rw [e]
  unfold colOf
  rw [show List.range 8 = 0 :: ((List.range 6).map (· + 1) ++ [7]) by decide]
  rw [List.map_cons, List.filterMap_cons, h0]
  simp only
  rw [List.map_append, List.filterMap_append]
  simp only [List.map_cons, List.map_nil, List.filterMap_cons, h7, List.filterMap_nil, List.append_nil]
  rw [List.map_map, List.filterMap_map, List.filterMap_map]
  rfl

theorem S_ky {u : Nat → Nat → Sh} (h0 : ∀ f < 8, pcs (u f 0) = none) (h7 : ∀ f < 8, pcs (u f 7) = none) :
    S (encP u) ky = (pst u 8).a + 49 * (pst u 8).b + 2401 * (pst u 8).f := by
  have key : ∀ n ≤ 8, (S (List.range n) fun f => ky ((List.range 6).map fun r => pcs (u f (r + 1)))) =
      (pst u n).a + 49 * (pst u n).b + 2401 * (pst u n).f := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [S_range_succ, ih (by omega)]
      have a1 : (pst u (n + 1)).a = (pst u n).a + (wd (colOf u n)).countP (· = true) := rfl
      have a2 : (pst u (n + 1)).b = (pst u n).b + (wd (colOf u n)).countP (· = false) := rfl
      have a3 : (pst u (n + 1)).f = (pst u n).f + ((wd (colOf u n)).foldl mstep (0, 0)).2 := rfl
      rw [a1, a2, a3, wd_col (h0 n (by omega)) (h7 n (by omega))]
      unfold ky; omega
  unfold encP; rw [S_map]; exact key 8 (Nat.le_refl _)

/-! ## The bound for given squares of the kings -/

/-- Boards with a bad shape. -/
def BadP (F R df dr : Nat) (b : Board) : Prop := Nrm b ∧ Kg b F R df dr ∧ good (ofl (ub b) F R df dr) = false

/-- Bound for the letters of `n` officers, pawns and pairs in one number. -/
noncomputable def Gk (n k : Nat) : Nat :=
  if n + k % 49 + k / 49 % 49 ≤ 30 ∧ k % 49 ≤ 8 ∧ k / 49 % 49 ≤ 8 ∧ k / 2401 ≤ k % 49 ∧ k / 2401 ≤ k / 49 % 49 then
    ctab n (k % 49) (k / 49 % 49) (k / 2401) else 0

noncomputable def Psi (j k : Nat) : Nat := if j / Zz < j % Zz then Gk (j / Zz) k else 0

/-- The table bounds the letters of officers without classes. -/
def PlainOK : Prop := ∀ (l : List Of) (a b f : Nat), l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f (noCls l) ≤ ctab l.length a b f

theorem pcs_edge {b : Board} {F R df dr : Nat} (hs : Shp (ub b) F R df dr) {f r : Nat} (hf : f < 8) (hr : r < 8) (h : r = 0 ∨ r = 7) :
    pcs (ub b f r) = none := by
  have := hs.pawn f hf r hr
  cases hu : ub b f r with
  | w => have := this (.inl hu); unfold pawnRk at this; rcases h with rfl | rfl <;> cases this
  | b => have := this (.inr hu); unfold pawnRk at this; rcases h with rfl | rfl <;> cases this
  | _ => rfl

theorem ub_inj {b b' : Board} {F R df dr : Nat} (hs : Shp (ub b) F R df dr) (hs' : Shp (ub b') F R df dr)
    (h1 : encO F R (ub b) = encO F R (ub b')) (h2 : encP (ub b) = encP (ub b')) : ∀ f < 8, ∀ r < 8, ub b f r = ub b' f r := by
  intro f hf r hr
  have a1 := encO_inj h1 hf hr
  have a2 := hs.king f hf r hr
  have a3 := hs'.king f hf r hr
  have a4 := hs.other f hf r hr
  have a5 := hs'.other f hf r hr
  have a6 : pcs (ub b f r) = pcs (ub b' f r) := by
    by_cases he : r = 0 ∨ r = 7
    · rw [pcs_edge hs hf hr he, pcs_edge hs' hf hr he]
    · unfold encP at h2
      have h3 := List.map_inj_left.1 (List.map_inj_left.1 h2 f (List.mem_range.2 hf)) (r - 1) (List.mem_range.2 (by omega))
      rwa [show r - 1 + 1 = r by omega] at h3
  rw [← a3] at a2; rw [← a5] at a4
  revert a1 a2 a4 a6
  generalize ub b f r = x
  generalize ub b' f r = y
  cases x <;> cases y <;> simp [pcs]

theorem pair_bad (hN : PlainOK) (F R df dr : Nat) :
    CardLE (BadP F R df dr) (S (Ow (ce F R df dr) F R) fun o => S Pw fun P => Psi (eO (ce F R df dr) F R o) (S P ky)) := by
  classical
  let en : Board → List (List Bool) × List (List (Option Bool)) := fun b => (encO F R (ub b), encP (ub b))
  let X := List (List Bool) × List (List (Option Bool))
  let ex : X → Prop := fun x => ∃ b, BadP F R df dr b ∧ en b = x
  let sh : X → Nat → Nat → Sh := fun x => if h : ex x then ub h.choose else fun _ _ => .e
  let base : List X := (Ow (ce F R df dr) F R).flatMap fun o => Pw.map fun P => (o, P)
  let L : List (X × List Piece) := base.flatMap fun x => (if ex x then pi ((ofl (sh x) F R df dr).map fun _ => Lt) else []).map fun τ => (x, τ)
  let Q : X × List Piece → Bool := fun y =>
    okL (pst (sh y.1) 8).a (pst (sh y.1) 8).b (pst (sh y.1) 8).f (noCls (ofl (sh y.1) F R df dr)) y.2
  have hshp : ∀ b, BadP F R df dr b → Shp (ub b) F R df dr := fun b hb => shp_board hb.1 hb.2.1
  have hsh : ∀ x, ex x → ∃ b, BadP F R df dr b ∧ en b = x ∧ sh x = ub b := fun x h =>
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2, dite_eq_left_of_eq_true (eq_true h)⟩
  have heq : ∀ b, BadP F R df dr b → ∀ f < 8, ∀ r < 8, sh (en b) f r = ub b f r := by
    intro b hb f hf r hr
    obtain ⟨b', h1, h2, h3⟩ := hsh (en b) ⟨b, hb, rfl⟩
    rw [h3]
    exact ub_inj (hshp b' h1) (hshp b hb) (congrArg Prod.fst h2) (congrArg Prod.snd h2) f hf r hr
  have hkM : ∀ b, BadP F R df dr b → ub b F R ≠ .m ∧ ub b df dr ≠ .m := by
    intro b hb
    exact ⟨by unfold ub; rw [hb.2.1.wk]; simp [shOf], by unfold ub; rw [hb.2.1.bk]; simp [shOf]⟩
  have h1 : CardLE (BadP F R df dr) (S L fun y => if Q y = true then 1 else 0) := by
    refine CardLE.of_list L (fun b => (en b, tau b)) Q ?_ ?_
    · intro x y hx hy hxy
      have e1 := congrArg Prod.fst hxy
      have e2 := congrArg Prod.snd hxy
      refine code_inj ?_ e2
      have := ub_inj (hshp x hx) (hshp y hy) (congrArg Prod.fst e1) (congrArg Prod.snd e1)
      unfold cols colOf
      apply List.map_congr_left; intro f hf
      apply List.map_congr_left; intro r hr
      exact this f (List.mem_range.1 hf) r (List.mem_range.1 hr)
    · intro b hb
      have e1 : ofl (sh (en b)) F R df dr = ofl (ub b) F R df dr := ofl_congr (heq b hb) hb.2.1.hF hb.2.1.hR
      have e2 : pst (sh (en b)) 8 = pst (ub b) 8 := pst_congr (heq b hb) 8 (Nat.le_refl _)
      constructor
      · simp only [L, base, List.mem_flatMap, List.mem_map]
        refine ⟨en b, ⟨encO F R (ub b), encO_mem (hkM b hb).1 (hkM b hb).2, encP (ub b), encP_mem _, rfl⟩, tau b, ?_, rfl⟩
        rw [ite_eq_left (show ex (en b) from ⟨b, hb, rfl⟩), e1]
        exact tau_mem F R df dr
      · show okL _ _ _ (noCls (ofl (sh (en b)) F R df dr)) (tau b) = true
        rw [e1, e2]
        exact okL_plain (okL_board hb.1 hb.2.1)
  refine h1.mono (fun _ h => h) ?_
  simp only [L]
  rw [S_flatMap]
  simp only [base]
  rw [S_flatMap]
  apply S_mono; intro o ho
  rw [S_map]
  apply S_mono; intro P hP
  rw [S_map]
  by_cases he : ex (o, P)
  · rw [ite_eq_left he]
    obtain ⟨b, hb, h2, h3⟩ := hsh _ he
    have hk := hb.2.1
    have hbad := eO_bad (df := df) (dr := dr) hk.hF hk.hR hk.hdf hk.hdr (hkM b hb).1 (hkM b hb).2 hb.2.2
    have eo : encO F R (ub b) = o := congrArg Prod.fst h2
    have eP : encP (ub b) = P := congrArg Prod.snd h2
    rw [eo] at hbad
    have hky := S_ky (u := ub b) (fun f hf => pcs_edge (hshp b hb) hf (by omega) (.inl rfl)) (fun f hf => pcs_edge (hshp b hb) hf (by omega) (.inr rfl))
    rw [eP] at hky
    have hn := hb.1
    have ha : (pst (ub b) 8).a = num b .white .pawn := by rw [pst_a, pawn_sum b .white .w rfl]
    have hb' : (pst (ub b) 8).b = num b .black .pawn := by rw [pst_b, pawn_sum b .black .b rfl]
    have g1 := hn.inv.whitePawns
    have g2 := hn.inv.blackPawns
    have g3 := hn.kcond
    rw [men_sum hn.inv] at g3
    have g4 := pst_pairs (ub b) 8
    have g5 : (ofl (ub b) F R df dr).length = (opos (ub b)).length := by unfold ofl; rw [List.length_map]
    rw [← length_opos] at g3
    have hG : (S (pi ((ofl (sh (o, P)) F R df dr).map fun _ => Lt)) fun τ => if Q ((o, P), τ) = true then 1 else 0) =
        NN (pst (ub b) 8).a (pst (ub b) 8).b (pst (ub b) 8).f (noCls (ofl (ub b) F R df dr)) := by
      unfold NN
      have : (noCls (ofl (ub b) F R df dr)).map (fun _ => Lt) = (ofl (sh (o, P)) F R df dr).map fun _ => Lt := by
        unfold noCls; rw [List.map_map, h3]; rfl
      rw [this]
      simp only [Q, h3]
    rw [hG]
    refine Nat.le_trans (hN (ofl (ub b) F R df dr) _ _ _ (by rw [g5]; omega) (by omega) (by omega) g4.1 g4.2) ?_
    unfold Psi
    rw [ite_eq_left (by rw [hbad.1]; exact hbad.2), hbad.1, hky, g5]
    unfold Gk
    rw [show ((pst (ub b) 8).a + 49 * (pst (ub b) 8).b + 2401 * (pst (ub b) 8).f) % 49 = (pst (ub b) 8).a by omega,
      show ((pst (ub b) 8).a + 49 * (pst (ub b) 8).b + 2401 * (pst (ub b) 8).f) / 49 % 49 = (pst (ub b) 8).b by omega,
      show ((pst (ub b) 8).a + 49 * (pst (ub b) 8).b + 2401 * (pst (ub b) 8).f) / 2401 = (pst (ub b) 8).f by omega,
      ite_eq_left (by omega)]
    exact Nat.le_refl _
  · rw [ite_eq_right he]; exact Nat.zero_le _

/-- The kings do not stand next to each other. -/
theorem not_beside {b : Board} (h : Nrm b) {F R df dr : Nat} (hk : Kg b F R df dr) : ¬(absd F df ≤ 1 ∧ absd R dr ≤ 1) := by
  rintro ⟨h1, h2⟩
  by_cases he : F = df ∧ R = dr
  · have := hk.wk; rw [he.1, he.2, hk.bk] at this; cases this
  · have hd : ((df : Int) - F, (dr : Int) - R) ∈ kingDirs := by
      unfold absd at h1 h2
      have a1 : (df : Int) - F = -1 ∨ (df : Int) - F = 0 ∨ (df : Int) - F = 1 := by omega
      have a2 : (dr : Int) - R = -1 ∨ (dr : Int) - R = 0 ∨ (dr : Int) - R = 1 := by omega
      have a3 : ¬((df : Int) - F = 0 ∧ (dr : Int) - R = 0) := by omega
      revert a1 a2 a3
      generalize (df : Int) - F = x
      generalize (dr : Int) - R = y
      rintro (rfl | rfl | rfl) (rfl | rfl | rfl) h <;> first | exact absurd ⟨rfl, rfl⟩ h | decide
    have := attacked_of (b := b) (c := .black) hk.bk (k := qs F R) (.inr (.inl ⟨rfl, _, hd,
      shift_qs hk.hF hk.hR hk.hdf hk.hdr (by simp only; omega) (by simp only; omega)⟩))
    rw [not_attacked h.safe hk.wk] at this; cases this

end Chess.R5
