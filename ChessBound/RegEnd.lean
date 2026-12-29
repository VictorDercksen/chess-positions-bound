import ChessBound.RegH
import ChessBound.RegProg

/-!
# Classes of boards: all members occur, and their number
-/

namespace Chess.Reg
open Chess.Low

variable {P : Position → Prop} {c m : Nat}

theorem countP_disj {α : Type} {p q r : α → Bool} (h : ∀ x, r x = (p x || q x))
    (hd : ∀ x, p x = true → q x = true → False) : ∀ l : List α, l.countP r = l.countP p + l.countP q
  | [] => rfl
  | x :: l => by
    rw [List.countP_cons, List.countP_cons, List.countP_cons, countP_disj h hd l, h x]
    cases hp : p x <;> cases hq : q x
    · simp
    · simp; omega
    · simp; omega
    · exact (hd x hp hq).elim

/-- The numbers of the codes of a list decide all numbers. -/
theorem count_all (g : Nat → Bool) (l : List Nat) : ∀ V : List Nat, V.Nodup →
    l.countP (fun x => g x && V.contains x) = (V.map fun j => if g j then l.countP (· == j) else 0).sum
  | [], _ => by simp
  | a :: V, hV => by
    rw [List.nodup_cons] at hV
    rw [countP_disj (p := fun x => g x && x == a) (q := fun x => g x && V.contains x), count_all g l V hV.2,
      List.map_cons, List.sum_cons]
    · congr 1
      split
      · rename_i h
        apply List.countP_congr
        intro x _; simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun h => h.2, fun h' => ⟨by rw [h']; exact h, h'⟩⟩
      · rename_i h
        rw [List.countP_eq_zero]
        intro x _; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        rintro h1 rfl; exact h h1
    · intro x; simp only [List.contains_cons]; cases g x <;> simp
    · intro x h1 h2
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h1 h2
      exact hV.1 (h1.2 ▸ h2.2)

def V12 : List Nat := [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 19, 25]

theorem ccod_V (p : Option Piece) (s : Sq) : ccod p s ∈ V12 ∨ ccod p s = 0 ∨ ccod p s = 1 ∨ ccod p s = 7 := by
  rw [ccod_cod]
  have key : ∀ j, j < 13 → ∀ e ∈ [true, false], (let y := j + if (j == 3 || j == 9) && !e then 16 else 0
      V12.contains y || y == 0 || y == 1 || y == 7) = true := by decide
  have := key _ (cod_lt p) (dk s) (by cases dk s <;> simp)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at this
  rcases this with ((h | h) | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem cg_eq_of {b : Board} {l : List Nat} (hl : (l.all fun x => V12.contains x || x == 0 || x == 1 || x == 7) = true)
    (h : ∀ j, j ∈ V12 → cg b (fun x => x == j) allSq = l.countP (· == j)) (g : Nat → Bool) (h0 : g 0 = false)
    (h1 : g 1 = false) (h7 : g 7 = false) : cg b g allSq = l.countP g := by
  have e1 : cg b g allSq = (allSq.map fun s => ccod (b s) s).countP fun x => g x && V12.contains x := by
    rw [List.countP_map]
    apply List.countP_congr
    intro s _
    simp only [Function.comp, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro hg
      refine ⟨hg, ?_⟩
      rcases ccod_V (b s) s with h | h | h | h
      · exact h
      · rw [h, h0] at hg; cases hg
      · rw [h, h1] at hg; cases hg
      · rw [h, h7] at hg; cases hg
    · exact fun h => h.1
  have e2 : l.countP g = l.countP fun x => g x && V12.contains x := by
    apply List.countP_congr
    intro x hx
    have := List.all_eq_true.mp hl x hx
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rw [Bool.and_eq_true]
    constructor
    · intro hg
      refine ⟨hg, ?_⟩
      rcases this with ((h | h) | h) | h
      · exact h
      · rw [h, h0] at hg; cases hg
      · rw [h, h1] at hg; cases hg
      · rw [h, h7] at hg; cases hg
    · exact fun h => h.1
  rw [e1, e2, count_all g _ V12 (by decide), count_all g _ V12 (by decide)]
  congr 1
  apply List.map_congr_left
  intro j hj
  have := h j hj
  rw [List.countP_map]
  simp only [cg] at this
  simp only [Function.comp_def, this]

/-- Kinds for the pawns: `cs` colours of the last squares, `D`, `L` bishops, `q` queens, `r` rooks. -/
def asg : List Bool → Nat → Nat → Nat → Nat → List Kind
  | [], _, _, _, _ => []
  | true :: cs, D + 1, L, q, r => .bishop :: asg cs D L q r
  | false :: cs, D, L + 1, q, r => .bishop :: asg cs D L q r
  | _ :: cs, D, L, q + 1, r => .queen :: asg cs D L q r
  | _ :: cs, D, L, 0, r + 1 => .rook :: asg cs D L 0 r
  | _ :: cs, D, L, 0, 0 => .knight :: asg cs D L 0 0

/-- For all numbers of men of one side there are kinds of its new men. `k`: number of the pawn
of the side, `b`: men of the side before the promotions, `N`: men at the end. -/
def asOK (ps : List Pro) (base : List Nat) (cs : List Bool) (col : Nat) (prs : List Nat) (N : Nat)
    (q0 r0 n0 : Nat) : Bool :=
  prs.all fun D => prs.all fun L => (List.range (N + 1)).all fun q => (List.range (N + 1)).all fun r =>
    let n := N - (D + L + q + r)
    !(Nat.ble (D + L + q + r) N && Nat.ble q0 q && Nat.ble r0 r && Nat.ble n0 n) ||
      (let ks := asg cs (D - base.countP (· == col + 2)) (L - base.countP (· == col + 18))
          (q - base.countP (· == col + 4)) (r - base.countP (· == col + 3))
       let l := newC ps ks
       ks.length == ps.length && ks.all okK &&
       (base.countP (· == col + 1) + l.countP (· == col + 1) == n) &&
       (base.countP (· == col + 2) + l.countP (· == col + 2) == D) &&
       (base.countP (· == col + 18) + l.countP (· == col + 18) == L) &&
       (base.countP (· == col + 3) + l.countP (· == col + 3) == r) &&
       (base.countP (· == col + 4) + l.countP (· == col + 4) == q) &&
       l.all fun x => [col + 1, col + 2, col + 3, col + 4, col + 18].contains x)

/-! ## Classes -/

/-- A class of boards: a frame, the numbers, and the squares of the two windows. -/
structure Cls where
  f : Frame
  pm : Pm
  W : List Sq

/-- A queen or rook stands on `a` with `a'` empty, or on `d` with `d'` empty. -/
def TpP (co : Color) (a a' d d' : Sq) (b : Board) : Prop :=
  ∃ e : Bool, ∃ k : Kind, (k = .rook ∨ k = .queen) ∧ b (if e then d else a) = some ⟨co, k⟩ ∧
    b (if e then d' else a') = none

/-- The numbers of men, bishops and kinds, and the men in the windows. -/
def FinW (p : Pm) (W : List Sq) (b : Board) : Prop :=
  (cg b (fun j => j == 3) allSq, cg b (fun j => j == 9) allSq) ∈ p.prs ∧
  (cg b (fun j => j == 19) allSq, cg b (fun j => j == 25) allSq) ∈ p.prs ∧
  cg b gWn allSq = p.NW ∧ cg b gBn allSq = p.NB ∧ Kd p.d b ∧ men b W ≤ p.U

/-- The members of the class. -/
def Cls.In (C : Cls) (b : Board) : Prop :=
  Mem C.f.G.A0 b ∧ TpP .white C.f.w1 C.f.w1' C.f.w2 C.f.w2' b ∧ TpP .black C.f.b1 C.f.b1' C.f.b2 C.f.b2' b ∧
    FinW C.pm C.W b

structure Cls.Ok (C : Cls) (c m : Nat) (o1 o2 : Nat) : Prop where
  prm : (C.pm.prs.all fun p => Nat.ble (p.1 + p.2) m && Nat.ble 1 p.1 && Nat.ble 1 p.2) = true
  num : C.pm.NW + C.pm.NB + 2 + 17 ≤ (reg C.f.G.ns).length + c
  win : o1 ∈ wins C.f.G.ns ∧ o2 ∈ wins C.f.G.ns ∧ (cells o1 ++ cells o2).Perm C.W ∧ C.pm.U ≤ 2 * c + 1
  kin : (allSq.all fun s => s == C.f.wk || s == C.f.bk || Nat.beq (Nat.land (C.f.G.A0 s) 4290) 0) = true
  kne : C.f.wk ≠ C.f.bk
  mat : 4 ≤ C.pm.d.tw ∧ 2 ≤ C.pm.d.rw ∧ 4 ≤ C.pm.d.tb ∧ 2 ≤ C.pm.d.rb

/-! ## Openings -/

/-- An opening for a frame: a position of a short game and a program. -/
structure Opg (P : Position → Prop) (f : Frame) (c : Nat) (ps : List Pro) (codes : List Nat) (T0 : Tm) (b0 : Board)
    (N0 N9 : Nat) (i j : Bool) : Prop where
  ok0 : T0.ok = true
  kn : Kn P T0 N0 b0
  codes : (allSq.map fun s => ccod (put T0 b0 false false s) s) = codes
  rel : Rel P T0 N0 (f.tm i .rook j .rook) N9 ps
  mask : (allSq.all fun s => (Nat.beq (Nat.land (fldN N9 s.val) (f.G.A0 s)) (fldN N9 s.val)) ||
    (f.tm i .rook j .rook).sq s) = true
  tmask : ((f.G.A0 (f.tm i .rook j .rook).a).testBit 4 && (f.G.A0 (f.tm i .rook j .rook).c).testBit 10 &&
    (f.G.A0 (f.tm i .rook j .rook).a').testBit 0 && (f.G.A0 (f.tm i .rook j .rook).c').testBit 0) = true
  nop : (allSq.all fun s => !(f.G.A0 s).testBit 1 && !(f.G.A0 s).testBit 7) = true
  sp : ((wins f.G.ns).any fun o => decide (cntN N9 o ≤ c) &&
    (cells o).all fun s => !(f.tm i .rook j .rook).sq s) = true

/-- All boards of the family with the men of the opening occur. -/
theorem Opg.reach {f : Frame} {t : Tabs} (S : Setting f.G c m) (hP : QC P) (hf : f.Ok t)
    {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opg P f c ps codes T0 b0 N0 N9 i j) {i' j' : Bool} {kw kb : Kind}
    (hkw : kw = .rook ∨ kw = .queen) (hkb : kb = .rook ∨ kb = .queen) {F : Board}
    (h : Adm f.G c m (f.tm i' kw j' kb) F) (hM : Mat f F) {ks : List Kind}
    (hl : ks.length = ps.length) (hk : ∀ k, k ∈ ks → okK k = true)
    (hc : ∀ g : Nat → Bool, g 0 = false → g 1 = false → g 7 = false →
      cg F g allSq = codes.countP g + (newC ps ks).countP g) : RP P F := by
  have hT := hf.ckT i .rook (.inl rfl) j .rook (.inl rfl)
  simp only [Frame.ckT, Bool.and_eq_true] at hT
  have hT := hT.1.1.1.1.1
  have E := tm_env S hP hT
  have hne := (Tm.facts E.hT).1.2.2.1
  obtain ⟨-, b9, h9, c9⟩ := O.rel b0 O.ok0 O.kn ks hl hk
  have hh := Has.put h9.free E.hT
  have hst := strip_put h9.free hne
  generalize hF9 : put (f.tm i .rook j .rook) b9 false false = F9 at hh hst c9
  have hoff : ∀ s, (f.tm i .rook j .rook).sq s = false → F9 s = b9 s := by
    intro s hs; rw [← strip_not (F := F9) hs, hst]
  have hmem : Mem f.G.A0 F9 := by
    intro s
    cases hs : (f.tm i .rook j .rook).sq s with
    | true =>
      have := O.tmask
      simp only [Bool.and_eq_true] at this
      simp only [Tm.sq, Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with ((hs | hs) | hs) | hs <;> rw [hs]
      · rw [hh.a]; exact this.1.1.1
      · rw [hh.a']; exact this.1.2
      · rw [hh.c]; exact this.1.1.2
      · rw [hh.c']; exact this.2
    | false =>
      have h1 := List.all_eq_true.mp O.mask s (mem_all s)
      rw [hs, Bool.or_false] at h1
      have h1 : fldN N9 s.val &&& f.G.A0 s = fldN N9 s.val := Nat.eq_of_beq_eq_true h1
      rw [hoff s hs]
      have h2 := h9.mem s
      have h2 : (fldN N9 s.val).testBit (cod (b9 s)) = true := h2
      rw [← h1, Nat.testBit_and, Bool.and_eq_true] at h2
      exact h2.2
  have htot : Tot F F9 := by
    refine tot_of (nop_of h.mem O.nop) (nop_of hmem O.nop) fun g h0 h1 h7 => ?_
    have e4 : cg (put T0 b0 false false) g allSq = codes.countP g := by
      rw [← O.codes, List.countP_map]; rfl
    rw [hc g h0 h1 h7, ← e4]
    exact c9 g h0 h1 h7
  have hsp : ∃ o, o ∈ wins f.G.ns ∧ men F9 (cells o) ≤ c := by
    have := O.sp
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at this
    obtain ⟨o, ho, h1, h2⟩ := this
    refine ⟨o, ho, ?_⟩
    have e : men F9 (cells o) = men b9 (cells o) := by
      rw [men_cg, men_cg]; exact cg_congr fun s hs => hoff s (h2 s hs)
    have := cntN_men h9.mem o
    omega
  have hA9 := h.of_tot htot hmem hh hsp
  have hr : RP P F9 := (RP_iff hP E.hT hh (by rw [hst]; exact h9.ks) (by rw [hst]; exact h9.free)).mpr
    (by rw [hst]; exact h9.r)
  exact (family S hP hf hkw hkb (.inl rfl) (.inl rfl) h hA9 hM htot).mpr hr

def pW (ps : List Pro) : List Pro := ps.filter fun p => p.c == .white
def pB (ps : List Pro) : List Pro := ps.filter fun p => p.c == .black

/-- Kinds for the promotions of each side give kinds for all promotions. -/
theorem merge : ∀ (ps : List Pro) (kW kB : List Kind), kW.length = (pW ps).length → kB.length = (pB ps).length →
    (∀ k, k ∈ kW → okK k = true) → (∀ k, k ∈ kB → okK k = true) →
    ∃ ks : List Kind, ks.length = ps.length ∧ (∀ k, k ∈ ks → okK k = true) ∧
      ∀ g, (newC ps ks).countP g = (newC (pW ps) kW).countP g + (newC (pB ps) kB).countP g
  | [], kW, kB, _, _, _, _ => ⟨[], rfl, by simp, fun g => by simp [newC, pW, pB]⟩
  | p :: ps, kW, kB, h1, h2, h3, h4 => by
    cases hc : p.c with
    | white =>
      have e1 : pW (p :: ps) = p :: pW ps := by simp [pW, hc]
      have e2 : pB (p :: ps) = pB ps := by simp [pB, hc]
      rw [e1] at h1; rw [e2] at h2
      match kW, h1 with
      | k :: kW, h1 =>
        obtain ⟨ks, a1, a2, a3⟩ := merge ps kW kB (by simpa using h1) h2 (fun k h => h3 k (by simp [h])) h4
        refine ⟨k :: ks, by simp [a1], fun k' hk => ?_, fun g => ?_⟩
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact h3 _ (by simp)
          · exact a2 _ hk
        · rw [e1, e2]
          have := a3 g
          simp only [newC, List.zipWith_cons_cons, List.countP_cons] at this ⊢
          omega
    | black =>
      have e1 : pW (p :: ps) = pW ps := by simp [pW, hc]
      have e2 : pB (p :: ps) = p :: pB ps := by simp [pB, hc]
      rw [e1] at h1; rw [e2] at h2
      match kB, h2 with
      | k :: kB, h2 =>
        obtain ⟨ks, a1, a2, a3⟩ := merge ps kW kB h1 (by simpa using h2) h3 (fun k h => h4 k (by simp [h]))
        refine ⟨k :: ks, by simp [a1], fun k' hk => ?_, fun g => ?_⟩
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact h4 _ (by simp)
          · exact a2 _ hk
        · rw [e1, e2]
          have := a3 g
          simp only [newC, List.zipWith_cons_cons, List.countP_cons] at this ⊢
          omega

/-- There are kinds for the promotions for all numbers of men. -/
structure Asg (p : Pm) (ps : List Pro) (codes : List Nat) : Prop where
  asw : ∃ cs, asOK (pW ps) codes cs 1 (p.prs.map (·.1)) p.NW p.d.qw p.d.rw p.d.nw = true
  asb : ∃ cs, asOK (pB ps) codes cs 7 (p.prs.map (·.2)) p.NB p.d.qb p.d.rb p.d.nb = true
  cod : (codes.all fun x => V12.contains x || x == 0 || x == 1 || x == 7) = true
  cok : codes.countP (· == 6) = 1 ∧ codes.countP (· == 12) = 1

theorem king_one {A : Abs} {b : Board} (h : Mem A b) {k : Sq} {p : Piece} {x : Nat}
    (hk : A k = 2 ^ cod (some p)) (hp : isB (some p) = false) (hx : cod (some p) = x)
    (ho : ∀ s, s ≠ k → (A s).testBit x = false) : cg b (fun j => j == x) allSq = 1 := by
  have e : cg b (fun j => j == x) allSq = allSq.countP fun s => s == k := by
    apply List.countP_congr
    intro s _
    simp only [beq_iff_eq]
    constructor
    · intro h1
      apply Classical.byContradiction
      intro h2
      have h3 := ho s h2
      have h4 : b s = some p := ccod_eq (t := s) (h1.trans (by simp [ccod, hp, hx]))
      have := h s
      rw [h4, hx, h3] at this; cases this
    · rintro rfl
      rw [mask_eq h hk]; simp [ccod, hp, hx]
  rw [e]
  have : ∀ k ∈ allSq, allSq.countP (fun s => s == k) = 1 := by decide +kernel
  exact this k (mem_all k)

theorem cg_add {b : Board} {g g1 g2 : Nat → Bool} (h : ∀ x, g x = (g1 x || g2 x))
    (hd : ∀ x, g1 x = true → g2 x = true → False) : cg b g allSq = cg b g1 allSq + cg b g2 allSq :=
  countP_disj (fun s => h _) (fun s => hd _) allSq

/-- The members of the class occur. -/
theorem Cls.reach {C : Cls} {o1 o2 : Nat} (hF : C.Ok c m o1 o2) {t : Tabs} (S : Setting C.f.G c m) (hP : QC P)
    (hf : C.f.Ok t) {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opg P C.f c ps codes T0 b0 N0 N9 i j) (hA : Asg C.pm ps codes) {b : Board} (hin : C.In b) : RP P b := by
  obtain ⟨hm, hw, hb, p1, p2, w1, w2, hk, hu⟩ := hin
  obtain ⟨i', kw, hkw, a1, a2⟩ := hw
  obtain ⟨j', kb, hkb, a3, a4⟩ := hb
  have hH : Has (C.f.tm i' kw j' kb) b := ⟨a1, a3, a2, a4⟩
  -- bishops
  have prm := List.all_eq_true.mp hF.prm
  have q1 := prm _ p1
  have q2 := prm _ p2
  simp only [Bool.and_eq_true, Nat.ble_eq] at q1 q2
  have hbis : ∀ e, bis b e allSq ≤ m := by
    intro e
    rw [bis_cg]
    cases e
    · rw [cg_add (g1 := fun x => x == 19) (g2 := fun x => x == 25) (fun x => by simp [gBis])
        (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
      exact q2.1.1
    · rw [cg_add (g1 := fun x => x == 3) (g2 := fun x => x == 9) (fun x => by simp [gBis])
        (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
      exact q1.1.1
  -- kings
  have hck := hf.ck
  simp only [Frame.ck, Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, kw1⟩, kb1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hck
  have kin := List.all_eq_true.mp hF.kin
  have noK : ∀ s, s ≠ C.f.wk → s ≠ C.f.bk → ∀ x ∈ [1, 6, 7, 12], (C.f.G.A0 s).testBit x = false := by
    intro s h1 h2 x hx
    have := kin s (mem_all s)
    simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, false_or] at this
    have h3 : C.f.G.A0 s &&& 4290 = 0 := Nat.eq_of_beq_eq_true this
    have h4 := congrArg (fun n => n.testBit x) h3
    have h5 : ∀ x ∈ [1, 6, 7, 12], (4290 : Nat).testBit x = true := by decide
    simpa [Nat.testBit_and, h5 x hx] using h4
  have n6 : cg b (fun x => x == 6) allSq = 1 := by
    refine king_one hm (k := C.f.wk) (p := ⟨.white, .king⟩) kw1 rfl rfl fun s hs => ?_
    by_cases h : s = C.f.bk
    · rw [h, kb1]; decide
    · exact noK s hs h 6 (by simp)
  have n12 : cg b (fun x => x == 12) allSq = 1 := by
    refine king_one hm (k := C.f.bk) (p := ⟨.black, .king⟩) kb1 rfl rfl fun s hs => ?_
    by_cases h : s = C.f.wk
    · rw [h, kw1]; decide
    · exact noK s h hs 12 (by simp)
  -- no pawns
  have hnp : ∀ s, ccod (b s) s ≠ 1 ∧ ccod (b s) s ≠ 7 := by
    refine nop_of hm ?_
    rw [List.all_eq_true]
    intro s _
    by_cases h1 : s = C.f.wk
    · rw [h1, kw1]; decide
    · by_cases h2 : s = C.f.bk
      · rw [h2, kb1]; decide
      · rw [noK s h1 h2 1 (by simp), noK s h1 h2 7 (by simp)]; rfl
  have hmen : men b allSq = C.pm.NW + C.pm.NB + 2 := by
    have e : men b allSq = cg b (fun x => (gWn x || gBn x) || (x == 6 || x == 12)) allSq := by
      rw [men_cg]
      apply List.countP_congr
      intro s _
      have h1 := hnp s
      have h2 := ccod_V (b s) s
      generalize ccod (b s) s = x at h1 h2
      have : ∀ x ∈ V12, gMan x = true ∧ ((gWn x || gBn x) || (x == 6 || x == 12)) = true := by decide
      rcases h2 with h2 | rfl | h2 | h2
      · simp [(this x h2).1, (this x h2).2]
      · decide
      · exact absurd h2 h1.1
      · exact absurd h2 h1.2
    have dis : ∀ x, gWn x = true → gBn x = true → False := by
      intro x h1 h2
      simp only [gWn, gBn, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega
    rw [e, cg_add (fun x => rfl) (fun x h1 h2 => by
      simp only [gWn, gBn, Bool.or_eq_true, beq_iff_eq] at h1 h2; omega), cg_add (fun x => rfl) dis,
      cg_add (g1 := fun x => x == 6) (g2 := fun x => x == 12) (fun x => rfl)
        (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega), w1, w2, n6, n12]
  -- a window with few men
  have hsp : ∃ o, o ∈ wins C.f.G.ns ∧ men b (cells o) ≤ c := by
    obtain ⟨h1, h2, h3, h4⟩ := hF.win
    have h5 : men b (cells o1) + men b (cells o2) = men b C.W := by
      have := h3.countP_eq fun s => (b s).isSome
      rwa [List.countP_append] at this
    by_cases h6 : men b (cells o1) ≤ c
    · exact ⟨o1, h1, h6⟩
    · exact ⟨o2, h2, by omega⟩
  have hAdm : Adm C.f.G c m (C.f.tm i' kw j' kb) b := ⟨hm, hH, hbis, by rw [hmen]; exact hF.num, hsp⟩
  have mat := hF.mat
  have hMat : Mat C.f b := by
    refine ⟨fun co => ?_, fun co => ?_, ?_, ?_⟩
    · cases co
      · show 4 ≤ cg b (fun x => x == 4 || x == 5) allSq
        rw [cg_add (g1 := fun x => x == 4) (g2 := fun x => x == 5) (fun x => rfl)
          (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
        have h1 := hk.tw; have h2 := mat.1; omega
      · show 4 ≤ cg b (fun x => x == 10 || x == 11) allSq
        rw [cg_add (g1 := fun x => x == 10) (g2 := fun x => x == 11) (fun x => rfl)
          (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
        have h1 := hk.tb; have h2 := mat.2.2.1; omega
    · cases co
      · exact Nat.le_trans mat.2.1 hk.rw
      · exact Nat.le_trans mat.2.2.2 hk.rb
    · cases dk C.f.wd
      · exact q2.1.2
      · exact q1.1.2
    · cases dk C.f.bd
      · exact q2.2
      · exact q1.2
  -- the kinds of the new men
  have side : ∀ (ps : List Pro) (col : Nat) (prs : List Nat) (N q0 r0 n0 D L q r n : Nat),
      (∃ cs, asOK ps codes cs col prs N q0 r0 n0 = true) → D ∈ prs → L ∈ prs → D + L + q + r + n = N →
      q0 ≤ q → r0 ≤ r → n0 ≤ n → ∃ ks : List Kind, ks.length = ps.length ∧ (∀ k, k ∈ ks → okK k = true) ∧
        codes.countP (· == col + 1) + (newC ps ks).countP (· == col + 1) = n ∧
        codes.countP (· == col + 2) + (newC ps ks).countP (· == col + 2) = D ∧
        codes.countP (· == col + 18) + (newC ps ks).countP (· == col + 18) = L ∧
        codes.countP (· == col + 3) + (newC ps ks).countP (· == col + 3) = r ∧
        codes.countP (· == col + 4) + (newC ps ks).countP (· == col + 4) = q ∧
        ∀ x, x ∈ newC ps ks → x ∈ [col + 1, col + 2, col + 3, col + 4, col + 18] := by
    rintro ps col prs N q0 r0 n0 D L q r n ⟨cs, h⟩ hD hL hs h1 h2 h3
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h D hD) L hL) q
      (List.mem_range.mpr (by omega))) r (List.mem_range.mpr (by omega))
    have hn : N - (D + L + q + r) = n := by omega
    simp only [hn, Nat.ble_eq.mpr (show D + L + q + r ≤ N by omega), Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2,
      Nat.ble_eq.mpr h3, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at h4
    obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := h4
    exact ⟨_, k1, k2, k3, k4, k5, k6, k7, fun x hx => by simpa using k8 x hx⟩
  have sumW : cg b (fun x => x == 3) allSq + cg b (fun x => x == 19) allSq + cg b (fun x => x == 5) allSq +
      cg b (fun x => x == 4) allSq + cg b (fun x => x == 2) allSq = C.pm.NW := by
    rw [← w1, cg_add (g := gWn) (g1 := fun x => ((x == 3 || x == 19) || x == 5) || x == 4) (g2 := fun x => x == 2)
      (fun x => by simp only [gWn]; cases x == 2 <;> cases x == 3 <;> cases x == 4 <;> cases x == 5 <;> cases x == 19 <;> rfl)
      (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
  have sumB : cg b (fun x => x == 9) allSq + cg b (fun x => x == 25) allSq + cg b (fun x => x == 11) allSq +
      cg b (fun x => x == 10) allSq + cg b (fun x => x == 8) allSq = C.pm.NB := by
    rw [← w2, cg_add (g := gBn) (g1 := fun x => ((x == 9 || x == 25) || x == 11) || x == 10) (g2 := fun x => x == 8)
      (fun x => by simp only [gBn]; cases x == 8 <;> cases x == 9 <;> cases x == 10 <;> cases x == 11 <;> cases x == 25 <;> rfl)
      (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
  obtain ⟨kW, l1, l2, l3, l4, l5, l6, l7, l8⟩ := side (pW ps) 1 _ _ _ _ _ _ _ _ _ _ hA.asw
    (List.mem_map.mpr ⟨_, p1, rfl⟩) (List.mem_map.mpr ⟨_, p2, rfl⟩) sumW hk.qw hk.rw hk.nw
  obtain ⟨kB, r1, r2, r3, r4, r5, r6, r7, r8⟩ := side (pB ps) 7 _ _ _ _ _ _ _ _ _ _ hA.asb
    (List.mem_map.mpr ⟨_, p1, rfl⟩) (List.mem_map.mpr ⟨_, p2, rfl⟩) sumB hk.qb hk.rb hk.nb
  obtain ⟨ks, u1, u2, u3⟩ := merge ps kW kB l1 r1 l2 r2
  refine O.reach S hP hf hkw hkb hAdm hMat u1 u2 ?_
  · intro g h0 h1 h7
    rw [u3 g, ← List.countP_append, ← List.countP_append]
    refine cg_eq_of ?_ ?_ g h0 h1 h7
    · rw [List.all_append, hA.cod, List.all_append, Bool.true_and, Bool.and_eq_true]
      constructor
      · rw [List.all_eq_true]; intro x hx
        have h := l8 x hx
        have : ∀ x ∈ [1 + 1, 1 + 2, 1 + 3, 1 + 4, 1 + 18], (V12.contains x || x == 0 || x == 1 || x == 7) = true := by decide
        exact this x h
      · rw [List.all_eq_true]; intro x hx
        have h := r8 x hx
        have : ∀ x ∈ [7 + 1, 7 + 2, 7 + 3, 7 + 4, 7 + 18], (V12.contains x || x == 0 || x == 1 || x == 7) = true := by decide
        exact this x h
    · have zw : ∀ j, j ∉ [2, 3, 4, 5, 19] → (newC (pW ps) kW).countP (· == j) = 0 := by
        intro j hj; rw [List.countP_eq_zero]
        intro x hx h; exact hj (by rw [← beq_iff_eq.mp h]; exact l8 x hx)
      have zb : ∀ j, j ∉ [8, 9, 10, 11, 25] → (newC (pB ps) kB).countP (· == j) = 0 := by
        intro j hj; rw [List.countP_eq_zero]
        intro x hx h; exact hj (by rw [← beq_iff_eq.mp h]; exact r8 x hx)
      intro j hj
      rw [List.countP_append, List.countP_append]
      simp only [V12, List.mem_cons, List.not_mem_nil, or_false] at hj
      simp only [Nat.reduceAdd] at l3 l4 l5 l6 l7 r3 r4 r5 r6 r7
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [zb 2 (by decide), ← l3]; omega
      · rw [zb 3 (by decide), ← l4]; omega
      · rw [zb 4 (by decide), ← l6]; omega
      · rw [zb 5 (by decide), ← l7]; omega
      · rw [zw 6 (by decide), zb 6 (by decide), hA.cok.1, n6]
      · rw [zw 8 (by decide), ← r3]; omega
      · rw [zw 9 (by decide), ← r4]; omega
      · rw [zw 10 (by decide), ← r6]; omega
      · rw [zw 11 (by decide), ← r7]; omega
      · rw [zw 12 (by decide), zb 12 (by decide), hA.cok.2, n12]
      · rw [zb 19 (by decide), ← l5]; omega
      · rw [zw 25 (by decide), ← r5]; omega

/-- Kings and the number of white men: different families have different values. -/
def Tag (wk bk : Sq) (n : Nat) (b : Board) : Prop :=
  (∀ s, b s = some ⟨.white, .king⟩ ↔ s = wk) ∧ (∀ s, b s = some ⟨.black, .king⟩ ↔ s = bk) ∧ cg b gWn allSq = n

theorem ble_le (n k : Nat) (h : Nat.ble n k = true) : n ≤ k := Nat.ble_eq.mp h

/-- One of the two squares beside a king has a rook or queen, and the square behind is empty. -/
def tpB (x : Nat) (w1 w1' w2 w2' : Sq) (it : List Opt) : Bool :=
  it.all fun o => (o.contains (w1, x) && o.contains (w1', 1)) || (o.contains (w2, x) && o.contains (w2', 1))

theorem tp_of {its : List (List Sq × List Opt)} {b : Board} (hfit : ∀ it, it ∈ its → ∃ o, o ∈ it.2 ∧ FitO b o) :
    ∀ (co : Color) (x : Nat), x = mO co → ∀ a a' d d' : Sq,
      (∃ it, it ∈ its ∧ tpB x a a' d d' it.2 = true) → TpP co a a' d d' b := by
  rintro co x hx a a' d d' ⟨it, hit, ht⟩
  obtain ⟨o, ho, hfo⟩ := hfit it hit
  have := List.all_eq_true.mp ht o ho
  have key : ∀ a a' : Sq, (o.contains (a, x) && o.contains (a', 1)) = true →
      ∃ k : Kind, (k = .rook ∨ k = .queen) ∧ b a = some ⟨co, k⟩ ∧ b a' = none := by
    intro a a' h
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    have h1 := hfo _ h.1
    have h2 := hfo _ h.2
    simp only [hx] at h1 h2
    have h3 : b a' = none := by
      have : cod (b a') = 0 := by
        cases h4 : cod (b a') with
        | zero => rfl
        | succ n => rw [h4, Nat.testBit_succ] at h2; simp at h2
      exact cod_inj (this.trans rfl)
    cases hp : b a with
    | none => rw [hp] at h1; cases co <;> cases h1
    | some p =>
      obtain ⟨c', k⟩ := p
      rw [hp] at h1
      refine ⟨k, ?_, ?_, h3⟩
      · cases co <;> cases c' <;> cases k <;> first | exact .inl rfl | exact .inr rfl | (exfalso; revert h1; decide)
      · cases co <;> cases c' <;> cases k <;> first | rfl | (exfalso; revert h1; decide)
  rw [Bool.or_eq_true] at this
  rcases this with h | h
  · obtain ⟨k, h1, h2, h3⟩ := key a a' h; exact ⟨false, k, h1, h2, h3⟩
  · obtain ⟨k, h1, h2, h3⟩ := key d d' h; exact ⟨true, k, h1, h2, h3⟩

/-- The data for the count. -/
structure Cls.Cnt (C : Cls) (its : List (List Sq × List Opt)) (g : Gs) : Prop where
  iok : itsOK C.f.G.A0 [] its = true
  t1 : ∃ it, it ∈ its ∧ tpB 48 C.f.w1 C.f.w1' C.f.w2 C.f.w2' it.2 = true
  t2 : ∃ it, it ∈ its ∧ tpB 3072 C.f.b1 C.f.b1' C.f.b2 C.f.b2' it.2 = true
  a99 : (allSq.all fun s => Nat.beq (cls (C.f.G.A0 s) (dk s)) 99) = true
  gs : g.Ok C.f.G.A0 (allD [] its)
  prn : C.pm.prs.Nodup
  W : C.W = g.a ++ g.b

/-- **The size of a class.** -/
theorem Cls.size {C : Cls} {its : List (List Sq × List Opt)} {g : Gs} (hF : C.Cnt its g) {n : Nat}
    (hn : n ≤ Vs (Hh C.pm) (its.map (·.2)) 0) : Mny C.In n := by
  have h99 : ∀ s, cls (C.f.G.A0 s) (dk s) = 99 := fun s =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp hF.a99 s (mem_all s))
  have hS0 : Sn C.f.G.A0 = 0 := by
    have : ∀ k, k < 12 → Nc C.f.G.A0 k = 0 := by
      intro k hk
      rw [Nc, List.countP_eq_zero]
      intro s _; rw [h99 s]; simp; omega
    have e : Sn C.f.G.A0 = sumR 12 fun _ => 0 := sumR_congr fun k hk => by rw [this k hk, Nat.zero_mul]
    rw [e]; rfl
  have I0 : InvS C.f.G.A0 [] C.f.G.A0 0 := ⟨fun _ _ => rfl, by simp, fun _ _ h => h, hS0.symm⟩
  have := specials (Q := FinH C.pm g) h99 its [] C.f.G.A0 0 hF.iok I0
    fun c st hI => stage1 hI hF.gs C.pm hF.prn
  refine this.mono hn ?_
  rintro b ⟨⟨h1, h2⟩, h3⟩
  refine ⟨h1, tp_of h3 .white 48 (by decide) _ _ _ _ hF.t1, tp_of h3 .black 3072 (by decide) _ _ _ _ hF.t2, ?_⟩
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h2
  refine ⟨q1, q2, q3, q4, q5, ?_⟩
  rw [hF.W, men, List.countP_append]; exact q6

/-- The kings of a member. -/
theorem Cls.tag {C : Cls} {o1 o2 : Nat} (hF : C.Ok c m o1 o2) {t : Tabs} (hf : C.f.Ok t) {b : Board}
    (h : C.In b) : Tag C.f.wk C.f.bk C.pm.NW b := by
  have hck := hf.ck
  simp only [Frame.ck, Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, kw1⟩, kb1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hck
  have kin := List.all_eq_true.mp hF.kin
  have noK : ∀ s, s ≠ C.f.wk → s ≠ C.f.bk → ∀ x ∈ [6, 12], (C.f.G.A0 s).testBit x = false := by
    intro s h1 h2 x hx
    have := kin s (mem_all s)
    simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, false_or] at this
    have h3 : C.f.G.A0 s &&& 4290 = 0 := Nat.eq_of_beq_eq_true this
    have h4 := congrArg (fun n => n.testBit x) h3
    have h5 : ∀ x ∈ [6, 12], (4290 : Nat).testBit x = true := by decide
    simpa [Nat.testBit_and, h5 x hx] using h4
  have e1 := mask_eq (p := ⟨.white, .king⟩) h.1 kw1
  have e2 := mask_eq (p := ⟨.black, .king⟩) h.1 kb1
  refine ⟨fun s => ⟨fun hs => ?_, fun hs => by rw [hs]; exact e1⟩,
    fun s => ⟨fun hs => ?_, fun hs => by rw [hs]; exact e2⟩, h.2.2.2.2.2.1⟩
  · apply Classical.byContradiction
    intro h1
    by_cases h2 : s = C.f.bk
    · rw [h2, e2] at hs; cases hs
    · have := h.1 s
      rw [hs, show cod (some ⟨.white, .king⟩) = 6 from rfl, noK s h1 h2 6 (by simp)] at this; cases this
  · apply Classical.byContradiction
    intro h1
    by_cases h2 : s = C.f.wk
    · rw [h2, e1] at hs; cases hs
    · have := h.1 s
      rw [hs, show cod (some ⟨.black, .king⟩) = 12 from rfl, noK s h2 h1 12 (by simp)] at this; cases this

/-- **The occurring boards of a class.** -/
theorem Cls.fin {C : Cls} {o1 o2 : Nat} (hF : C.Ok c m o1 o2) {t : Tabs} (S : Setting C.f.G c m) (hP : QC P)
    (hf : C.f.Ok t) {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opg P C.f c ps codes T0 b0 N0 N9 i j) (hA : Asg C.pm ps codes) {n : Nat} (h : Mny C.In n) :
    Mny (fun b => RP P b ∧ Tag C.f.wk C.f.bk C.pm.NW b) n :=
  h.mono (Nat.le_refl _) fun _ hb => ⟨C.reach hF S hP hf O hA hb, C.tag hF hf hb⟩

end Chess.Reg
