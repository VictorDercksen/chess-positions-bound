import ChessSolve.Won.Region.RegH
import ChessSolve.Won.Region.RegFam

/-!
# The size of a family
-/

namespace Chess.WonRegion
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

/-- All data of a family. -/
structure Fdat where
  f : Frame
  pw : List Pro
  pb : List Pro
  codes : List Nat
  g : Gs
  its : List (List Sq × List Opt)
  pm : Pm
  o1 : Nat
  o2 : Nat

/-- One of the two squares beside a king has a rook or queen, and the square behind is empty. -/
def tpB (x : Nat) (w1 w1' w2 w2' : Sq) (it : List Opt) : Bool :=
  it.all fun o => (o.contains (w1, x) && o.contains (w1', 1)) || (o.contains (w2, x) && o.contains (w2', 1))

structure Fdat.Ok (F : Fdat) (c m : Nat) : Prop where
  its : itsOK F.f.G.A0 [] F.its = true
  t1 : ∃ it, it ∈ F.its ∧ tpB 48 F.f.w1 F.f.w1' F.f.w2 F.f.w2' it.2 = true
  t2 : ∃ it, it ∈ F.its ∧ tpB 3072 F.f.b1 F.f.b1' F.f.b2 F.f.b2' it.2 = true
  a99 : (allSq.all fun s => Nat.beq (cls (F.f.G.A0 s) (dk s)) 99) = true
  gs : F.g.Ok F.f.G.A0 (allD [] F.its)
  prn : F.pm.prs.Nodup
  prm : (F.pm.prs.all fun p => Nat.ble (p.1 + p.2) m && Nat.ble 1 p.1 && Nat.ble 1 p.2) = true
  num : F.pm.NW + F.pm.NB + 2 + 17 ≤ (reg F.f.G.ns).length + c
  win : F.o1 ∈ wins F.f.G.ns ∧ F.o2 ∈ wins F.f.G.ns ∧ (cells F.o1 ++ cells F.o2).Perm (F.g.a ++ F.g.b) ∧
    F.pm.U ≤ 2 * c + 1
  kin : (allSq.all fun s => s == F.f.wk || s == F.f.bk || Nat.beq (Nat.land (F.f.G.A0 s) 4290) 0) = true
  kne : F.f.wk ≠ F.f.bk
  mat : 4 ≤ F.pm.d.qw + F.pm.d.rw ∧ 2 ≤ F.pm.d.rw ∧ 4 ≤ F.pm.d.qb + F.pm.d.rb ∧ 2 ≤ F.pm.d.rb
  asw : ∃ cs, asOK F.pw F.codes cs 1 (F.pm.prs.map (·.1)) F.pm.NW F.pm.d.qw F.pm.d.rw F.pm.d.nw = true
  asb : ∃ cs, asOK F.pb F.codes cs 7 (F.pm.prs.map (·.2)) F.pm.NB F.pm.d.qb F.pm.d.rb F.pm.d.nb = true
  cod : (F.codes.all fun x => V12.contains x || x == 0 || x == 1 || x == 7) = true
  cok : F.codes.countP (· == 6) = 1 ∧ F.codes.countP (· == 12) = 1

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

/-- The members of the family occur. -/
theorem Fdat.reach {F : Fdat} (hF : F.Ok c m) {t : Tabs} (S : Setting F.f.G c m) (hP : QC P) (hf : F.f.Ok t)
    {K : Ks} {N0 N9 : Nat} {F0 : Board} {i j : Bool}
    (O : Opn P F.f c K N0 N9 (F.pw ++ F.pb) F0 F.codes i j) {b : Board} (hm : Mem F.f.G.A0 b)
    (hb : FinH F.pm F.g b) (hfit : ∀ it, it ∈ F.its → ∃ o, o ∈ it.2 ∧ FitO b o) : RP P b := by
  obtain ⟨p1, p2, w1, w2, hk, hu⟩ := hb
  -- the tempo men
  have tmp : ∀ (co : Color) (x : Nat), x = mO co → ∀ a a' d d' : Sq,
      (∃ it, it ∈ F.its ∧ tpB x a a' d d' it.2 = true) →
      ∃ e : Bool, ∃ k : Kind, (k = .rook ∨ k = .queen) ∧ b (if e then d else a) = some ⟨co, k⟩ ∧
        b (if e then d' else a') = none := by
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
  obtain ⟨i', kw, hkw, a1, a2⟩ := tmp .white 48 (by decide) _ _ _ _ hF.t1
  obtain ⟨j', kb, hkb, a3, a4⟩ := tmp .black 3072 (by decide) _ _ _ _ hF.t2
  have hH : Has (F.f.tm i' kw j' kb) b := ⟨a1, a3, a2, a4⟩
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
  have noK : ∀ s, s ≠ F.f.wk → s ≠ F.f.bk → ∀ x ∈ [1, 6, 7, 12], (F.f.G.A0 s).testBit x = false := by
    intro s h1 h2 x hx
    have := kin s (mem_all s)
    simp only [Bool.or_eq_true, beq_iff_eq, h1, h2, false_or] at this
    have h3 : F.f.G.A0 s &&& 4290 = 0 := Nat.eq_of_beq_eq_true this
    have h4 := congrArg (fun n => n.testBit x) h3
    have h5 : ∀ x ∈ [1, 6, 7, 12], (4290 : Nat).testBit x = true := by decide
    simpa [Nat.testBit_and, h5 x hx] using h4
  have n6 : cg b (fun x => x == 6) allSq = 1 := by
    refine king_one hm (k := F.f.wk) (p := ⟨.white, .king⟩) kw1 rfl rfl fun s hs => ?_
    by_cases h : s = F.f.bk
    · rw [h, kb1]; decide
    · exact noK s hs h 6 (by simp)
  have n12 : cg b (fun x => x == 12) allSq = 1 := by
    refine king_one hm (k := F.f.bk) (p := ⟨.black, .king⟩) kb1 rfl rfl fun s hs => ?_
    by_cases h : s = F.f.wk
    · rw [h, kw1]; decide
    · exact noK s h hs 12 (by simp)
  -- no pawns
  have hnp : ∀ s, ccod (b s) s ≠ 1 ∧ ccod (b s) s ≠ 7 := by
    refine nop_of hm ?_
    rw [List.all_eq_true]
    intro s _
    by_cases h1 : s = F.f.wk
    · rw [h1, kw1]; decide
    · by_cases h2 : s = F.f.bk
      · rw [h2, kb1]; decide
      · rw [noK s h1 h2 1 (by simp), noK s h1 h2 7 (by simp)]; rfl
  have hmen : men b allSq = F.pm.NW + F.pm.NB + 2 := by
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
  have hsp : ∃ o, o ∈ wins F.f.G.ns ∧ men b (cells o) ≤ c := by
    obtain ⟨h1, h2, h3, h4⟩ := hF.win
    have h5 : men b (cells F.o1) + men b (cells F.o2) = men b F.g.a + men b F.g.b := by
      have := h3.countP_eq fun s => (b s).isSome
      rwa [List.countP_append, List.countP_append] at this
    by_cases h6 : men b (cells F.o1) ≤ c
    · exact ⟨F.o1, h1, h6⟩
    · exact ⟨F.o2, h2, by omega⟩
  have hAdm : Adm F.f.G c m (F.f.tm i' kw j' kb) b := ⟨hm, hH, hbis, by rw [hmen]; exact hF.num, hsp⟩
  have mat := hF.mat
  have hMat : Mat F.f b := by
    refine ⟨fun co => ?_, fun co => ?_, ?_, ?_⟩
    · cases co
      · show 4 ≤ cg b (fun x => x == 4 || x == 5) allSq
        rw [cg_add (g1 := fun x => x == 4) (g2 := fun x => x == 5) (fun x => rfl)
          (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
        have := hk.qw; have := hk.rw; omega
      · show 4 ≤ cg b (fun x => x == 10 || x == 11) allSq
        rw [cg_add (g1 := fun x => x == 10) (g2 := fun x => x == 11) (fun x => rfl)
          (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
        have := hk.qb; have := hk.rb; omega
    · cases co
      · exact Nat.le_trans mat.2.1 hk.rw
      · exact Nat.le_trans mat.2.2.2 hk.rb
    · cases dk F.f.wd
      · exact q2.1.2
      · exact q1.1.2
    · cases dk F.f.bd
      · exact q2.2
      · exact q1.2
  -- the kinds of the new men
  have side : ∀ (ps : List Pro) (col : Nat) (prs : List Nat) (N q0 r0 n0 D L q r n : Nat),
      (∃ cs, asOK ps F.codes cs col prs N q0 r0 n0 = true) → D ∈ prs → L ∈ prs → D + L + q + r + n = N →
      q0 ≤ q → r0 ≤ r → n0 ≤ n → ∃ ks : List Kind, ks.length = ps.length ∧ (∀ k, k ∈ ks → okK k = true) ∧
        F.codes.countP (· == col + 1) + (newC ps ks).countP (· == col + 1) = n ∧
        F.codes.countP (· == col + 2) + (newC ps ks).countP (· == col + 2) = D ∧
        F.codes.countP (· == col + 18) + (newC ps ks).countP (· == col + 18) = L ∧
        F.codes.countP (· == col + 3) + (newC ps ks).countP (· == col + 3) = r ∧
        F.codes.countP (· == col + 4) + (newC ps ks).countP (· == col + 4) = q ∧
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
      cg b (fun x => x == 4) allSq + cg b (fun x => x == 2) allSq = F.pm.NW := by
    rw [← w1, cg_add (g := gWn) (g1 := fun x => ((x == 3 || x == 19) || x == 5) || x == 4) (g2 := fun x => x == 2)
      (fun x => by simp only [gWn]; cases x == 2 <;> cases x == 3 <;> cases x == 4 <;> cases x == 5 <;> cases x == 19 <;> rfl)
      (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
  have sumB : cg b (fun x => x == 9) allSq + cg b (fun x => x == 25) allSq + cg b (fun x => x == 11) allSq +
      cg b (fun x => x == 10) allSq + cg b (fun x => x == 8) allSq = F.pm.NB := by
    rw [← w2, cg_add (g := gBn) (g1 := fun x => ((x == 9 || x == 25) || x == 11) || x == 10) (g2 := fun x => x == 8)
      (fun x => by simp only [gBn]; cases x == 8 <;> cases x == 9 <;> cases x == 10 <;> cases x == 11 <;> cases x == 25 <;> rfl)
      (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2; omega),
      cg_add (fun x => rfl) (fun x h1 h2 => by simp only [beq_iff_eq] at h1 h2; omega)]
  obtain ⟨kW, l1, l2, l3, l4, l5, l6, l7, l8⟩ := side F.pw 1 _ _ _ _ _ _ _ _ _ _ hF.asw
    (List.mem_map.mpr ⟨_, p1, rfl⟩) (List.mem_map.mpr ⟨_, p2, rfl⟩) sumW hk.qw hk.rw hk.nw
  obtain ⟨kB, r1, r2, r3, r4, r5, r6, r7, r8⟩ := side F.pb 7 _ _ _ _ _ _ _ _ _ _ hF.asb
    (List.mem_map.mpr ⟨_, p1, rfl⟩) (List.mem_map.mpr ⟨_, p2, rfl⟩) sumB hk.qb hk.rb hk.nb
  have enew : newC (F.pw ++ F.pb) (kW ++ kB) = newC F.pw kW ++ newC F.pb kB := by
    simp only [newC]; exact List.zipWith_append l1.symm
  refine O.reach S hP hf hkw hkb hAdm hMat (ks := kW ++ kB) (by simp [l1, r1]) (fun k hk => ?_) ?_
  · rcases List.mem_append.mp hk with h | h
    · exact l2 k h
    · exact r2 k h
  · intro g h0 h1 h7
    rw [enew, ← List.countP_append]
    refine cg_eq_of ?_ ?_ g h0 h1 h7
    · rw [List.all_append, hF.cod, List.all_append, Bool.true_and, Bool.and_eq_true]
      constructor
      · rw [List.all_eq_true]; intro x hx
        have h := l8 x hx
        have : ∀ x ∈ [1 + 1, 1 + 2, 1 + 3, 1 + 4, 1 + 18], (V12.contains x || x == 0 || x == 1 || x == 7) = true := by decide
        exact this x h
      · rw [List.all_eq_true]; intro x hx
        have h := r8 x hx
        have : ∀ x ∈ [7 + 1, 7 + 2, 7 + 3, 7 + 4, 7 + 18], (V12.contains x || x == 0 || x == 1 || x == 7) = true := by decide
        exact this x h
    · have zw : ∀ j, j ∉ [2, 3, 4, 5, 19] → (newC F.pw kW).countP (· == j) = 0 := by
        intro j hj; rw [List.countP_eq_zero]
        intro x hx h; exact hj (by rw [← beq_iff_eq.mp h]; exact l8 x hx)
      have zb : ∀ j, j ∉ [8, 9, 10, 11, 25] → (newC F.pb kB).countP (· == j) = 0 := by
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
      · rw [zw 6 (by decide), zb 6 (by decide), hF.cok.1, n6]
      · rw [zw 8 (by decide), ← r3]; omega
      · rw [zw 9 (by decide), ← r4]; omega
      · rw [zw 10 (by decide), ← r6]; omega
      · rw [zw 11 (by decide), ← r7]; omega
      · rw [zw 12 (by decide), zb 12 (by decide), hF.cok.2, n12]
      · rw [zb 19 (by decide), ← l5]; omega
      · rw [zw 25 (by decide), ← r5]; omega

/-- Kings and the number of white men: different families have different values. -/
def Tag (wk bk : Sq) (n : Nat) (b : Board) : Prop :=
  b wk = some ⟨.white, .king⟩ ∧ b bk = some ⟨.black, .king⟩ ∧ cg b gWn allSq = n

theorem ble_le (n k : Nat) (h : Nat.ble n k = true) : n ≤ k := Nat.ble_eq.mp h

/-- **The size of the family.** -/
theorem Fdat.size {F : Fdat} (hF : F.Ok c m) {t : Tabs} (S : Setting F.f.G c m) (hP : QC P) (hf : F.f.Ok t)
    {K : Ks} {N0 N9 : Nat} {F0 : Board} {i j : Bool}
    (O : Opn P F.f c K N0 N9 (F.pw ++ F.pb) F0 F.codes i j) {n : Nat}
    (hn : n ≤ Vs (Hh F.pm) (F.its.map (·.2)) 0) :
    Mny (fun b => RP P b ∧ Tag F.f.wk F.f.bk F.pm.NW b ∧ Mem F.f.G.A0 b ∧
      ∀ it, it ∈ F.its → ∃ o, o ∈ it.2 ∧ FitO b o) n := by
  have h99 : ∀ s, cls (F.f.G.A0 s) (dk s) = 99 := fun s =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp hF.a99 s (mem_all s))
  have hS0 : Sn F.f.G.A0 = 0 := by
    have : ∀ k, k < 12 → Nc F.f.G.A0 k = 0 := by
      intro k hk
      rw [Nc, List.countP_eq_zero]
      intro s _; rw [h99 s]; simp; omega
    have e : Sn F.f.G.A0 = sumR 12 fun _ => 0 := sumR_congr fun k hk => by rw [this k hk, Nat.zero_mul]
    rw [e]; rfl
  have I0 : InvS F.f.G.A0 [] F.f.G.A0 0 := ⟨fun _ _ => rfl, by simp, fun _ _ h => h, hS0.symm⟩
  have := specials (Q := FinH F.pm F.g) h99 F.its [] F.f.G.A0 0 hF.its I0
    fun c st hI => stage1 hI hF.gs F.pm hF.prn
  refine this.mono hn ?_
  rintro b ⟨⟨h1, h2⟩, h3⟩
  have hck := hf.ck
  simp only [Frame.ck, Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, kw1⟩, kb1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hck
  exact ⟨Fdat.reach hF S hP hf O h1 h2 h3, ⟨mask_eq h1 kw1, mask_eq h1 kb1, h2.2.2.1⟩, h1, h3⟩

end Chess.WonRegion
