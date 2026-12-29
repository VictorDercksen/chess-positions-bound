import ChessBound.RegCount

/-!
# The squares away from the kings
-/

namespace Chess.Reg
open Chess.Low

/-! ## The last stage: only the kinds are open -/

/-- The content of every square is coarse, fixed or empty. -/
def Dn (x : Nat) (e : Bool) : Prop := x = 1 ∨ cls x e < 12 ∨ x = 2 ^ 6 ∨ x = 2 ^ 12

def dnL : List Nat := [1, 48, 4, 16, 52, 8, 3072, 256, 1024, 3328, 512, 64, 4096]

theorem Dn.mem {x : Nat} {e : Bool} (h : Dn x e) : x ∈ dnL := by
  rcases h with rfl | h | rfl | rfl
  · decide
  · apply Classical.byContradiction
    intro hn
    simp only [dnL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := hn
    have f : ∀ y, x ≠ y → Nat.beq x y = false := fun y h => by
      cases h' : Nat.beq x y with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h') h
    unfold cls at h
    rw [f 48 h1, f 4 h2, f 16 h3, f 52 h4, f 8 h5, f 3072 h6, f 256 h7, f 1024 h8, f 3328 h9,
      f 512 h10] at h
    exact absurd h (show ¬ 99 < 12 by decide)
  · decide
  · decide

def gWn (j : Nat) : Bool := j == 2 || j == 3 || j == 4 || j == 5 || j == 19
def gBn (j : Nat) : Bool := j == 8 || j == 9 || j == 10 || j == 11 || j == 25

/-- What the coarse content says about the man on the square. -/
theorem pt : ∀ x ∈ dnL, ∀ e ∈ [true, false], ∀ j, j < 13 → x.testBit j = true →
    (let y := j + if (j == 3 || j == 9) && !e then 16 else 0
     (y == 3) = (cls x e == 4) ∧ (y == 19) = (cls x e == 5) ∧ (y == 9) = (cls x e == 10) ∧
     (y == 25) = (cls x e == 11) ∧ gWn y = decide (cls x e < 6) ∧
     gBn y = (decide (6 ≤ cls x e) && decide (cls x e < 12)) ∧
     (cls x e = 1 → y = 2) ∧ (cls x e = 2 → y = 4) ∧ (cls x e = 7 → y = 8) ∧ (cls x e = 8 → y = 10)) := by
  decide +kernel

theorem ccod_cod (p : Option Piece) (s : Sq) :
    ccod p s = cod p + if (cod p == 3 || cod p == 9) && !dk s then 16 else 0 := by
  rcases p with _ | ⟨c, k⟩
  · simp [ccod, cod, isB]
  · cases c <;> cases k <;> cases h : dk s <;> simp [ccod, cod, isB, h]

theorem pt' {x : Nat} {s : Sq} {p : Option Piece} (h : Dn x (dk s)) (hx : x.testBit (cod p) = true) :
    let y := ccod p s
    (y == 3) = (cls x (dk s) == 4) ∧ (y == 19) = (cls x (dk s) == 5) ∧ (y == 9) = (cls x (dk s) == 10) ∧
     (y == 25) = (cls x (dk s) == 11) ∧ gWn y = decide (cls x (dk s) < 6) ∧
     gBn y = (decide (6 ≤ cls x (dk s)) && decide (cls x (dk s) < 12)) ∧
     (cls x (dk s) = 1 → y = 2) ∧ (cls x (dk s) = 2 → y = 4) ∧ (cls x (dk s) = 7 → y = 8) ∧
     (cls x (dk s) = 8 → y = 10) := by
  have := pt x h.mem (dk s) (by cases dk s <;> simp) (cod p) (cod_lt p) hx
  rw [ccod_cod]; exact this

/-- The squares of a class. -/
def Lk (c : Abs) (k : Nat) : List Sq := allSq.filter fun s => cls (c s) (dk s) == k

theorem Lk_len (c : Abs) (k : Nat) : (Lk c k).length = Nc c k := (List.countP_eq_length_filter ..).symm
theorem mem_Lk {c : Abs} {k : Nat} {s : Sq} : s ∈ Lk c k ↔ cls (c s) (dk s) = k := by
  simp [Lk, mem_all]
theorem nodup_Lk (c : Abs) (k : Nat) : (Lk c k).Nodup := List.Pairwise.filter _ nodup_all

theorem nodup_Lk2 (c : Abs) {k k' : Nat} (h : k ≠ k') : (Lk c k ++ Lk c k').Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_Lk c k, nodup_Lk c k', ?_⟩
  rintro a ha b hb rfl
  exact h ((mem_Lk.mp ha).symm.trans (mem_Lk.mp hb))

theorem cls_lt_mask {x : Nat} {e : Bool} {k : Nat} (h : cls x e = k) (hk : k < 12) :
    (k = 0 → x = 48) ∧ (k = 3 → x = 52) ∧ (k = 6 → x = 3072) ∧ (k = 9 → x = 3328) := by
  have key : ∀ x ∈ dnL, ∀ e ∈ [true, false], (cls x e = 0 → x = 48) ∧ (cls x e = 3 → x = 52) ∧
      (cls x e = 6 → x = 3072) ∧ (cls x e = 9 → x = 3328) := by decide +kernel
  have := key x (Dn.mem (e := e) (.inr (.inl (by omega)))) e (by cases e <;> simp)
  subst h; exact this

/-- The numbers that a coarse board fixes, and the kinds that are guaranteed. -/
structure Fc (c : Abs) (b : Board) : Prop where
  wd : cg b (fun j => j == 3) allSq = Nc c 4
  wl : cg b (fun j => j == 19) allSq = Nc c 5
  bd : cg b (fun j => j == 9) allSq = Nc c 10
  bl : cg b (fun j => j == 25) allSq = Nc c 11
  w : cg b gWn allSq = Nc c 0 + Nc c 1 + Nc c 2 + Nc c 3 + Nc c 4 + Nc c 5
  b : cg b gBn allSq = Nc c 6 + Nc c 7 + Nc c 8 + Nc c 9 + Nc c 10 + Nc c 11

theorem countP_or6 {α : Type} (f : α → Nat) (a : Nat) (l : List α) :
    l.countP (fun s => decide (a ≤ f s) && decide (f s < a + 6)) = l.countP (fun s => f s == a) +
      l.countP (fun s => f s == a + 1) + l.countP (fun s => f s == a + 2) +
      l.countP (fun s => f s == a + 3) + l.countP (fun s => f s == a + 4) +
      l.countP (fun s => f s == a + 5) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, ih, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    generalize f x = y
    by_cases h : a ≤ y ∧ y < a + 6
    · have : y = a ∨ y = a + 1 ∨ y = a + 2 ∨ y = a + 3 ∨ y = a + 4 ∨ y = a + 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · have h0 : ¬ y = a := by omega
      have h1 : ¬ y = a + 1 := by omega
      have h2 : ¬ y = a + 2 := by omega
      have h3 : ¬ y = a + 3 := by omega
      have h4 : ¬ y = a + 4 := by omega
      have h5 : ¬ y = a + 5 := by omega
      simp [h, h0, h1, h2, h3, h4, h5]

theorem Fc.of {c : Abs} {b : Board} (hd : ∀ s, Dn (c s) (dk s)) (h : Mem c b) : Fc c b := by
  have p := fun s => pt' (hd s) (h s)
  have cong : ∀ (g g' : Nat → Bool) , (∀ s, g (ccod (b s) s) = g' (cls (c s) (dk s))) →
      cg b g allSq = allSq.countP fun s => g' (cls (c s) (dk s)) := by
    intro g g' h
    apply List.countP_congr
    intro s _; rw [h s]
  refine ⟨cong _ (fun k => k == 4) fun s => (p s).1, cong _ (fun k => k == 5) fun s => (p s).2.1,
    cong _ (fun k => k == 10) fun s => (p s).2.2.1, cong _ (fun k => k == 11) fun s => (p s).2.2.2.1, ?_, ?_⟩
  · rw [cong gWn (fun k => decide (0 ≤ k) && decide (k < 0 + 6)) fun s => by
      rw [(p s).2.2.2.2.1]; simp]
    exact countP_or6 _ 0 _
  · rw [cong gBn (fun k => decide (6 ≤ k) && decide (k < 6 + 6)) fun s => (p s).2.2.2.2.2.1]
    exact countP_or6 _ 6 _

/-- Lower bounds for the numbers of queens, rooks, knights, and of queens and rooks together. -/
structure Nd where
  qw : Nat
  rw : Nat
  nw : Nat
  tw : Nat
  qb : Nat
  rb : Nat
  nb : Nat
  tb : Nat

structure Kd (d : Nd) (b : Board) : Prop where
  qw : d.qw ≤ cg b (fun j => j == 5) allSq
  rw : d.rw ≤ cg b (fun j => j == 4) allSq
  nw : d.nw ≤ cg b (fun j => j == 2) allSq
  qb : d.qb ≤ cg b (fun j => j == 11) allSq
  rb : d.rb ≤ cg b (fun j => j == 10) allSq
  nb : d.nb ≤ cg b (fun j => j == 8) allSq
  tw : d.tw ≤ cg b (fun j => j == 5) allSq + cg b (fun j => j == 4) allSq
  tb : d.tb ≤ cg b (fun j => j == 11) allSq + cg b (fun j => j == 10) allSq

/-- Men on two lists and fixed men on a third one. -/
theorem need {c : Abs} {b : Board} (hd : ∀ s, Dn (c s) (dk s)) (h : Mem c b) {p : Piece} {j k0 k3 k1 n : Nat}
    (hp : isB (some p) = false) (hj : cod (some p) = j) (h03 : k0 ≠ k3)
    (h1 : n - Nc c k1 ≤ cntK b p (Lk c k0 ++ Lk c k3))
    (hk : k1 = k0 ∨ (k0 ≠ k1 ∧ k3 ≠ k1 ∧ ∀ s, cls (c s) (dk s) = k1 → ccod (b s) s = j))
    (h0 : k1 = k0 → Nc c k1 = 0 ∨ True) : (k1 ≠ k0 → n ≤ cg b (fun i => i == j) allSq) ∧
      (cntK b p (Lk c k0 ++ Lk c k3) ≤ cg b (fun i => i == j) allSq) := by
  have e : ∀ s, (b s == some p) = true → (ccod (b s) s == j) = true := by
    intro s hs
    have hs := beq_iff_eq.mp hs
    rw [hs, ccod_cod, hj]
    have : (j == 3 || j == 9) = false := by
      rw [← hj]; revert hp; obtain ⟨c, k⟩ := p; cases c <;> cases k <;> decide
    simp [this]
  constructor
  · intro hne
    obtain ⟨a1, a2, a3⟩ := hk.resolve_left hne
    have h2 : ((Lk c k0 ++ Lk c k3) ++ Lk c k1).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_Lk2 c h03, nodup_Lk c k1, ?_⟩
      rintro a ha x hb rfl
      have hb := mem_Lk.mp hb
      rcases List.mem_append.mp ha with ha | ha
      · exact a1 ((mem_Lk.mp ha).symm.trans hb)
      · exact a2 ((mem_Lk.mp ha).symm.trans hb)
    have h3 := countP_sub (fun s => ccod (b s) s == j) h2 fun s _ => mem_all s
    rw [List.countP_append] at h3
    have h4 : (Lk c k1).countP (fun s => ccod (b s) s == j) = Nc c k1 := by
      rw [← Lk_len, List.countP_eq_length]
      intro s hs; rw [a3 s (mem_Lk.mp hs)]; simp
    have h5 : cntK b p (Lk c k0 ++ Lk c k3) ≤ (Lk c k0 ++ Lk c k3).countP (fun s => ccod (b s) s == j) :=
      List.countP_mono_left fun s _ => e s
    simp only [cg]; omega
  · exact Nat.le_trans (List.countP_mono_left fun s _ => e s)
      (countP_sub _ (nodup_Lk2 c h03) fun s _ => mem_all s)

theorem stage3 {c : Abs} (hd : ∀ s, Dn (c s) (dk s)) (d : Nd) :
    Mny (fun b => Mem c b ∧ Fc c b ∧ Kd d b)
      (fk (Nc c 0) (Nc c 3) d.qw (d.rw - Nc c 2) (d.nw - Nc c 1) (d.tw - Nc c 2) *
        fk (Nc c 6) (Nc c 9) d.qb (d.rb - Nc c 8) (d.nb - Nc c 7) (d.tb - Nc c 8)) := by
  have hm := fun s k (h : cls (c s) (dk s) = k) (hk : k < 12) => cls_lt_mask h hk
  -- the kinds of Black, after those of White
  have hb : ∀ c' : Abs, (∀ s, s ∉ Lk c 0 ++ Lk c 3 → c' s = c s) → (∀ s, s ∈ Lk c 0 ++ Lk c 3 →
      ∃ p : Piece, c' s = 2 ^ cod (some p)) →
      Mny (fun b => Mem c' b ∧ (d.qb ≤ cntK b ⟨.black, .queen⟩ (Lk c 6 ++ Lk c 9) ∧
        d.rb - Nc c 8 ≤ cntK b ⟨.black, .rook⟩ (Lk c 6 ++ Lk c 9) ∧
        d.nb - Nc c 7 ≤ cntK b ⟨.black, .knight⟩ (Lk c 6 ++ Lk c 9) ∧
        d.tb - Nc c 8 ≤ cntK b ⟨.black, .queen⟩ (Lk c 6 ++ Lk c 9) + cntK b ⟨.black, .rook⟩ (Lk c 6 ++ Lk c 9)))
        (fk (Nc c 6) (Nc c 9) d.qb (d.rb - Nc c 8) (d.nb - Nc c 7) (d.tb - Nc c 8)) := by
    intro c' h1 h2
    have hn : ∀ s k, cls (c s) (dk s) = k → k ≠ 0 → k ≠ 3 → c' s = c s := fun s k h h0 h3 => h1 s (by
      rw [List.mem_append, mem_Lk, mem_Lk, h]; omega)
    have := kinds .black 1 (fun _ => True) (Lk c 6) (Lk c 9) d.qb (d.rb - Nc c 8) (d.nb - Nc c 7) (d.tb - Nc c 8) c'
      (nodup_Lk2 c (by decide)) (fun s hs => by
        have hs := mem_Lk.mp hs
        rw [hn s 6 hs (by decide) (by decide), (hm s 6 hs (by decide)).2.2.1 rfl]; decide)
      (fun s hs => by
        have hs := mem_Lk.mp hs
        rw [hn s 9 hs (by decide) (by decide), (hm s 9 hs (by decide)).2.2.2 rfl]; decide)
      (fun c'' h3 h4 => by
        refine (Mny.single fun s => ?_).mono (Nat.le_refl _) fun b hb => ⟨hb, trivial⟩
        by_cases h5 : s ∈ Lk c 6 ++ Lk c 9
        · obtain ⟨p, hp⟩ := h4 s h5; exact ⟨some p, hp⟩
        · rw [h3 s h5]
          by_cases h6 : s ∈ Lk c 0 ++ Lk c 3
          · obtain ⟨p, hp⟩ := h2 s h6; exact ⟨some p, hp⟩
          · rw [h1 s h6]
            simp only [List.mem_append, mem_Lk, not_or] at h5 h6
            have key : ∀ x ∈ dnL, ∀ e ∈ [true, false], cls x e ≠ 0 → cls x e ≠ 3 → cls x e ≠ 6 →
                cls x e ≠ 9 → x ∈ [1, 4, 8, 16, 64, 256, 512, 1024, 4096] := by decide +kernel
            have := key _ (hd s).mem (dk s) (by cases dk s <;> simp) h6.1 h6.2 h5.1 h5.2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with h | h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨none, rfl⟩
            · exact ⟨some ⟨.white, .knight⟩, rfl⟩
            · exact ⟨some ⟨.white, .bishop⟩, rfl⟩
            · exact ⟨some ⟨.white, .rook⟩, rfl⟩
            · exact ⟨some ⟨.white, .king⟩, rfl⟩
            · exact ⟨some ⟨.black, .knight⟩, rfl⟩
            · exact ⟨some ⟨.black, .bishop⟩, rfl⟩
            · exact ⟨some ⟨.black, .rook⟩, rfl⟩
            · exact ⟨some ⟨.black, .king⟩, rfl⟩)
    rw [Lk_len, Lk_len, Nat.mul_one] at this
    exact this.mono (Nat.le_refl _) fun b hb => ⟨hb.1.1, hb.2⟩
  have hw := kinds .white _ _ (Lk c 0) (Lk c 3) d.qw (d.rw - Nc c 2) (d.nw - Nc c 1) (d.tw - Nc c 2) c
    (nodup_Lk2 c (by decide)) (fun s hs => by
      rw [(hm s 0 (mem_Lk.mp hs) (by decide)).1 rfl]; decide)
    (fun s hs => by rw [(hm s 3 (mem_Lk.mp hs) (by decide)).2.1 rfl]; decide) hb
  rw [Lk_len, Lk_len] at hw
  refine hw.mono (Nat.le_refl _) ?_
  rintro b ⟨⟨h1, h5, h6, h7, t2⟩, h2, h3, h4, t1⟩
  have p := fun s => pt' (hd s) (h1 s)
  have w5 := (need hd h1 (p := ⟨.white, .queen⟩) (j := 5) (k0 := 0) (k3 := 3) (k1 := 0) (n := 0)
      rfl rfl (by decide) (by omega) (.inl rfl) (fun _ => .inr trivial)).2
  have w4 := (need hd h1 (p := ⟨.white, .rook⟩) (j := 4) (k0 := 0) (k3 := 3) (k1 := 2)
      (n := cntK b ⟨.white, .rook⟩ (Lk c 0 ++ Lk c 3) + Nc c 2) rfl rfl (by decide) (by omega)
      (.inr ⟨by decide, by decide, fun s => (p s).2.2.2.2.2.2.2.1⟩) (fun _ => .inr trivial)).1 (by decide)
  have b5 := (need hd h1 (p := ⟨.black, .queen⟩) (j := 11) (k0 := 6) (k3 := 9) (k1 := 6) (n := 0)
      rfl rfl (by decide) (by omega) (.inl rfl) (fun _ => .inr trivial)).2
  have b4 := (need hd h1 (p := ⟨.black, .rook⟩) (j := 10) (k0 := 6) (k3 := 9) (k1 := 8)
      (n := cntK b ⟨.black, .rook⟩ (Lk c 6 ++ Lk c 9) + Nc c 8) rfl rfl (by decide) (by omega)
      (.inr ⟨by decide, by decide, fun s => (p s).2.2.2.2.2.2.2.2.2⟩) (fun _ => .inr trivial)).1 (by decide)
  refine ⟨h1, Fc.of hd h1, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · exact Nat.le_trans h2 (need hd h1 (p := ⟨.white, .queen⟩) (j := 5) (k0 := 0) (k3 := 3) (k1 := 0) (n := 0)
      rfl rfl (by decide) (by omega) (.inl rfl) (fun _ => .inr trivial)).2
  · exact (need hd h1 (p := ⟨.white, .rook⟩) (j := 4) (k0 := 0) (k3 := 3) (k1 := 2) rfl rfl (by decide) h3
      (.inr ⟨by decide, by decide, fun s => (p s).2.2.2.2.2.2.2.1⟩) (fun _ => .inr trivial)).1 (by decide)
  · exact (need hd h1 (p := ⟨.white, .knight⟩) (j := 2) (k0 := 0) (k3 := 3) (k1 := 1) rfl rfl (by decide) h4
      (.inr ⟨by decide, by decide, fun s => (p s).2.2.2.2.2.2.1⟩) (fun _ => .inr trivial)).1 (by decide)
  · exact Nat.le_trans h5 (need hd h1 (p := ⟨.black, .queen⟩) (j := 11) (k0 := 6) (k3 := 9) (k1 := 6) (n := 0)
      rfl rfl (by decide) (by omega) (.inl rfl) (fun _ => .inr trivial)).2
  · exact (need hd h1 (p := ⟨.black, .rook⟩) (j := 10) (k0 := 6) (k3 := 9) (k1 := 8) rfl rfl (by decide) h6
      (.inr ⟨by decide, by decide, fun s => (p s).2.2.2.2.2.2.2.2.2⟩) (fun _ => .inr trivial)).1 (by decide)
  · exact (need hd h1 (p := ⟨.black, .knight⟩) (j := 8) (k0 := 6) (k3 := 9) (k1 := 7) rfl rfl (by decide) h7
      (.inr ⟨by decide, by decide, fun s => (p s).2.2.2.2.2.2.2.2.1⟩) (fun _ => .inr trivial)).1 (by decide)

end Chess.Reg
