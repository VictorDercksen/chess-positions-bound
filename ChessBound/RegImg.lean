import ChessBound.RegEnd

/-!
# Images of a class

A symmetry of the board, and the exchange of the colours of the men, turn one class into another
one of the same size. So one value serves for many families.
-/

namespace Chess.Reg
open Chess.Low

theorem Mny.map {Q Q' : Board → Prop} {n : Nat} (h : Mny Q n) (φ : Board → Board)
    (hi : ∀ b b', φ b = φ b' → b = b') (hQ : ∀ b, Q b → Q' (φ b)) : Mny Q' n := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨fun i => φ (g i), fun i j e => h1 i j (hi _ _ e), fun i => hQ _ (h2 i)⟩

def cx (e : Bool) (c : Color) : Color := if e then c.opp else c
def px (e : Bool) (p : Option Piece) : Option Piece := p.map fun q => ⟨cx e q.color, q.kind⟩
/-- The number of the content after the exchange of the colours. -/
def jx (e : Bool) (j : Nat) : Nat := if e then (if j == 0 then 0 else if j ≤ 6 then j + 6 else j - 6) else j

theorem cx_cx (e : Bool) (c : Color) : cx e (cx e c) = c := by cases e <;> cases c <;> rfl
theorem px_px (e : Bool) (p : Option Piece) : px e (px e p) = p := by
  rcases p with _ | ⟨c, k⟩
  · rfl
  · simp [px, cx_cx]
theorem cod_px (e : Bool) (p : Option Piece) : cod (px e p) = jx e (cod p) := by
  rcases p with _ | ⟨c, k⟩
  · cases e <;> rfl
  · cases e <;> cases c <;> cases k <;> rfl

/-- The new board: `τ` gives for each square the square whose man it gets. -/
def im (e : Bool) (τ : Sq → Sq) (b : Board) : Board := fun s => px e (b (τ s))

/-- The numbers with the colours of the squares after the exchange. -/
def yx (e fl : Bool) (y : Nat) : Nat :=
  let j := if y ≥ 16 then y - 16 else y
  let l := decide (y ≥ 16)
  jx e j + if (j == 3 || j == 9) && (l != fl) then 16 else 0

theorem ccod_px (e fl : Bool) (p : Option Piece) (s t : Sq) (h : dk s = (dk t != fl)) :
    ccod (px e p) s = yx e fl (ccod p t) := by
  rw [ccod_cod, ccod_cod, cod_px, h]
  have key : ∀ e fl d : Bool, ∀ j, j < 13 →
      jx e j + (if (jx e j == 3 || jx e j == 9) && !(d != fl) then 16 else 0) =
        yx e fl (j + if (j == 3 || j == 9) && !d then 16 else 0) := by decide
  exact key e fl _ _ (cod_lt p)

def V15 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 25]

theorem ccod_15 (p : Option Piece) (s : Sq) : ccod p s ∈ V15 := by
  have := ccod_V p s
  simp only [V12, V15, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  omega

structure Img (C C' : Cls) (e fl : Bool) (τ τ' : Sq → Sq) : Prop where
  inv : ∀ s, τ (τ' s) = s ∧ τ' (τ s) = s
  dk : ∀ s, dk s = (dk (τ s) != fl)
  mask : ∀ s : Sq, ∀ j, j < 13 → (!(C.f.G.A0 (τ s)).testBit j || (C'.f.G.A0 s).testBit (jx e j)) = true
  tw : let l := [τ C'.f.w1, τ C'.f.w1', τ C'.f.w2, τ C'.f.w2']
    if e then l = [C.f.b1, C.f.b1', C.f.b2, C.f.b2'] ∨ l = [C.f.b2, C.f.b2', C.f.b1, C.f.b1']
    else l = [C.f.w1, C.f.w1', C.f.w2, C.f.w2'] ∨ l = [C.f.w2, C.f.w2', C.f.w1, C.f.w1']
  tb : let l := [τ C'.f.b1, τ C'.f.b1', τ C'.f.b2, τ C'.f.b2']
    if e then l = [C.f.w1, C.f.w1', C.f.w2, C.f.w2'] ∨ l = [C.f.w2, C.f.w2', C.f.w1, C.f.w1']
    else l = [C.f.b1, C.f.b1', C.f.b2, C.f.b2'] ∨ l = [C.f.b2, C.f.b2', C.f.b1, C.f.b1']
  prs : ∀ p, p ∈ C.pm.prs → (if e then (p.2, p.1) else p) ∈ C'.pm.prs
  nw : C'.pm.NW = if e then C.pm.NB else C.pm.NW
  nb : C'.pm.NB = if e then C.pm.NW else C.pm.NB
  d : C'.pm.d = if e then ⟨C.pm.d.qb, C.pm.d.rb, C.pm.d.nb, C.pm.d.tb, C.pm.d.qw, C.pm.d.rw, C.pm.d.nw, C.pm.d.tw⟩
    else C.pm.d
  U : C'.pm.U = C.pm.U
  W : (C'.W.map τ).Perm C.W

theorem TpP.im {co : Color} {a a' d d' : Sq} {b : Board} (h : TpP co a a' d d' b) (e : Bool) {τ : Sq → Sq}
    {x x' y y' : Sq} (hl : [τ x, τ x', τ y, τ y'] = [a, a', d, d'] ∨ [τ x, τ x', τ y, τ y'] = [d, d', a, a']) :
    TpP (cx e co) x x' y y' (im e τ b) := by
  obtain ⟨u, k, hk, h1, h2⟩ := h
  rcases hl with hl | hl <;> simp only [List.cons.injEq, and_true] at hl <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
  · refine ⟨u, k, hk, ?_, ?_⟩ <;> cases u <;> simp_all [Reg.im, px]
  · refine ⟨!u, k, hk, ?_, ?_⟩ <;> cases u <;> simp_all [Reg.im, px]

/-- **Classes that are images of each other.** -/
theorem Cls.image {C C' : Cls} {e fl : Bool} {τ τ' : Sq → Sq} (H : Img C C' e fl τ τ') {n : Nat}
    (h : Mny C.In n) : Mny C'.In n := by
  refine h.map (Reg.im e τ) (fun b b' he => ?_) fun b hb => ?_
  · funext s
    have := congrFun he (τ' s)
    simp only [Reg.im, (H.inv s).1] at this
    rw [← px_px e (b s), this, px_px]
  · obtain ⟨h1, h2, h3, h4⟩ := hb
    have hperm : (allSq.map τ).Perm allSq := by
      rw [List.perm_ext_iff_of_nodup ?_ nodup_all]
      · intro s; simp only [mem_all, iff_true, List.mem_map]
        exact ⟨τ' s, trivial, (H.inv s).1⟩
      · refine List.Pairwise.map _ (fun a b hab h => hab ?_) nodup_all
        rw [← (H.inv a).2, h, (H.inv b).2]
    have hcg : ∀ g, cg (Reg.im e τ b) g allSq = cg b (fun y => g (yx e fl y)) allSq := by
      intro g
      have e1 : cg (Reg.im e τ b) g allSq = (allSq.map τ).countP fun s => g (yx e fl (ccod (b s) s)) := by
        rw [List.countP_map]
        apply List.countP_congr
        intro s _
        simp only [Reg.im, Function.comp, ccod_px e fl (b (τ s)) s (τ s) (H.dk s)]
      rw [e1, hperm.countP_eq]; rfl
    have hcg1 : ∀ i j, (∀ y ∈ V15, (yx e fl y == i) = (y == j)) →
        cg (Reg.im e τ b) (fun y => y == i) allSq = cg b (fun y => y == j) allSq := by
      intro i j h
      rw [hcg]
      apply List.countP_congr
      intro s _
      show (yx e fl (ccod (b s) s) == i) = true ↔ (ccod (b s) s == j) = true
      rw [h _ (ccod_15 _ _)]
    have hW : cg (Reg.im e τ b) gWn allSq = cg b (if e then gBn else gWn) allSq ∧
        cg (Reg.im e τ b) gBn allSq = cg b (if e then gWn else gBn) allSq := by
      have key : ∀ y ∈ V15, (gWn (yx e fl y) = (if e then gBn else gWn) y) ∧
          (gBn (yx e fl y) = (if e then gWn else gBn) y) := by
        cases e <;> cases fl <;> decide
      constructor <;> rw [hcg] <;> apply List.countP_congr <;> intro s _
      · show gWn (yx e fl (ccod (b s) s)) = true ↔ (if e then gBn else gWn) (ccod (b s) s) = true
        rw [(key _ (ccod_15 _ _)).1]
      · show gBn (yx e fl (ccod (b s) s)) = true ↔ (if e then gWn else gBn) (ccod (b s) s) = true
        rw [(key _ (ccod_15 _ _)).2]
    obtain ⟨p1, p2, w1, w2, hk, hu⟩ := h4
    refine ⟨fun s => ?_, ?_, ?_, ?_⟩
    · have := H.mask s _ (cod_lt (b (τ s)))
      rw [h1 (τ s)] at this
      simp only [Reg.im, cod_px]; simpa using this
    · have := H.tw
      cases e
      · exact h2.im false this
      · exact h3.im true this
    · have := H.tb
      cases e
      · exact h3.im false this
      · exact h2.im true this
    · have hm : men (Reg.im e τ b) C'.W ≤ C'.pm.U := by
        have e1 : men (Reg.im e τ b) C'.W = men b (C'.W.map τ) := by
          rw [men, men, List.countP_map]
          apply List.countP_congr
          intro s _; simp [Reg.im, px]
        rw [e1, men, H.W.countP_eq, H.U]; exact hu
      have q1 := H.prs _ p1
      have q2 := H.prs _ p2
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hk
      refine ⟨?_, ?_, ?_, ?_, ?_, hm⟩
      · cases e <;> cases fl
        · rw [hcg1 3 3 (by decide), hcg1 9 9 (by decide)]; exact q1
        · rw [hcg1 3 19 (by decide), hcg1 9 25 (by decide)]; exact q2
        · rw [hcg1 3 9 (by decide), hcg1 9 3 (by decide)]; exact q1
        · rw [hcg1 3 25 (by decide), hcg1 9 19 (by decide)]; exact q2
      · cases e <;> cases fl
        · rw [hcg1 19 19 (by decide), hcg1 25 25 (by decide)]; exact q2
        · rw [hcg1 19 3 (by decide), hcg1 25 9 (by decide)]; exact q1
        · rw [hcg1 19 25 (by decide), hcg1 25 19 (by decide)]; exact q2
        · rw [hcg1 19 9 (by decide), hcg1 25 3 (by decide)]; exact q1
      · rw [hW.1, H.nw]; cases e <;> assumption
      · rw [hW.2, H.nb]; cases e <;> assumption
      · rw [H.d]
        cases e
        · have a5 := hcg1 5 5 (by cases fl <;> decide)
          have a4 := hcg1 4 4 (by cases fl <;> decide)
          have a2 := hcg1 2 2 (by cases fl <;> decide)
          have a11 := hcg1 11 11 (by cases fl <;> decide)
          have a10 := hcg1 10 10 (by cases fl <;> decide)
          have a8 := hcg1 8 8 (by cases fl <;> decide)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a5, a4, a2, a11, a10, a8] <;> assumption
        · have a5 := hcg1 5 11 (by cases fl <;> decide)
          have a4 := hcg1 4 10 (by cases fl <;> decide)
          have a2 := hcg1 2 8 (by cases fl <;> decide)
          have a11 := hcg1 11 5 (by cases fl <;> decide)
          have a10 := hcg1 10 4 (by cases fl <;> decide)
          have a8 := hcg1 8 2 (by cases fl <;> decide)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a5, a4, a2, a11, a10, a8] <;> assumption

end Chess.Reg
