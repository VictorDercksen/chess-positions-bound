import ChessSolve.Won.Region.RegFast

/-!
# Promotions with a free choice of the kinds

The opening ends in a position with pawns that are about to promote. Each promoted man may be
of any kind; the board is known in part, with the set of the possible kinds on each square.
-/

namespace Chess.WonRegion
open Chess.Low

variable {P : Position → Prop} {T : Tm}

theorem push1 (hP : QC P) (hT : T.ok = true) {b : Board} {A : Abs} {c : Color} {x y : Sq}
    {pr : Option Kind} (hx : b x = some ⟨c, .pawn⟩) (hm : Mem A (setSq b x none)) (hf : Free T b)
    (h1 : A y = 1) (hxy : x ≠ y) (h2 : T.sq y = false)
    (h3 : safeT T (aset A y (2 ^ cod (some ⟨c, pr.getD .pawn⟩))) = true)
    (h4 : geo (emp T A x y) c .pawn x y pr = true) (h : R P T b) :
    R P T (mv b x y ⟨c, pr.getD .pawn⟩) ∧ b y = none ∧
      Mem (aset A y (2 ^ cod (some ⟨c, pr.getD .pawn⟩))) (mv b x y ⟨c, pr.getD .pawn⟩) := by
  have hy : b y = none := by
    have := hm.none h1
    simpa [setSq, Ne.symm hxy] using this
  have hm1 : Mem (aset A y (2 ^ cod (some ⟨c, pr.getD .pawn⟩))) (mv b x y ⟨c, pr.getD .pawn⟩) :=
    hm.set (by simp [Nat.testBit_two_pow_self])
  refine ⟨?_, hy, hm1⟩
  refine R.move (f := emp T A x y) hP hT hf (safeT_ks h3 hm1) hx hy h2 ?_ h4 h
  intro s hs
  simp only [emp] at hs
  split at hs
  · rename_i h7
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at h7
    have := hm.none h7.1.1.1
    simp only [setSq, h7.1.2, ite_false] at this
    exact ⟨this, h7.1.1.2⟩
  · cases hs

/-- A pawn of colour `c` goes from `x` to `y` and becomes `pr`. `N` is the board, `N'` the board
after the move. -/
noncomputable def pushN (K : Ks) (T : Tm) (N N' : Nat) (c : Color) (x y : Sq) (pr : Option Kind) : Bool :=
  Nat.beq (fldN N x.val) (2 ^ pc c .pawn) && x != y && force (asetN N x.val 1) fun N1 =>
    Nat.beq (fldN N1 y.val) 1 && !T.sq y &&
    geo (emp T (ofN N1) x y) c .pawn x y pr &&
    force (asetN N1 y.val (2 ^ pc c (pr.getD .pawn))) fun N2 => safeTN K T N2 && Nat.beq N2 N'

/-- The state: the board is known in part and occurs with all places of the tempo men. -/
structure Kn (P : Position → Prop) (T : Tm) (N : Nat) (b : Board) : Prop where
  r : R P T b
  mem : Mem (ofN N) b
  free : Free T b
  ks : KS T b

theorem Mem.single {A : Abs} {b : Board} (h : Mem A b) {s : Sq} {p : Piece}
    (hs : A s = 2 ^ cod (some p)) : b s = some p := mask_eq h hs

theorem mv_cg {b : Board} {x y : Sq} {p q : Piece} (hx : b x = some p) (hy : b y = none)
    (g : Nat → Bool) (h0 : g 0 = false) :
    cg (mv b x y q) g allSq + (if g (ccod (some p) x) then 1 else 0) =
      cg b g allSq + (if g (ccod (some q) y) then 1 else 0) := by
  have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
  have e0 : ∀ s, ccod none s = 0 := fun s => by simp [ccod, cod, isB]
  -- the board without the man
  have h1 : cg b g allSq = cg (setSq b x none) g allSq + (if g (ccod (some p) x) then 1 else 0) := by
    split
    · rename_i h
      refine countP_new nodup_all (mem_all x) ?_ ?_ ?_
      · simp [setSq, e0, h0]
      · rw [hx]; exact h
      · intro t _ ht; simp [setSq, ht]
    · rename_i h
      rw [Nat.add_zero]
      apply List.countP_congr
      intro t _
      by_cases ht : t = x
      · subst ht; simp [setSq, hx, e0, h0, h]
      · simp [setSq, ht]
  have h2 : cg (mv b x y q) g allSq =
      cg (setSq b x none) g allSq + (if g (ccod (some q) y) then 1 else 0) := by
    split
    · rename_i h
      refine countP_new nodup_all (mem_all y) ?_ ?_ ?_
      · simp [setSq, hy, e0, h0]
      · simp only [mv, setSq, ite_true]; exact h
      · intro t _ ht; simp [mv, setSq, ht]
    · rename_i h
      rw [Nat.add_zero]
      apply List.countP_congr
      intro t _
      by_cases ht : t = y
      · subst ht; simp [mv, setSq, Ne.symm hxy, hy, e0, h0, h]
      · simp [mv, setSq, ht]
  omega

theorem pushN_sound (hP : QC P) (hT : T.ok = true) {K : Ks} {N N' : Nat} {c : Color} {x y : Sq}
    {pr : Option Kind} (h : pushN K T N N' c x y pr = true) {b : Board} (hb : Kn P T N b) :
    ∃ b', Kn P T N' b' ∧ ∀ g : Nat → Bool, g 0 = false → g (pc c .pawn) = false →
      cg b' g allSq = cg b g allSq + (if g (ccod (some ⟨c, pr.getD .pawn⟩) y) then 1 else 0) := by
  simp only [pushN, Bool.and_eq_true, force_eq, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, h6, h7⟩ := h
  have hx : b x = some ⟨c, .pawn⟩ := hb.mem.single (Nat.eq_of_beq_eq_true h1)
  have hm : Mem (ofN (asetN N x.val 1)) (setSq b x none) := by
    rw [ofN_aset _ _ (by decide)]; exact setSq_mem hb.mem
  have h6 := safeTN_sound h6
  have h7 := Nat.eq_of_beq_eq_true h7
  have e : ofN N' = aset (ofN (asetN N x.val 1)) y (2 ^ cod (some ⟨c, pr.getD .pawn⟩)) := by
    rw [← h7, ofN_aset _ _ (pow_pc_lt _ _)]; rfl
  rw [h7, e] at h6
  obtain ⟨g1, g2, g3⟩ := push1 hP hT hx hm hb.free (Nat.eq_of_beq_eq_true h3) h2 h4 h6 h5 hb.r
  refine ⟨_, ⟨g1, by rw [e]; exact g3, safeT_free h6 g3, safeT_ks h6 g3⟩, fun g h0 hp => ?_⟩
  have := mv_cg (q := ⟨c, pr.getD .pawn⟩) hx g2 g h0
  have e2 : ccod (some ⟨c, .pawn⟩) x = pc c .pawn := by cases c <;> rfl
  rw [e2, hp] at this
  simpa using this

/-- A pawn move that promotes to any of the four kinds, and the way of the new man. -/
noncomputable def proN (K : Ks) (T : Tm) (N N' : Nat) (c : Color) (x y : Sq) (pt : Kind → List Sq)
    (k : Kind) : Bool :=
  isPromo (some k) && force (asetN N x.val 1) fun N1 =>
    pushN K T N (asetN N1 y.val (2 ^ pc c k)) c x y (some k) && goN K T N1 ⟨c, k⟩ y (pt k) &&
    (!isB (some ⟨c, k⟩) || dk y == dk (lastD y (pt k))) &&
    force (asetN N1 (lastD y (pt k)).val (2 ^ pc c k)) fun N2 => Nat.beq (Nat.land N2 N') N2

theorem Mem.sub {N N' : Nat} {b : Board} (h : Mem (ofN N) b) (hs : Nat.land N N' = N) :
    Mem (ofN N') b := by
  intro s
  have hc : cod (b s) < 16 := Nat.lt_trans (cod_lt _) (by decide)
  have h1 := h s
  rw [ofN_bit _ _ hc] at h1 ⊢
  have : (N &&& N').testBit (16 * s.val + cod (b s)) = true := by
    rw [show N &&& N' = N from hs]; exact h1
  rw [Nat.testBit_and, Bool.and_eq_true] at this
  exact this.2

theorem proN_sound (hP : QC P) (hT : T.ok = true) {K : Ks} {N N' : Nat} {c : Color} {x y : Sq}
    {pt : Kind → List Sq} {k : Kind} (h : proN K T N N' c x y pt k = true) {b : Board}
    (hb : Kn P T N b) :
    ∃ b', Kn P T N' b' ∧ ∀ g : Nat → Bool, g 0 = false → g (pc c .pawn) = false →
      cg b' g allSq = cg b g allSq + (if g (ccod (some ⟨c, k⟩) y) then 1 else 0) := by
  simp only [proN, Bool.and_eq_true, force_eq] at h
  obtain ⟨-, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' := h1
  simp only [pushN, Bool.and_eq_true, force_eq, bne_iff_ne, Bool.not_eq_true'] at h1'
  obtain ⟨⟨-, hxy⟩, ⟨⟨k3, k4⟩, -⟩, -, -⟩ := h1'
  obtain ⟨b1, hb1, e1⟩ := pushN_sound hP hT h1 hb
  have k3 := Nat.eq_of_beq_eq_true k3
  have hy : b1 y = some ⟨c, k⟩ := by
    have := hb1.mem
    rw [ofN_aset _ _ (pow_pc_lt _ _)] at this
    exact this.single (by simp [aset, pc])
  have hm : Mem (ofN (asetN N x.val 1)) (setSq b1 y none) := by
    have := setSq_mem hb1.mem (s := y)
    rw [ofN_aset _ _ (pow_pc_lt _ _)] at this
    have e : aset (aset (ofN (asetN N x.val 1)) y (2 ^ pc c k)) y 1 = ofN (asetN N x.val 1) := by
      funext s; simp only [aset]; split
      · subst_vars; exact k3.symm
      · rfl
    rwa [e] at this
  have hg := goB_sound hP hT hy hm hb1.ks hb1.free k4 k3 (goN_sound h2)
  generalize hz : lastD y (pt k) = z at hg h3 h4
  have hm2 : Mem (ofN (asetN (asetN N x.val 1) z.val (2 ^ pc c k))) (mv b1 y z ⟨c, k⟩) := by
    rw [ofN_aset _ _ (pow_pc_lt _ _)]
    exact hm.set (by simp [pc, Nat.testBit_two_pow_self])
  -- the last board of the way is safe
  have hsafe : KS T (mv b1 y z ⟨c, k⟩) ∧ Free T (mv b1 y z ⟨c, k⟩) := by
    have key : ∀ (l : List Sq) (y0 : Sq), goB T (ofN (asetN N x.val 1)) ⟨c, k⟩ y0 l = true →
        y0 = y ∨ safeT T (aset (ofN (asetN N x.val 1)) y0 (2 ^ cod (some ⟨c, k⟩))) = true →
        lastD y0 l = y ∨ safeT T (aset (ofN (asetN N x.val 1)) (lastD y0 l)
          (2 ^ cod (some ⟨c, k⟩))) = true := by
      intro l
      induction l with
      | nil => intro y0 _ h; exact h
      | cons y1 l ih =>
        intro y0 h _
        simp only [goB, Bool.and_eq_true] at h
        exact ih y1 h.2 (.inr h.1.1.1.2)
    rcases key _ _ (goN_sound h2) (.inl rfl) with h5 | h5
    · rw [hz] at h5; subst h5
      have : mv b1 z z ⟨c, k⟩ = b1 := by
        funext s; simp only [mv, setSq]; split
        · subst_vars; exact hy.symm
        · rfl
      rw [this]; exact ⟨hb1.ks, hb1.free⟩
    · rw [hz] at h5
      rw [ofN_aset _ _ (pow_pc_lt _ _)] at hm2
      exact ⟨safeT_ks h5 hm2, safeT_free h5 hm2⟩
  refine ⟨mv b1 y z ⟨c, k⟩, ⟨hg.mp hb1.r, hm2.sub (Nat.eq_of_beq_eq_true h4), hsafe.2, hsafe.1⟩,
    fun g h0 hp => ?_⟩
  have e1' := e1 g h0 hp
  simp only [Option.getD] at e1'
  rw [← e1']
  by_cases hzy : z = y
  · subst hzy
    have : mv b1 z z ⟨c, k⟩ = b1 := by
      funext s; simp only [mv, setSq]; split
      · subst_vars; exact hy.symm
      · rfl
    rw [this]
  · have hbz : b1 z = none := by
      have h5 : (ofN (asetN N x.val 1)) z = 1 := by
        have key : ∀ (l : List Sq) (y0 : Sq), goB T (ofN (asetN N x.val 1)) ⟨c, k⟩ y0 l = true →
            lastD y0 l = y0 ∨ (ofN (asetN N x.val 1)) (lastD y0 l) = 1 := by
          intro l
          induction l with
          | nil => intro y0 _; exact .inl rfl
          | cons y1 l ih =>
            intro y0 h
            simp only [goB, Bool.and_eq_true, beq_iff_eq] at h
            rcases ih y1 h.2 with h6 | h6
            · right; show ofN _ (lastD y1 l) = 1; rw [h6]; exact h.1.1.1.1.1
            · exact .inr h6
        rcases key _ _ (goN_sound h2) with h6 | h6
        · rw [hz] at h6; exact absurd h6 hzy
        · rw [hz] at h6; exact h6
      have := hm.none h5
      simpa [setSq, hzy] using this
    have := mv_cg (q := ⟨c, k⟩) hy hbz g h0
    have e : ccod (some ⟨c, k⟩) y = ccod (some ⟨c, k⟩) z := by
      apply ccod_same
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
      exact h3.symm
    rw [e] at this
    omega

/-! ## A list of promotions -/

/-- Colour, the squares of the pawn, the ways of the new men, the board before and after. First
come moves of the pawn without promotion. -/
structure Pro where
  c : Color
  x0 : Option (Sq × Nat)
  x : Sq
  y : Sq
  pt : Kind → List Sq
  N' : Nat

noncomputable def Pro.ok (K : Ks) (T : Tm) (N : Nat) (p : Pro) : Bool :=
  match p.x0 with
  | none => [Kind.knight, .bishop, .rook, .queen].all (proN K T N p.N' p.c p.x p.y p.pt)
  | some (z, N1) => pushN K T N N1 p.c z p.x none &&
      [Kind.knight, .bishop, .rook, .queen].all (proN K T N1 p.N' p.c p.x p.y p.pt)

/-- The numbers of the new men. -/
def newC (ps : List Pro) (ks : List Kind) : List Nat :=
  List.zipWith (fun (p : Pro) k => ccod (some ⟨p.c, k⟩) p.y) ps ks

theorem Pro.sound (hP : QC P) (hT : T.ok = true) {K : Ks} {N : Nat} {p : Pro}
    (h : p.ok K T N = true) {k : Kind} (hk : okK k = true) {b : Board} (hb : Kn P T N b) :
    ∃ b', Kn P T p.N' b' ∧ ∀ g : Nat → Bool, g 0 = false → g 1 = false → g 7 = false →
      cg b' g allSq = cg b g allSq + (if g (ccod (some ⟨p.c, k⟩) p.y) then 1 else 0) := by
  have hk' : k ∈ [Kind.knight, .bishop, .rook, .queen] := by cases k <;> simp_all [okK]
  have hgp : ∀ g : Nat → Bool, g 1 = false → g 7 = false → g (pc p.c .pawn) = false := by
    intro g h1 h7; cases p.c <;> assumption
  simp only [Pro.ok] at h
  split at h
  · obtain ⟨b1, h1, h2⟩ := proN_sound hP hT (List.all_eq_true.mp h k hk') hb
    exact ⟨b1, h1, fun g h0 h3 h4 => h2 g h0 (hgp g h3 h4)⟩
  · rename_i z N1 _
    simp only [Bool.and_eq_true] at h
    obtain ⟨b0, h3, h4⟩ := pushN_sound hP hT h.1 hb
    obtain ⟨b1, h1, h2⟩ := proN_sound hP hT (List.all_eq_true.mp h.2 k hk') h3
    refine ⟨b1, h1, fun g h0 h5 h6 => ?_⟩
    rw [h2 g h0 (hgp g h5 h6), h4 g h0 (hgp g h5 h6)]
    have : g (ccod (some ⟨p.c, .pawn⟩) p.x) = false := by
      have e : ccod (some ⟨p.c, .pawn⟩) p.x = pc p.c .pawn := by cases p.c <;> rfl
      rw [e]; exact hgp g h5 h6
    simp [this]

noncomputable def prosOK (K : Ks) (T : Tm) : Nat → List Pro → Bool
  | _, [] => true
  | N, p :: ps => p.ok K T N && prosOK K T p.N' ps

def lastN : Nat → List Pro → Nat
  | N, [] => N
  | _, p :: ps => lastN p.N' ps

theorem pros (hP : QC P) (hT : T.ok = true) {K : Ks} : ∀ {ps : List Pro} {N : Nat} {ks : List Kind}
    {b : Board}, prosOK K T N ps = true → ks.length = ps.length → (∀ k, k ∈ ks → okK k = true) →
    Kn P T N b → ∃ b', Kn P T (lastN N ps) b' ∧ ∀ g : Nat → Bool, g 0 = false → g 1 = false →
      g 7 = false → cg b' g allSq = cg b g allSq + (newC ps ks).countP g
  | [], N, ks, b, _, hl, _, hb => ⟨b, hb, fun g _ _ _ => by simp [newC]⟩
  | p :: ps, N, [], b, _, hl, _, _ => by cases hl
  | p :: ps, N, k :: ks, b, h, hl, hk, hb => by
    simp only [prosOK, Bool.and_eq_true] at h
    obtain ⟨b1, h1, h2⟩ := Pro.sound hP hT h.1 (hk k (by simp)) hb
    obtain ⟨b2, h3, h4⟩ := pros hP hT h.2 (by simpa using hl) (fun k h => hk k (by simp [h])) h1
    refine ⟨b2, h3, fun g h0 h5 h6 => ?_⟩
    rw [h4 g h0 h5 h6, h2 g h0 h5 h6]
    simp only [newC, List.zipWith_cons_cons, List.countP_cons]
    omega

end Chess.WonRegion
