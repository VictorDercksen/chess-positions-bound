import ChessBound.RegFam

/-!
# Openings as programs of quiet moves

After a short game with all captures, both sides have a tempo man. From then on the men move one
after the other, in any order: a program is a list of walks of known men, king walks, pawn
moves, promotions with all four kinds at once, and changes of the tempo men.
-/

namespace Chess.Reg
open Chess.Low

/-! ## King steps -/

def kst (x y : Sq) : Bool := kingDirs.any fun d => shift x d == some y

theorem kst_file : ∀ x : Sq, ∀ y : Sq, kst x y = true →
    (file x == 4 && file y == 6) = false ∧ (file x == 4 && file y == 2) = false := by decide +kernel

/-- `P` is closed under quiet king steps in positions without castling rights. -/
def QK (P : Position → Prop) : Prop :=
  ∀ (B : Board) (c : Color) (x y : Sq), P ⟨B, c, noC, none⟩ → B x = some ⟨c, .king⟩ → B y = none →
    kst x y = true → kingSafe (setSq (setSq B x none) y (some ⟨c, .king⟩)) c = true →
    P ⟨setSq (setSq B x none) y (some ⟨c, .king⟩), c.opp, noC, none⟩

theorem QK.reachable : QK Reachable := by
  intro B c x y hr hx hy hg hs
  have h1 : pseudoLegal ⟨B, c, noC, none⟩ ⟨x, y, none⟩ = true := by
    have hg : (kingDirs.any fun d => shift x d == some y) = true := hg
    simp [pseudoLegal, hx, hy, hg]
  have hf := kst_file x y hg
  have h2 : moveBoard ⟨B, c, noC, none⟩ ⟨x, y, none⟩ = setSq (setSq B x none) y (some ⟨c, .king⟩) := by
    simp only [moveBoard, hx]
    simp [hf.1, hf.2]
  have h3 : newEp ⟨B, c, noC, none⟩ ⟨x, y, none⟩ = none := by simp [newEp, hx]
  have := Reachable.step (m := ⟨x, y, none⟩) hr (by rw [legal, h1, h2]; exact hs)
  have e : apply ⟨B, c, noC, none⟩ ⟨x, y, none⟩ =
      ⟨setSq (setSq B x none) y (some ⟨c, .king⟩), c.opp, noC, none⟩ := by
    simp only [apply, h2, h3]
    simp [newCastling, noC]
  rwa [e] at this

variable {P : Position → Prop} {T : Tm}

theorem R.king (hP : QC P) (hK : QK P) (hT : T.ok = true) {b : Board} (hf : Free T b) {c : Color}
    {x y : Sq} (hb' : KS T (mv b x y ⟨c, .king⟩)) (hx : b x = some ⟨c, .king⟩) (hy : b y = none)
    (ty : T.sq y = false) (hg : kst x y = true) (h : R P T b) : R P T (mv b x y ⟨c, .king⟩) := by
  have tx : T.sq x = false := by
    cases e : T.sq x with
    | false => rfl
    | true => rw [hf x e] at hx; cases hx
  have hxy : x ≠ y := by rintro rfl; rw [hx] at hy; cases hy
  have hf' : Free T (mv b x y ⟨c, .king⟩) := by
    intro s hs
    have : s ≠ y := by rintro rfl; rw [ty] at hs; cases hs
    simp [mv, setSq, this, hf s hs]
  refine R.of_side hP hT hb' hf' c.opp fun u v => ?_
  have hu := T.w_sq u
  have hv := T.b_sq v
  have xu := sq_ne hu tx
  have xv := sq_ne hv tx
  have yu := sq_ne hu ty
  have yv := sq_ne hv ty
  have e : setSq (setSq (put T b u v) x none) y (some ⟨c, .king⟩) =
      put T (mv b x y ⟨c, .king⟩) u v := by
    funext s
    simp only [put, setSq, mv]
    by_cases a1 : s = y
    · subst a1; simp [yu, yv]
    · by_cases a2 : s = x
      · subst a2; simp [hxy, xu, xv]
      · simp [a1, a2]
  have := hK (put T b u v) c x y (h u v c) (by simp [put, setSq, xu, xv, hx])
    (by simp [put, setSq, yu, yv, hy]) hg (by rw [e]; exact hb' u v c)
  rwa [e] at this

/-! ## Walks -/

/-- The numbers of the men are the same. -/
def Eqc (b b' : Board) : Prop := ∀ g : Nat → Bool, g 0 = false → cg b' g allSq = cg b g allSq

theorem mv_self {b : Board} {x : Sq} {p : Piece} (hx : b x = some p) : mv b x x p = b := by
  funext s; simp only [mv, setSq]; split
  · subst_vars; exact hx.symm
  · rfl

theorem mv_mv {b : Board} {x y z : Sq} {p : Piece} (hy : b y = none) (hxy : x ≠ y) :
    mv (mv b x y p) y z p = mv b x z p := by
  funext s
  simp only [mv, setSq]
  by_cases h1 : s = z
  · simp [h1]
  · by_cases h2 : s = y
    · subst h2; simp [h1, hy]
    · simp [h1, h2]

/-- A known man that is no king walks over the squares of a list. -/
noncomputable def walkN (K : Ks) (T : Tm) (N : Nat) (p : Piece) (x : Sq) (l : List Sq) : Bool :=
  Nat.beq (fldN N x.val) (2 ^ cod (some p)) && (!isB (some p) || dk x == dk (lastD x l)) &&
    goN K T (asetN N x.val 1) p x l

noncomputable def putN (N : Nat) (x y : Sq) (p : Piece) : Nat :=
  asetN (asetN N x.val 1) y.val (2 ^ cod (some p))

theorem walk_sound (hP : QC P) (hT : T.ok = true) {K : Ks} {N : Nat} {p : Piece} {x : Sq} {l : List Sq}
    (h : walkN K T N p x l = true) {b : Board} (hb : Kn P T N b) :
    ∃ b', Kn P T (putN N x (lastD x l) p) b' ∧ Eqc b b' := by
  simp only [walkN, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hx : b x = some p := hb.mem.single (Nat.eq_of_beq_eq_true h1)
  have hm : Mem (ofN (asetN N x.val 1)) (setSq b x none) := by
    rw [ofN_aset _ _ (by decide)]; exact setSq_mem hb.mem
  have tx : T.sq x = false := by
    cases e : T.sq x with
    | false => rfl
    | true => rw [hb.free x e] at hx; cases hx
  have hA : ofN (asetN N x.val 1) x = 1 := by rw [ofN_aset _ _ (by decide)]; simp [aset]
  have h3 := goN_sound h3
  have hg := goB_sound hP hT hx hm hb.ks hb.free tx hA h3
  generalize hz : lastD x l = z at hg h2 ⊢
  have hm2 : Mem (ofN (putN N x z p)) (mv b x z p) := by
    rw [putN, ofN_aset _ _ (pow_cod_lt _)]
    exact hm.set (by simp [Nat.testBit_two_pow_self])
  have key : ∀ (l : List Sq) (y0 : Sq), goB T (ofN (asetN N x.val 1)) p y0 l = true →
      lastD y0 l = y0 ∨ ((ofN (asetN N x.val 1)) (lastD y0 l) = 1 ∧
        safeT T (aset (ofN (asetN N x.val 1)) (lastD y0 l) (2 ^ cod (some p))) = true) := by
    intro l
    induction l with
    | nil => intro y0 _; exact .inl rfl
    | cons y1 l ih =>
      intro y0 h
      simp only [goB, Bool.and_eq_true, beq_iff_eq] at h
      rcases ih y1 h.2 with h6 | h6
      · right; show ofN _ (lastD y1 l) = 1 ∧ safeT T (aset _ (lastD y1 l) _) = true
        rw [h6]; exact ⟨h.1.1.1.1.1, h.1.1.1.2⟩
      · exact .inr h6
  by_cases hzx : z = x
  · subst hzx
    rw [mv_self hx] at hm2
    exact ⟨b, ⟨hb.r, hm2, hb.free, hb.ks⟩, fun _ _ => rfl⟩
  · rcases key _ _ h3 with h5 | ⟨h5, h6⟩
    · rw [hz] at h5; exact absurd h5 hzx
    rw [hz] at h5 h6
    have hsafe := hm2
    rw [putN, ofN_aset _ _ (pow_cod_lt _)] at hsafe
    refine ⟨mv b x z p, ⟨hg.mp hb.r, hm2, safeT_free h6 hsafe, safeT_ks h6 hsafe⟩, fun g h0 => ?_⟩
    have hbz : b z = none := by
      have := hm.none h5
      simpa [setSq, hzx] using this
    have e1 := mv_cg (q := p) hx hbz g h0
    have e2 : ccod (some p) x = ccod (some p) z := by
      apply ccod_same
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
      exact h2.symm
    rw [e2] at e1
    omega

def kup (K : Ks) (c : Color) (y : Sq) : Ks := match c with | .white => (y, K.2) | .black => (K.1, y)

/-- A king walks. -/
noncomputable def kgoN (T : Tm) (N1 : Nat) (c : Color) (l : List Sq) : Sq → Ks → Bool :=
  List.rec (motive := fun _ => Sq → Ks → Bool) (fun _ _ => true) (fun y _ ih x K =>
    Nat.beq (fldN N1 y.val) 1 && !T.sq y && kst x y &&
    (force (asetN N1 y.val (2 ^ pc c .king)) fun N2 => safeTN (kup K c y) T N2) && ih y (kup K c y)) l

theorem king_sound (hP : QC P) (hK : QK P) (hT : T.ok = true) {c : Color} {N1 : Nat} : ∀ {l : List Sq} {x : Sq}
    {K : Ks} {b : Board}, kgoN T N1 c l x K = true → b x = some ⟨c, .king⟩ →
    Mem (ofN N1) (setSq b x none) → R P T b → Free T b → KS T b →
    ∃ b', b' = mv b x (lastD x l) ⟨c, .king⟩ ∧ R P T b' ∧ Free T b' ∧ KS T b' ∧
      (lastD x l = x ∨ b (lastD x l) = none)
  | [], x, K, b, _, hx, _, h1, h2, h3 => ⟨b, (mv_self hx).symm, h1, h2, h3, .inl rfl⟩
  | y :: l, x, K, b, h, hx, hm, h1, h2, h3 => by
    have e : kgoN T N1 c (y :: l) x K = (Nat.beq (fldN N1 y.val) 1 && !T.sq y && kst x y &&
      (force (asetN N1 y.val (2 ^ pc c .king)) fun N2 => safeTN (kup K c y) T N2) &&
      kgoN T N1 c l y (kup K c y)) := rfl
    rw [e] at h
    simp only [Bool.and_eq_true, force_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
    have a4 := safeTN_sound a4
    rw [ofN_aset _ _ (pow_pc_lt _ _)] at a4
    by_cases hxy : x = y
    · subst hxy
      show ∃ b', b' = mv b x (lastD x l) ⟨c, .king⟩ ∧ _ ∧ _ ∧ _ ∧ (lastD x l = x ∨ b (lastD x l) = none)
      exact king_sound (l := l) hP hK hT a5 hx hm h1 h2 h3
    have hy : b y = none := by
      have := hm.none (Nat.eq_of_beq_eq_true a1)
      simpa [setSq, Ne.symm hxy] using this
    have hm1 : Mem (aset (ofN N1) y (2 ^ pc c .king)) (mv b x y ⟨c, .king⟩) :=
      hm.set (by simp [pc, Nat.testBit_two_pow_self])
    have k3 := safeT_ks a4 hm1
    have k2 := safeT_free a4 hm1
    have k1 := R.king hP hK hT h2 k3 hx hy a2 a3 h1
    have e0 : setSq (mv b x y ⟨c, .king⟩) y none = setSq b x none := by
      funext s
      simp only [mv, setSq]
      by_cases h7 : s = y
      · subst h7; simp [hy]
      · simp [h7]
    obtain ⟨b', r1, r2, r3, r4, r5⟩ := king_sound (x := y) (b := mv b x y ⟨c, .king⟩) hP hK hT a5
      (by simp [mv, setSq]) (by rw [e0]; exact hm) k1 k2 k3
    refine ⟨b', by rw [r1, mv_mv hy hxy]; rfl, r2, r3, r4, ?_⟩
    show lastD y l = x ∨ b (lastD y l) = none
    rcases r5 with r5 | r5
    · rw [r5]; exact .inr hy
    · by_cases h8 : lastD y l = x
      · exact .inl h8
      · right
        have h9 : lastD y l ≠ y := by
          intro h; rw [h] at r5; simp [mv, setSq] at r5
        simpa [mv, setSq, h8, h9] using r5

noncomputable def kwalkN (K : Ks) (T : Tm) (N : Nat) (c : Color) (x : Sq) (l : List Sq) : Bool :=
  Nat.beq (fldN N x.val) (2 ^ pc c .king) && kgoN T (asetN N x.val 1) c l x K

theorem kwalk_sound (hP : QC P) (hK : QK P) (hT : T.ok = true) {K : Ks} {N : Nat} {c : Color} {x : Sq}
    {l : List Sq} (h : kwalkN K T N c x l = true) {b : Board} (hb : Kn P T N b) :
    ∃ b', Kn P T (putN N x (lastD x l) ⟨c, .king⟩) b' ∧ Eqc b b' := by
  simp only [kwalkN, Bool.and_eq_true] at h
  have hx : b x = some ⟨c, .king⟩ := hb.mem.single (Nat.eq_of_beq_eq_true h.1)
  have hm : Mem (ofN (asetN N x.val 1)) (setSq b x none) := by
    rw [ofN_aset _ _ (by decide)]; exact setSq_mem hb.mem
  obtain ⟨b', r1, r2, r3, r4, r5⟩ := king_sound hP hK hT h.2 hx hm hb.r hb.free hb.ks
  refine ⟨b', ⟨r2, ?_, r3, r4⟩, fun g h0 => ?_⟩
  · rw [r1, putN, ofN_aset _ _ (pow_cod_lt _)]
    exact hm.set (by simp [Nat.testBit_two_pow_self])
  · rcases r5 with r5 | r5
    · rw [r1, r5, mv_self hx]
    · have := mv_cg (q := ⟨c, .king⟩) hx r5 g h0
      have e : ∀ s, ccod (some ⟨c, .king⟩) s = pc c .king := by intro s; cases c <;> rfl
      rw [e, e] at this
      rw [r1]; omega

/-- A man of any of the four kinds walks, each kind on its own way. -/
noncomputable def gwN (K : Ks) (T : Tm) (N N' : Nat) (c : Color) (x : Sq) (pt : Kind → List Sq) : Bool :=
  Nat.beq (fldN N x.val) (2 ^ pc c .knight + 2 ^ pc c .bishop + 2 ^ pc c .rook + 2 ^ pc c .queen) &&
  [Kind.knight, .bishop, .rook, .queen].all fun k => force (asetN N x.val (2 ^ pc c k)) fun N1 =>
    walkN K T N1 ⟨c, k⟩ x (pt k) &&
    force (putN N1 x (lastD x (pt k)) ⟨c, k⟩) fun N2 => Nat.beq (Nat.land N2 N') N2

theorem gw_sound (hP : QC P) (hT : T.ok = true) {K : Ks} {N N' : Nat} {c : Color} {x : Sq}
    {pt : Kind → List Sq} (h : gwN K T N N' c x pt = true) {b : Board} (hb : Kn P T N b) :
    ∃ b', Kn P T N' b' ∧ Eqc b b' := by
  simp only [gwN, Bool.and_eq_true, List.all_eq_true, force_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : ofN N x = _ := Nat.eq_of_beq_eq_true h1
  have hx := hb.mem x
  rw [h1] at hx
  have : ∃ k, k ∈ [Kind.knight, .bishop, .rook, .queen] ∧ b x = some ⟨c, k⟩ := by
    cases hp : b x with
    | none => rw [hp] at hx; cases c <;> exact absurd hx (by decide)
    | some p =>
      obtain ⟨c', k⟩ := p
      rw [hp] at hx
      cases c <;> cases c' <;> cases k <;>
        first | exact absurd hx (by decide) | exact ⟨.knight, by simp, rfl⟩ | exact ⟨.bishop, by simp, rfl⟩ |
          exact ⟨.rook, by simp, rfl⟩ | exact ⟨.queen, by simp, rfl⟩
  obtain ⟨k, hk, hp⟩ := this
  have h3 := h2 k hk
  have hm : Mem (ofN (asetN N x.val (2 ^ pc c k))) b := by
    rw [ofN_aset _ _ (pow_pc_lt _ _)]
    intro s
    simp only [aset]
    split
    · rename_i e; rw [e, hp]; exact Nat.testBit_two_pow_self
    · exact hb.mem s
  obtain ⟨b', k1, k2⟩ := walk_sound hP hT h3.1 ⟨hb.r, hm, hb.free, hb.ks⟩
  exact ⟨b', ⟨k1.r, k1.mem.sub (Nat.eq_of_beq_eq_true h3.2), k1.free, k1.ks⟩, k2⟩

/-! ## Programs -/

inductive Ins where
  | go (p : Piece) (x : Sq) (l : List Sq)
  | kg (c : Color) (x : Sq) (l : List Sq)
  | pu (c : Color) (x y : Sq)
  | pr (p : Pro)
  | tm (T' : Tm)
  | gw (c : Color) (x : Sq) (pt : Kind → List Sq) (N' : Nat)

/-- The packed board with the tempo men on their first squares. -/
noncomputable def allN (T : Tm) (N : Nat) : Nat :=
  asetN (asetN N T.a.val (2 ^ pc .white T.ka)) T.c.val (2 ^ pc .black T.kc)

noncomputable def tmN (K : Ks) (T T' : Tm) (N : Nat) (k : Nat → Bool) : Bool :=
  T'.ok && force (allN T N) fun NF => Nat.beq (fldN NF T'.a.val) (2 ^ pc .white T'.ka) &&
    Nat.beq (fldN NF T'.c.val) (2 ^ pc .black T'.kc) && Nat.beq (fldN NF T'.a'.val) 1 &&
    Nat.beq (fldN NF T'.c'.val) 1 &&
    force (asetN (asetN NF T'.a.val 1) T'.c.val 1) fun N2 => safeTN K T' N2 && k N2

def Tm.eqb (T T' : Tm) : Bool :=
  T.a == T'.a && T.a' == T'.a' && T.c == T'.c && T.c' == T'.c' && T.ka == T'.ka && T.kc == T'.kc

theorem Tm.eq_of {T T' : Tm} (h : T.eqb T' = true) : T = T' := by
  simp only [Tm.eqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  cases T; cases T'; simp_all

noncomputable def prg (T9 : Tm) (N9 : Nat) (l : List Ins) : Ks → Tm → Nat → Bool :=
  List.rec (motive := fun _ => Ks → Tm → Nat → Bool) (fun _ T N => Nat.beq N N9 && T.eqb T9)
    (fun i _ ih K T N => match i with
      | .go p x l => walkN K T N p x l && force (putN N x (lastD x l) p) (ih K T)
      | .kg c x l => kwalkN K T N c x l && force (putN N x (lastD x l) ⟨c, .king⟩) (ih (kup K c (lastD x l)) T)
      | .pu c x y => force (putN N x y ⟨c, .pawn⟩) fun N' => pushN K T N N' c x y none && ih K T N'
      | .pr p => p.ok K T N && ih K T p.N'
      | .tm T' => tmN K T T' N (ih K T')
      | .gw c x pt N' => gwN K T N N' c x pt && ih K T N') l

/-- The promotions of a program. -/
def prs : List Ins → List Pro
  | [] => []
  | .pr p :: l => p :: prs l
  | .go .. :: l | .kg .. :: l | .pu .. :: l | .tm _ :: l | .gw .. :: l => prs l

/-- What a program does. -/
def Rel (P : Position → Prop) (T : Tm) (N : Nat) (T' : Tm) (N' : Nat) (ps : List Pro) : Prop :=
  ∀ b, T.ok = true → Kn P T N b → ∀ ks : List Kind, ks.length = ps.length → (∀ k, k ∈ ks → okK k = true) →
    T'.ok = true ∧ ∃ b', Kn P T' N' b' ∧ ∀ g : Nat → Bool, g 0 = false → g 1 = false → g 7 = false →
      cg (put T' b' false false) g allSq = cg (put T b false false) g allSq + (newC ps ks).countP g

theorem put_cg (hT : T.ok = true) {b b' : Board} (h : Free T b) (h' : Free T b') {g : Nat → Bool} (h0 : g 0 = false)
    {d : Nat} (hd : cg b' g allSq = cg b g allSq + d) :
    cg (put T b' false false) g allSq = cg (put T b false false) g allSq + d := by
  have hne := (T.facts hT).1.2.2.1
  have e1 := strip_cg (Has.put h hT) hne g h0
  have e2 := strip_cg (Has.put h' hT) hne g h0
  rw [strip_put h hne] at e1
  rw [strip_put h' hne] at e2
  omega

theorem Rel.trans {T T' T'' : Tm} {N N' N'' : Nat} {ps ps' : List Pro} (h : Rel P T N T' N' ps)
    (h' : Rel P T' N' T'' N'' ps') : Rel P T N T'' N'' (ps ++ ps') := by
  intro b hT hb ks hl hk
  rw [List.length_append] at hl
  obtain ⟨o1, b1, k1, c1⟩ := h b hT hb (ks.take ps.length) (by simp; omega) fun k hk' => hk k (List.mem_of_mem_take hk')
  obtain ⟨o2, b2, k2, c2⟩ := h' b1 o1 k1 (ks.drop ps.length) (by simp; omega) fun k hk' => hk k (List.mem_of_mem_drop hk')
  refine ⟨o2, b2, k2, fun g h0 h1 h7 => ?_⟩
  have e : newC (ps ++ ps') ks = newC ps (ks.take ps.length) ++ newC ps' (ks.drop ps.length) := by
    simp only [newC]
    rw [← List.zipWith_append (by simp; omega), List.take_append_drop]
  rw [c2 g h0 h1 h7, c1 g h0 h1 h7, e, List.countP_append]
  omega

theorem Rel.of_eq (hstep : ∀ b, T.ok = true → Kn P T N b → ∃ b', Kn P T N' b' ∧ ∀ g : Nat → Bool, g 0 = false →
    g 1 = false → g 7 = false → cg b' g allSq = cg b g allSq) : Rel P T N T N' [] := by
  intro b hT hb ks hl _
  obtain ⟨b', h1, h2⟩ := hstep b hT hb
  refine ⟨hT, b', h1, fun g h0 h3 h7 => ?_⟩
  exact put_cg hT hb.free h1.free h0 (d := (newC [] ks).countP g) (by rw [h2 g h0 h3 h7]; simp [newC])

theorem prg_sound (hP : QC P) (hK : QK P) {T9 : Tm} {N9 : Nat} : ∀ {l : List Ins} {K : Ks} {T : Tm} {N : Nat},
    prg T9 N9 l K T N = true → Rel P T N T9 N9 (prs l)
  | [], K, T, N, h => by
    have h : (Nat.beq N N9 && T.eqb T9) = true := h
    rw [Bool.and_eq_true] at h
    rw [← Tm.eq_of h.2, ← Nat.eq_of_beq_eq_true h.1]
    exact Rel.of_eq fun b _ hb => ⟨b, hb, fun _ _ _ _ => rfl⟩
  | .go p x l :: r, K, T, N, h => by
    have h : (walkN K T N p x l && force (putN N x (lastD x l) p) (prg T9 N9 r K T)) = true := h
    rw [Bool.and_eq_true, force_eq] at h
    refine Rel.trans (Rel.of_eq fun b hT hb => ?_) (prg_sound hP hK h.2)
    obtain ⟨b', h1, h2⟩ := walk_sound hP hT h.1 hb
    exact ⟨b', h1, fun g h0 _ _ => h2 g h0⟩
  | .kg c x l :: r, K, T, N, h => by
    have h : (kwalkN K T N c x l && force (putN N x (lastD x l) ⟨c, .king⟩)
      (prg T9 N9 r (kup K c (lastD x l)) T)) = true := h
    rw [Bool.and_eq_true, force_eq] at h
    refine Rel.trans (Rel.of_eq fun b hT hb => ?_) (prg_sound hP hK h.2)
    obtain ⟨b', h1, h2⟩ := kwalk_sound hP hK hT h.1 hb
    exact ⟨b', h1, fun g h0 _ _ => h2 g h0⟩
  | .gw c x pt N' :: r, K, T, N, h => by
    have h : (gwN K T N N' c x pt && prg T9 N9 r K T N') = true := h
    rw [Bool.and_eq_true] at h
    refine Rel.trans (Rel.of_eq fun b hT hb => ?_) (prg_sound hP hK h.2)
    obtain ⟨b', h1, h2⟩ := gw_sound hP hT h.1 hb
    exact ⟨b', h1, fun g h0 _ _ => h2 g h0⟩
  | .pu c x y :: r, K, T, N, h => by
    have h : (force (putN N x y ⟨c, .pawn⟩) fun N' => pushN K T N N' c x y none && prg T9 N9 r K T N') = true := h
    rw [force_eq, Bool.and_eq_true] at h
    refine Rel.trans (Rel.of_eq fun b hT hb => ?_) (prg_sound hP hK h.2)
    have hp : ∀ g : Nat → Bool, g 1 = false → g 7 = false → g (pc c .pawn) = false := by
      intro g h1 h7; cases c <;> assumption
    obtain ⟨b', h1, h2⟩ := pushN_sound hP hT h.1 hb
    refine ⟨b', h1, fun g h0 h3 h7 => ?_⟩
    rw [h2 g h0 (hp g h3 h7)]
    have e : ccod (some ⟨c, (none : Option Kind).getD .pawn⟩) y = pc c .pawn := by cases c <;> rfl
    rw [e, hp g h3 h7]; rfl
  | .pr p :: r, K, T, N, h => by
    have h : (p.ok K T N && prg T9 N9 r K T p.N') = true := h
    rw [Bool.and_eq_true] at h
    refine Rel.trans (ps := [p]) (T' := T) (N' := p.N') ?_ (prg_sound hP hK h.2)
    intro b hT hb ks hl hk
    match ks, hl with
    | [k], _ =>
      obtain ⟨b', h1, h2⟩ := Pro.sound hP hT h.1 (hk k (by simp)) hb
      refine ⟨hT, b', h1, fun g h0 h3 h7 => ?_⟩
      refine put_cg hT hb.free h1.free h0 ?_
      rw [h2 g h0 h3 h7]; simp [newC, List.countP_cons]
  | .tm T' :: r, K, T, N, h => by
    have h : tmN K T T' N (prg T9 N9 r K T') = true := h
    simp only [tmN, Bool.and_eq_true, force_eq] at h
    obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := h
    refine Rel.trans (ps := []) (T' := T') (N' := _) ?_ (prg_sound hP hK h6)
    intro b hT hb ks hl _
    have hne := (T.facts hT).1.2.2.1
    have hne' := (T'.facts h0).1.2.2.1
    have H := Has.put hb.free hT
    have hst := strip_put hb.free hne
    generalize hF : put T b false false = F at H hst
    have hm : Mem (ofN (allN T N)) F := by
      rw [← hF, allN, ofN_aset _ _ (pow_pc_lt _ _), ofN_aset _ _ (pow_pc_lt _ _)]
      exact (hb.mem.set (by simp [pc, Nat.testBit_two_pow_self])).set (by simp [pc, Nat.testBit_two_pow_self])
    have H' : Has T' F := ⟨hm.single (Nat.eq_of_beq_eq_true h1), hm.single (Nat.eq_of_beq_eq_true h2),
      hm.none (Nat.eq_of_beq_eq_true h3), hm.none (Nat.eq_of_beq_eq_true h4)⟩
    have hm' : Mem (ofN (asetN (asetN (allN T N) T'.a.val 1) T'.c.val 1)) (strip T' F) := by
      rw [ofN_aset _ _ (by decide), ofN_aset _ _ (by decide)]
      exact setSq_mem (setSq_mem hm)
    have hs := safeTN_sound h5
    have r1 : RP P F := (RP_iff hP hT H (by rw [hst]; exact hb.ks) (by rw [hst]; exact hb.free)).mpr
      (by rw [hst]; exact hb.r)
    have r2 := (RP_iff hP h0 H' (safeT_ks hs hm') (safeT_free hs hm')).mp r1
    refine ⟨h0, strip T' F, ⟨r2, hm', safeT_free hs hm', safeT_ks hs hm'⟩, fun g _ _ _ => ?_⟩
    rw [put_strip H' hne']; simp [newC]

end Chess.Reg
