import ChessBound.LowGraph

/-!
# Checking the paths

A hop is checked once, for all boards of a level: the squares on the path are not decided
yet, and the men that could wait there are known to be gone. There are two forms: `hopOK`
when both kings are enclosed, and `boxOK` while the men next to the kings are put in place;
then the kings are tested against all men that may still be on their waiting squares.
-/

namespace Chess.Low

/-! ## Paths -/

/-- `e` tells which squares are empty, `sf` on which squares the man may stop.
The man starts as `k` on `x` and ends as `K` on `t`. -/
def walk (e : Sq → Bool) (sf : Kind → Sq → Bool) (c : Color) (K : Kind) (t : Sq) :
    Kind → Sq → List Sq → Bool
  | k, x, [] => k == K && x == t
  | k, x, y :: l =>
    let pr := if k == .pawn && rank y == lastRank c then some K else none
    e y && x != y && sf (pr.getD k) y &&
    geo (fun s => if e s && s != x then none else some ⟨.white, .pawn⟩) c k x y pr &&
    walk e sf c K t (pr.getD k) y l

theorem walk_R {T : Tmp} (hT : T.ok = true) {b : Board} (hf : Free T b)
    {e : Sq → Bool} (he : ∀ s, e s = true → b s = none ∧ T.sq s = false)
    {sf : Kind → Sq → Bool} {c : Color}
    (hs : ∀ k y, e y = true → sf k y = true → KS T (setSq b y (some ⟨c, k⟩))) {K : Kind}
    {t : Sq} : ∀ (l : List Sq) (k : Kind) (x : Sq), b x = none → T.sq x = false →
      sf k x = true → walk e sf c K t k x l = true → R T (setSq b x (some ⟨c, k⟩)) →
      R T (setSq b t (some ⟨c, K⟩)) ∧ sf K t = true
  | [], k, x, _, _, hn, hw, hr => by
    simp only [walk, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨hr, hn⟩
  | y :: l, k, x, hx, tx, hn, hw, hr => by
    simp only [walk, Bool.and_eq_true, bne_iff_ne] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
    obtain ⟨hy, ty⟩ := he y h1
    refine walk_R hT hf he hs l _ y hy ty h3 h5 ?_
    refine R.move hT hf (hs _ _ h1 h3) hx hy tx ty h2 ?_ h4 hr
    intro s hs
    have g : e s = true ∧ s ≠ x := by simpa using hs
    exact ⟨(he s g.1).1, g.2, (he s g.1).2⟩

/-! ## Bringing a waiting man -/

def rem : List Sq → Nat
  | [] => 0
  | z :: l => rem l ||| 2 ^ z.val

theorem rem_mem : ∀ {l : List Sq} {z : Sq}, (rem l).testBit z.val = true ↔ z ∈ l
  | [], z => by simp [rem]
  | e :: l, z => by
    simp only [rem, Nat.testBit_or, Bool.or_eq_true, rem_mem, List.mem_cons, Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact .inr h
      · exact .inl (Fin.ext h.symm)
    · rintro (h | h)
      · exact .inr (by rw [h])
      · exact .inl h

/-- Waiting squares that are not known to be empty. -/
def occ (h : Hop) (i : Nat) : List Tok → Nat
  | [] => 0
  | k :: l => if h.gone.testBit k.id && !h.here.testBit k.id && k.id != i then occ h i l
      else occ h i l ||| 2 ^ k.pos.val

theorem occ_mem {h : Hop} {i : Nat} : ∀ {K : List Tok} {z : Sq}, (occ h i K).testBit z.val = false →
    ∀ k ∈ K, k.pos = z → h.gone.testBit k.id = true ∧ h.here.testBit k.id = false ∧ k.id ≠ i
  | [], _, _, _, h, _ => by cases h
  | s0 :: S, z, h, s', hs, hz => by
    simp only [occ] at h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at g
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨g.1.1, g.1.2, g.2⟩
      · exact occ_mem h s' hs hz
    · simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at h
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [hz] at h
      · exact occ_mem h.1 s' hs hz

/-- The other men that wait on the square of `k` at some time are gone. -/
def alone (K : List Tok) (h : Hop) (k : Tok) : Bool :=
  K.all fun k' => k'.pos != k.pos || k'.id == k.id ||
    (h.gone.testBit k'.id && !h.here.testBit k'.id)

theorem alone_mem {K : List Tok} {h : Hop} {k : Tok} (ha : alone K h k = true) :
    ∀ k' ∈ K, k'.pos = k.pos → k'.id ≠ k.id →
      h.gone.testBit k'.id = true ∧ h.here.testBit k'.id = false := by
  intro k' hk' hp hn
  simp only [alone, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.not_eq_true'] at ha
  rcases ha k' hk' with (h | h) | h
  · exact (h hp).elim
  · exact (hn h).elim
  · exact h

def emp (t : Sq) (r b : Nat) (z : Sq) : Bool := z == t || (r.testBit z.val && !b.testBit z.val)

def toSq (n : Nat) : Sq := ⟨n % 64, Nat.mod_lt _ (by decide)⟩

/-- The part of the check that does not depend on the kings. -/
def wayOK (K : List Tok) (t : Sq) (l : List Sq) (a : Piece) (sf : Hop → Tok → Kind → Sq → Bool)
    (h : Hop) : Bool :=
  match K[h.i]? with
  | none => false
  | some k => alone K h k && k.man.color == a.color && (rem l).testBit k.pos.val && sf h k k.man.kind k.pos &&
      walk (emp t (rem l) (occ h k.id K)) (sf h k) a.color a.kind t k.man.kind k.pos (h.path.map toSq)

theorem deliver {SB SB' : Board → Prop} {T : Tmp} (hT : T.ok = true) {K : List Tok}
    (hK : toksOK T K = true) {t : Sq} {l : List Sq} (tt : T.sq t = false) (tl : t ∉ l)
    (hl : ∀ z ∈ l, T.sq z = false) {a : Piece} (hav : T.av t = true → a ≠ ⟨.black, .rook⟩)
    {sf : Hop → Tok → Kind → Sq → Bool} {h : Hop}
    (hw : wayOK K t l a sf h = true)
    (h1 : ∀ k ∈ K, ∀ U b, Inv SB T K (t :: l) U b → b t = none →
      U &&& (h.gone ||| h.here ||| 2 ^ k.id) = h.here ||| 2 ^ k.id → b k.pos = some k.man →
      k.pos ∈ l → k.man.color = a.color →
      (∀ kd y, (y = t ∨ y ∈ l) → setSq b k.pos none y = none → sf h k kd y = true →
        KS T (setSq (setSq b k.pos none) y (some ⟨a.color, kd⟩))) ∧
      (sf h k a.kind t = true → SB' (setSq (setSq b k.pos none) t (some a)))) :
    Works SB SB' T K t l a h := by
  intro k hk U b hI hbt hU
  have hkK : k ∈ K := List.mem_of_getElem? hk
  simp only [wayOK, hk, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨hal, hcol⟩, hrem⟩, hs0⟩, hwalk⟩ := hw
  have hal := alone_mem hal
  have hpos : k.pos ∈ l := rem_mem.mp hrem
  have hbit : ∀ i, (U &&& (h.gone ||| h.here ||| 2 ^ k.id)).testBit i =
      (h.here ||| 2 ^ k.id).testBit i := fun i => by rw [hU]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] at hbit
  have hUk : U.testBit k.id = true := by simpa using hbit k.id
  have hoth : ∀ k' ∈ K, k'.pos = k.pos → k'.id ≠ k.id → U.testBit k'.id = false := by
    intro k' hk' hp hn
    obtain ⟨u1, u2⟩ := hal k' hk' hp hn
    have := hbit k'.id
    simpa [u1, u2, Ne.symm hn] using this
  have hbs : b k.pos = some k.man := by
    rw [hI.rest k.pos (List.mem_cons_of_mem _ hpos)]
    exact cont_some hK hkK hUk hoth
  obtain ⟨hks, hsb⟩ := h1 k hkK U b hI hbt hU hbs hpos hcol
  have hne : t ≠ k.pos := by intro e; rw [e, hbs] at hbt; cases hbt
  have hf0 : Free T (setSq b k.pos none) := by
    intro z hz
    by_cases h : z = k.pos <;> simp [setSq, h, hI.free z hz]
  have heq : setSq (setSq b k.pos none) k.pos (some ⟨a.color, k.man.kind⟩) = b := by
    funext z
    by_cases h : z = k.pos <;> simp [setSq, h, hbs, ← hcol]
  have hemp : ∀ z, emp t (rem l) (occ h k.id K) z = true → (z = t ∨ z ∈ l) ∧
      setSq b k.pos none z = none ∧ T.sq z = false := by
    intro z hz
    simp only [emp, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hz
    rcases hz with rfl | ⟨h1, h2⟩
    · exact ⟨.inl rfl, by simp [setSq, hne, hbt], tt⟩
    · have hz2 := rem_mem.mp h1
      refine ⟨.inr hz2, ?_, hl z hz2⟩
      by_cases h : z = k.pos
      · simp [setSq, h]
      · simp only [setSq, h, ite_false]
        rw [hI.rest z (List.mem_cons_of_mem _ hz2)]
        apply cont_none
        intro k' hk' hz'
        obtain ⟨u1, u2, u3⟩ := occ_mem h2 k' hk' hz'
        have := hbit k'.id
        simpa [u1, u2, Ne.symm u3] using this
  obtain ⟨hr, hn⟩ := walk_R hT hf0 (fun s hs => (hemp s hs).2)
    (fun kd y hy hsf => hks kd y (hemp y hy).1 (hemp y hy).2.1 hsf) (h.path.map toSq) k.man.kind k.pos
    (by simp [setSq]) (hl _ hpos) hs0 hwalk (by rw [heq]; exact hI.reach)
  refine ⟨setSq (setSq b k.pos none) t (some a), ⟨hsb hn, ?_, ?_, hr, ?_⟩, ?_, ?_⟩
  · intro z hz
    have : z ≠ t := by rintro rfl; rw [tt] at hz; cases hz
    simp only [setSq, this, ite_false]
    exact hf0 z hz
  · intro z hz
    have hzt : z ≠ t := fun e => tl (e ▸ hz)
    simp only [setSq, hzt, ite_false]
    by_cases h : z = k.pos
    · simp only [h, ite_true]
      refine (cont_none fun k' hk' e => ?_).symm
      by_cases hn : k'.id = k.id
      · simp [Nat.testBit_xor, hUk, hn]
      · simp [Nat.testBit_xor, hoth k' hk' e hn, Ne.symm hn]
    · simp only [h, ite_false]
      rw [hI.rest z (List.mem_cons_of_mem _ hz)]
      apply cont_congr
      intro k' hk' e
      have : k.id ≠ k'.id := by
        rcases (toks_mem hK hkK).2.2.1 k' hk' with rfl | e'
        · exact (h e.symm).elim
        · exact e'
      simp [Nat.testBit_xor, this]
  · intro z ha1 ha2 ha3
    by_cases hz : z = t
    · rw [hz] at ha1 ⊢
      simpa [setSq] using hav ha1
    · have hzk : z ≠ k.pos := fun e => ha3 (e ▸ hpos)
      simpa [setSq, hz, hzk] using hI.av z ha1 ha2 (by simp [hz, ha3])
  · simp [setSq]
  · intro z hz hz'
    have : z ≠ k.pos := fun e => hz' (e ▸ hpos)
    simp [setSq, hz, this]

/-! ## Enclosed kings -/

def boxSq (z : Sq) : Bool :=
  z == 6 || z == 7 || z == 14 || z == 15 || z == 48 || z == 49 || z == 56 || z == 57

theorem Safe.remove {b : Board} (h : Safe b) {x : Sq} (hx : boxSq x = false) :
    Safe (setSq b x none) := by
  simp only [boxSq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
  have g : ∀ t q, t ≠ x → b t = some q → setSq b x none t = some q := by
    intro t q ht h; simp [setSq, ht, h]
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hx
  refine ⟨g _ _ a2.symm h.wk, ?_, ?_, ?_, g _ _ a7.symm h.bk, ?_, ?_, ?_, ?_⟩
  · exact h.w1.imp fun _ => g _ _ a1.symm
  · exact h.w2.imp fun _ => g _ _ a3.symm
  · exact h.w3.imp fun _ => g _ _ a4.symm
  · exact h.b1.imp fun _ => g _ _ a8.symm
  · exact h.b2.imp fun _ => g _ _ a5.symm
  · exact h.b3.imp fun _ => g _ _ a6.symm
  · intro s c k hs h7 h8
    by_cases e : s = x
    · subst e; simp [setSq] at hs
    · simp only [setSq, e, ite_false] at hs; exact h.ok s _ _ hs h7 h8

def hopOK (K : List Tok) (t : Sq) (l : List Sq) (a : Piece) (h : Hop) : Bool :=
  wayOK K t l a (fun _ _ => nk a.color) h

/-- The check of the squares of a level. -/
def listOK (T : Tmp) (l : List Sq) : Bool := l.all fun z => !T.sq z && !boxSq z

theorem works_safe {T : Tmp} (hT : T.ok = true) {K : List Tok} (hK : toksOK T K = true) {t : Sq}
    {l : List Sq} (tl : t ∉ l) (hl : listOK T (t :: l) = true) {a : Piece} {h : Hop}
    (hav : T.av t = true → a ≠ ⟨.black, .rook⟩)
    (hw : hopOK K t l a h = true) : Works Safe Safe T K t l a h := by
  simp only [listOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hl
  refine deliver hT hK (hl t List.mem_cons_self).1 tl
    (fun z hz => (hl z (List.mem_cons_of_mem _ hz)).1) hav hw ?_
  intro k _ U b hI hbt _ hbs hpos _
  have hb0 : Safe (setSq b k.pos none) := hI.safe.remove (hl _ (List.mem_cons_of_mem _ hpos)).2
  have hf0 : Free T (setSq b k.pos none) := by
    intro z hz
    by_cases h : z = k.pos <;> simp [setSq, h, hI.free z hz]
  constructor
  · intro kd y hy h0 hs
    refine (hb0.set h0 hs).ks hT ?_
    intro z hz
    have : z ≠ y := by
      rintro rfl
      rcases hy with rfl | hy
      · rw [(hl _ List.mem_cons_self).1] at hz; cases hz
      · rw [(hl _ (List.mem_cons_of_mem _ hy)).1] at hz; cases hz
    simp only [setSq, this, ite_false]
    exact hf0 z hz
  · intro hs
    have hne : t ≠ k.pos := by intro e; rw [e, hbs] at hbt; cases hbt
    exact hb0.set (by simp [setSq, hne, hbt]) hs

end Chess.Low
