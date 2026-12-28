import ChessBound.LowBox

/-!
# Fast path checks

The geometry of `Rules.lean` uses integer coordinates, which is slow in the kernel. Here the
same tests are done with tables of neighbour squares and plain numbers, and it is proved that
they imply the tests of `LowHop.lean`.
-/

namespace Chess.Low

/-! ## Tables: the next square in each direction (7 bits for each square, 64 = none) -/

def tE : Nat := 0x80fdf3d78edd3980ddb3568cd93180bd72d58ad529809d325488d121807cf1d386cd19805cb15284c911803c70d182c509801c305080c101
def tW : Nat := 0x7cf5e3b74e5c406cd5a3364c58405cb562b54a54404c9522344850403c74e1b3464c402c54a1324448401c3460b14244400c142030404040
def tN : Nat := 0x810204081020407ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c1628488
def tS : Nat := 0x6ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e18284060808081020408102040
def tNE : Nat := 0x8102040810204080fdf3d78edd3980ddb3568cd93180bd72d58ad529809d325488d121807cf1d386cd19805cb15284c911803c70d182c509
def tSE : Nat := 0x80ddb3568cd93180bd72d58ad529809d325488d121807cf1d386cd19805cb15284c911803c70d182c509801c305080c10181020408102040
def tNW : Nat := 0x810204081020407cf5e3b74e5c406cd5a3364c58405cb562b54a54404c9522344850403c74e1b3464c402c54a1324448401c3460b1424440
def tSW : Nat := 0x6cd5a3364c58405cb562b54a54404c9522344850403c74e1b3464c402c54a1324448401c3460b14244400c14203040404081020408102040
def tKn : Nat := 0x204000000000000010a0000000000000885000000000000044280000000000002214000000000000110a0000000000000805000000000000040200000000002000204000000000100010a0000000008800885000000000440044280000000022002214000000001100110a00000000080008050000000004000402000000004020002040000000a0100010a00000005088008850000000284400442800000014220022140000000a1100110a00000005080008050000000204000402000000004020002040000000a0100010a00000005088008850000000284400442800000014220022140000000a1100110a00000005080008050000000204000402000000004020002040000000a0100010a00000005088008850000000284400442800000014220022140000000a1100110a00000005080008050000000204000402000000004020002040000000a0100010a00000005088008850000000284400442800000014220022140000000a1100110a00000005080008050000000204000402000000004020002000000000a0100010000000005088008800000000284400440000000014220022000000000a1100110000000005080008000000000204000400000000004020000000000000a0100000000000005088000000000000284400000000000014220000000000000a110000000000000508000000000000020400

noncomputable def nx (tb z : Nat) : Nat := Nat.land (Nat.shiftRight tb (Nat.mul 7 z)) 127

def dirTab : List ((Int × Int) × Nat) :=
  [((1, 0), tE), ((-1, 0), tW), ((0, 1), tN), ((0, -1), tS),
   ((1, 1), tNE), ((1, -1), tSE), ((-1, 1), tNW), ((-1, -1), tSW)]

/-- The squares met from `z` with table `tb`. -/
noncomputable def chain (tb : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, z => if nx tb z < 64 then nx tb z :: chain tb n (nx tb z) else []

theorem chain_ray : ∀ p ∈ dirTab, ∀ x : Sq, (ray x p.1).map (·.val) = chain p.2 7 x.val := by
  decide +kernel

theorem ray_self : ∀ p ∈ dirTab, ∀ x : Sq, x ∉ ray x p.1 := by
  decide +kernel

theorem kn_tab : ∀ x : Sq, ∀ y : Sq, ((tKn >>> (64 * x.val)) % 2 ^ 64).testBit y.val = true →
    y ∈ knightDirs.filterMap (shift x) := by
  have : ∀ x : Sq, (tKn >>> (64 * x.val)) % 2 ^ 64 = rem (knightDirs.filterMap (shift x)) := by
    decide +kernel
  intro x y h
  rw [this] at h
  exact rem_mem.mp h

/-- From `z` in the direction of `tb` the square `y` is reached over squares of `E`. -/
noncomputable def slideF (E tb y : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih z => force (nx tb z) fun w =>
      bif Nat.beq w y then true else bif Nat.testBit E w then ih w else false) n

theorem slideF_sound {E tb : Nat} {y : Nat} (hy : y < 64) (hE : ∀ w, E.testBit w = true → w < 64) :
    ∀ n z, slideF E tb y n z = true → y ∈ chain tb n z ∧
      ∀ w ∈ (chain tb n z).takeWhile (· != y), E.testBit w = true
  | 0, _, h => by cases h
  | n + 1, z, h => by
    have h' : (bif Nat.beq (nx tb z) y then true else
        bif Nat.testBit E (nx tb z) then slideF E tb y n (nx tb z) else false) = true := by
      have : slideF E tb y (n + 1) z = force (nx tb z) fun w =>
        bif Nat.beq w y then true else bif Nat.testBit E w then slideF E tb y n w else false := rfl
      rwa [this, force_eq] at h
    rw [bif_beq] at h'
    simp only [chain]
    split at h'
    · rename_i e
      rw [e, ite_eq_left hy]
      simp
    · rename_i e
      cases hw : E.testBit (nx tb z) with
      | false => rw [hw] at h'; cases h'
      | true =>
        rw [hw] at h'
        obtain ⟨h1, h2⟩ := slideF_sound hy hE n _ h'
        rw [ite_eq_left (hE _ hw)]
        refine ⟨List.mem_cons_of_mem _ h1, ?_⟩
        intro w hw'
        rw [List.takeWhile_cons] at hw'
        have : (nx tb z != y) = true := by simpa using e
        rw [ite_eq_left this] at hw'
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact hw
        · exact h2 w hw'

theorem slide_ok {E : Nat} (hE : ∀ w, E.testBit w = true → w < 64) {x y : Sq}
    {p : (Int × Int) × Nat} (hp : p ∈ dirTab) (h : slideF E p.2 y.val 7 x.val = true) :
    (ray x p.1).contains y = true ∧ ∀ s ∈ (ray x p.1).takeWhile (· != y),
      E.testBit s.val = true ∧ s ≠ x := by
  obtain ⟨h1, h2⟩ := slideF_sound y.isLt hE 7 x.val h
  rw [← chain_ray p hp x] at h1 h2
  constructor
  · obtain ⟨z, hz, e⟩ := List.mem_map.mp h1
    rw [List.contains_iff_mem, ← Fin.ext e]; exact hz
  · intro s hs
    constructor
    · apply h2
      rw [List.takeWhile_map]
      refine List.mem_map.mpr ⟨s, ?_, rfl⟩
      have e : ((fun z : Nat => z != y.val) ∘ fun z : Sq => z.val) = fun z => z != y := by
        funext z
        rw [Bool.eq_iff_iff]
        simp [Fin.ext_iff]
      rwa [e]
    · rintro rfl
      exact ray_self p hp s (List.takeWhile_subset _ hs)

/-! ## One quiet move -/

/-- The table of the direction from `x` to `y` for a line of a rook. If they
are not on a line, any table is sound, because the square `y` is not reached. -/
noncomputable def rookTab (x y : Nat) : Nat :=
  bif Nat.beq (Nat.div x 8) (Nat.div y 8) then (bif Nat.blt x y then tE else tW)
  else bif Nat.beq (Nat.mod x 8) (Nat.mod y 8) then (bif Nat.blt x y then tN else tS) else tE

/-- The table of the direction from `x` to `y` for a line of a bishop. -/
noncomputable def bishTab (x y : Nat) : Nat :=
  bif Nat.blt x y then (bif Nat.blt (Nat.mod x 8) (Nat.mod y 8) then tNE else tNW)
  else (bif Nat.blt (Nat.mod x 8) (Nat.mod y 8) then tSE else tSW)

noncomputable def lineF (E tb x y : Nat) : Bool := force tb fun t => slideF E t y 7 x

noncomputable def geoF (E : Nat) (c : Color) (k : Kind) (x y : Nat) (pr : Option Kind) : Bool :=
  match k with
  | .pawn => (match c with
      | .white => Nat.beq (Nat.add x 8) y && (bif Nat.beq (Nat.div y 8) 7 then isPromo pr else pr.isNone)
      | .black => Nat.beq (Nat.add y 8) x && (bif Nat.beq (Nat.div y 8) 0 then isPromo pr else pr.isNone))
  | .knight => pr.isNone &&
      Nat.testBit (Nat.mod (Nat.shiftRight tKn (Nat.mul 64 x)) (Nat.pow 2 64)) y
  | .bishop => pr.isNone && lineF E (bishTab x y) x y
  | .rook => pr.isNone && lineF E (rookTab x y) x y
  | .queen => pr.isNone && (lineF E (rookTab x y) x y || lineF E (bishTab x y) x y)
  | .king => false

theorem line_ok {E : Nat} (hE : ∀ w, E.testBit w = true → w < 64) {x y : Sq} {tb : Nat}
    {ds : List (Int × Int)} (hd : ∃ d ∈ ds, (d, tb) ∈ dirTab)
    (h : lineF E tb x.val y.val = true) {f : Board}
    (hf : ∀ s, E.testBit s.val = true → s ≠ x → f s = none) : slideOk f ds x y = true := by
  rw [lineF, force_eq] at h
  obtain ⟨d, hd, ht⟩ := hd
  obtain ⟨h1, h2⟩ := slide_ok hE ht h
  simp only [slideOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨d, hd, h1, fun s hs => hf s (h2 s hs).1 (h2 s hs).2⟩

theorem rookTab_mem (x y : Nat) : ∃ d ∈ rookDirs, (d, rookTab x y) ∈ dirTab := by
  unfold rookTab
  cases Nat.beq (Nat.div x 8) (Nat.div y 8) <;> cases Nat.beq (Nat.mod x 8) (Nat.mod y 8) <;>
    cases Nat.blt x y
  all_goals
    simp only [Bool.cond_true, Bool.cond_false, dirTab, rookDirs, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
    simp

theorem bishTab_mem (x y : Nat) : ∃ d ∈ bishopDirs, (d, bishTab x y) ∈ dirTab := by
  unfold bishTab
  cases Nat.blt x y <;> cases Nat.blt (Nat.mod x 8) (Nat.mod y 8)
  all_goals
    simp only [Bool.cond_true, Bool.cond_false, dirTab, bishopDirs, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
    simp

theorem push_up : ∀ x y : Sq, x.val + 8 = y.val → shift x (0, 1) = some y := by decide +kernel
theorem push_down : ∀ x y : Sq, y.val + 8 = x.val → shift x (0, -1) = some y := by decide +kernel

theorem geoF_ok {E : Nat} (hE : ∀ w, E.testBit w = true → w < 64) {c : Color} {k : Kind} {x y : Sq}
    {pr : Option Kind} (h : geoF E c k x.val y.val pr = true) {f : Board}
    (hf : ∀ s, E.testBit s.val = true → s ≠ x → f s = none) : geo f c k x y pr = true := by
  have hn : ∀ {b : Bool}, (pr.isNone && b) = true → (pr == none) = true ∧ b = true := by
    intro b h
    rw [Bool.and_eq_true] at h
    exact ⟨by simpa using h.1, h.2⟩
  cases k with
  | king => cases h
  | pawn =>
    cases c
    · simp only [geoF, Bool.and_eq_true, bif_beq] at h
      have h1 := push_up x y (Nat.eq_of_beq_eq_true h.1)
      have h2 := h.2
      simp only [raw_div] at h2
      simp only [geo, Bool.and_eq_true, fwd, h1, beq_self_eq_true, and_true, rank, lastRank,
        beq_iff_eq]
      split at h2
      · rename_i e; simp [e, h2]
      · rename_i e; simp only [e, ite_false]; simpa using h2
    · simp only [geoF, Bool.and_eq_true, bif_beq] at h
      have h1 := push_down x y (Nat.eq_of_beq_eq_true h.1)
      have h2 := h.2
      simp only [raw_div] at h2
      simp only [geo, Bool.and_eq_true, fwd, h1, beq_self_eq_true, and_true, rank, lastRank,
        beq_iff_eq]
      split at h2
      · rename_i e; simp [e, h2]
      · rename_i e; simp only [e, ite_false]; simpa using h2
  | knight =>
    obtain ⟨h1, h2⟩ := hn h
    have h3 := kn_tab x y h2
    simp only [List.mem_filterMap] at h3
    simp only [geo, h1, Bool.true_and, List.any_eq_true, beq_iff_eq]
    exact h3
  | bishop =>
    obtain ⟨h1, h2⟩ := hn h
    simp only [geo, h1, Bool.true_and]
    exact line_ok hE (bishTab_mem _ _) h2 hf
  | rook =>
    obtain ⟨h1, h2⟩ := hn h
    simp only [geo, h1, Bool.true_and]
    exact line_ok hE (rookTab_mem _ _) h2 hf
  | queen =>
    obtain ⟨h1, h2⟩ := hn h
    simp only [geo, h1, Bool.true_and]
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · refine line_ok hE ?_ h2 hf
      obtain ⟨d, hd, h⟩ := rookTab_mem x.val y.val
      exact ⟨d, List.mem_append_left _ hd, h⟩
    · refine line_ok hE ?_ h2 hf
      obtain ⟨d, hd, h⟩ := bishTab_mem x.val y.val
      exact ⟨d, List.mem_append_right _ hd, h⟩

/-! ## Paths -/

def nkF (c : Color) (k : Kind) (y : Nat) : Bool :=
  match k with
  | .king => false
  | .knight => (match c with
    | .white => !(Nat.beq y 50 || Nat.beq y 41)
    | .black => !(Nat.beq y 13 || Nat.beq y 22))
  | _ => true

theorem nkF_eq (c : Color) (k : Kind) (y : Sq) : nkF c k y.val = nk c k y := by
  cases c <;> cases k <;> first | rfl | (revert y; decide +kernel)

def last (c : Color) (y : Nat) : Bool :=
  match c with
  | .white => Nat.beq (Nat.div y 8) 7
  | .black => Nat.beq (Nat.div y 8) 0

noncomputable def walkF (E : Nat) (c : Color) (K : Kind) (t : Nat) : List Nat → Kind → Nat → Bool :=
  List.rec (motive := fun _ => Kind → Nat → Bool) (fun k x => k == K && Nat.beq x t)
    (fun y _ ih k x => Nat.testBit E y && !Nat.beq x y &&
      match k with
      | .pawn => (bif last c y then nkF c K y && geoF E c .pawn x y (some K) && ih K y
          else geoF E c .pawn x y none && ih .pawn y)
      | k => nkF c k y && geoF E c k x y none && ih k y)

theorem walkF_ok {E : Nat} (hE : ∀ w, E.testBit w = true → w < 64) {e : Sq → Bool}
    (he : ∀ s : Sq, E.testBit s.val = e s) {c : Color} {K : Kind} {t : Sq} :
    ∀ (l : List Nat) (k : Kind) (x : Sq), walkF E c K t.val l k x.val = true →
      walk e (nk c) c K t k x (l.map toSq) = true
  | [], k, x, h => by
    have h : (k == K && Nat.beq x.val t.val) = true := h
    rw [Bool.and_eq_true] at h
    simp only [List.map_nil, walk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by simpa using h.1, Fin.ext (Nat.eq_of_beq_eq_true h.2)⟩
  | y :: l, k, x, h => by
    have h' : (Nat.testBit E y && !Nat.beq x.val y &&
      match (generalizing := false) k with
      | .pawn => (bif last c y then nkF c K y && geoF E c .pawn x.val y (some K) &&
            walkF E c K t.val l K y
          else geoF E c .pawn x.val y none && walkF E c K t.val l .pawn y)
      | k => nkF c k y && geoF E c k x.val y none && walkF E c K t.val l k y) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    have hy := hE y h1
    have ey : (toSq y).val = y := Nat.mod_eq_of_lt hy
    have hxy : x ≠ toSq y := by
      intro e
      rw [e, ey] at h2
      simp at h2
    have hf : ∀ s : Sq, E.testBit s.val = true → s ≠ x →
        (fun s => if (e s && s != x) = true then none else some (⟨.white, .pawn⟩ : Piece)) s = none := by
      intro s hs hsx
      rw [he] at hs
      simp [hs, hsx]
    have hlast : last c y = (rank (toSq y) == lastRank c) := by
      cases c <;> simp only [last, rank, lastRank, ey, raw_div] <;> rfl
    have h1' := h1
    rw [← ey, he] at h1
    have gen : ∀ (pr : Option Kind) (k' : Kind),
        pr = (if (k == .pawn && rank (toSq y) == lastRank c) = true then some K else none) →
        k' = pr.getD k → nkF c k' y = true → geoF E c k x.val y pr = true →
        walkF E c K t.val l k' y = true →
        walk e (nk c) c K t k x ((y :: l).map toSq) = true := by
      intro pr k' hpr hk' g1 g2 g3
      subst hk'
      rw [← ey] at g1 g2 g3
      rw [nkF_eq] at g1
      have g4 := walkF_ok hE he l _ (toSq y) g3
      have g5 := geoF_ok hE g2 hf
      simp only [List.map_cons, walk, ← hpr, h1, g1, g5, g4, Bool.and_true, Bool.true_and, bne_iff_ne]
      exact hxy
    by_cases hk : k = .pawn
    · subst hk
      simp only at h3
      cases hl : last c y with
      | true =>
        rw [hl] at h3
        simp only [Bool.cond_true, Bool.and_eq_true] at h3
        exact gen (some K) K (by simp [← hlast, hl]) rfl h3.1.1 h3.1.2 h3.2
      | false =>
        rw [hl] at h3
        simp only [Bool.cond_false, Bool.and_eq_true] at h3
        exact gen none .pawn (by simp [← hlast, hl]) rfl rfl h3.1 h3.2
    · have h3' : (nkF c k y && geoF E c k x.val y none && walkF E c K t.val l k y) = true := by
        cases k <;> first | exact h3 | exact (hk rfl).elim
      simp only [Bool.and_eq_true] at h3'
      exact gen none k (by simp [hk]) rfl h3'.1.1 h3'.1.2 h3'.2

/-- The empty squares as a number. -/
def empN (t r o : Nat) : Nat := (r ^^^ (r &&& o)) ||| 2 ^ t

noncomputable def hopF (K : List Tok) (t : Sq) (l : List Sq) (a : Piece) (h : Hop) : Bool :=
  match K[h.i]? with
  | none => false
  | some k => alone K h k && k.man.color == a.color && (rem l).testBit k.pos.val && nk a.color k.man.kind k.pos &&
      force (empN t.val (rem l) (occ h k.id K)) fun E =>
        walkF E a.color a.kind t.val h.path k.man.kind k.pos.val

theorem rem_lt : ∀ {l : List Sq} {w : Nat}, (rem l).testBit w = true → w < 64
  | [], w, h => by rw [rem, Nat.zero_testBit] at h; cases h
  | z :: l, w, h => by
    simp only [rem, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact rem_lt h
    · omega

theorem hopF_ok {K : List Tok} {t : Sq} {l : List Sq} {a : Piece} {h : Hop}
    (hh : hopF K t l a h = true) : hopOK K t l a h = true := by
  simp only [hopF] at hh
  simp only [hopOK, wayOK]
  split at hh
  · cases hh
  · rename_i k hk
    rw [hk]
    simp only [Bool.and_eq_true, force_eq] at hh ⊢
    refine ⟨hh.1, walkF_ok (E := empN t.val (rem l) (occ h k.id K)) ?_ ?_ _ _ _ hh.2⟩
    · intro w hw
      simp only [empN, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Bool.or_eq_true,
        Nat.testBit_two_pow, decide_eq_true_eq] at hw
      rcases hw with hw | hw
      · apply rem_lt (l := l)
        cases hr : (rem l).testBit w with
        | true => rfl
        | false => simp [hr] at hw
      · omega
    · intro s
      simp only [empN, emp, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      have : (s == t) = decide (t.val = s.val) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Fin.ext_iff]; exact eq_comm
      rw [this, Bool.or_comm]
      cases (rem l).testBit s.val <;> simp

/-! ## Moving a waiting man to another square -/

/-- The man `h.i` on `t` can go to `y`. -/
noncomputable def moveOK (K : List Tok) (t : Sq) (l : List Sq) (r : Nat) (y : Sq) (h : Hop) : Bool :=
  match K[h.i]? with
  | none => false
  | some k => k.id == r && k.pos == t && k.man.kind != .pawn && alone K h k && Nat.beq h.here 0 &&
      (rem l).testBit y.val && !(occ h r K).testBit y.val &&
      force (rem l ^^^ (rem l &&& occ h r K)) fun E =>
        walkF E k.man.color k.man.kind y.val h.path k.man.kind t.val

theorem clears_safe {T : Tmp} (hT : T.ok = true) {K : List Tok} (hK : toksOK T K = true)
    {r : Nat} {y t : Sq} (hK' : toksOK T (move K r y) = true) {l : List Sq} (tl : t ∉ l)
    (hl : listOK T (t :: l) = true) {h : Hop} (hw : moveOK K t l r y h = true) :
    Clears Safe T K (move K r y) t l (2 ^ r) (h.gone ||| 2 ^ r) := by
  intro U b hI hU
  simp only [listOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hl
  simp only [moveOK] at hw
  split at hw
  · cases hw
  rename_i k hk
  have hkK : k ∈ K := List.mem_of_getElem? hk
  simp only [Bool.and_eq_true, force_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hr, hkt⟩, hkp⟩, hal⟩, h0⟩, hy⟩, hoy⟩, hwalk⟩ := hw
  have h0 := Nat.eq_of_beq_eq_true h0
  have hal := alone_mem hal
  subst hr
  have hyl : y ∈ l := rem_mem.mp hy
  have hyt : y ≠ t := fun e => tl (e ▸ hyl)
  have hbit : ∀ i, (U &&& (h.gone ||| 2 ^ k.id)).testBit i = (2 ^ k.id).testBit i := fun i => by
    rw [hU]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] at hbit
  have hUk : U.testBit k.id = true := by simpa using hbit k.id
  have hgone : ∀ i, h.gone.testBit i = true → i ≠ k.id → U.testBit i = false := by
    intro i h1 h2
    have := hbit i
    simpa [h1, Ne.symm h2] using this
  have hoth : ∀ k' ∈ K, k'.pos = t → k'.id ≠ k.id → U.testBit k'.id = false := by
    intro k' hk' hp hn
    exact hgone _ (hal k' hk' (hp.trans hkt.symm) hn).1 hn
  have hbs : b t = some k.man := by
    rw [hI.rest t List.mem_cons_self, ← hkt]
    exact cont_some hK hkK hUk (by rw [hkt]; exact hoth)
  have hocc : ∀ z ∈ l, (occ h k.id K).testBit z.val = false → b z = none := by
    intro z hz ho
    rw [hI.rest z (List.mem_cons_of_mem _ hz)]
    apply cont_none
    intro k' hk' hz'
    obtain ⟨u1, -, u3⟩ := occ_mem ho k' hk' hz'
    exact hgone _ u1 u3
  have hb0 : Safe (setSq b t none) := hI.safe.remove (hl t List.mem_cons_self).2
  have hf0 : Free T (setSq b t none) := by
    intro z hz
    by_cases h : z = t <;> simp [setSq, h, hI.free z hz]
  have hE : ∀ w, (rem l ^^^ (rem l &&& occ h k.id K)).testBit w = true → w < 64 := by
    intro w hw
    apply rem_lt (l := l)
    simp only [Nat.testBit_xor, Nat.testBit_and] at hw
    cases hr : (rem l).testBit w with
    | true => rfl
    | false => simp [hr] at hw
  have hemp : ∀ z : Sq, (rem l ^^^ (rem l &&& occ h k.id K)).testBit z.val = true →
      setSq b t none z = none ∧ T.sq z = false := by
    intro z hz
    simp only [Nat.testBit_xor, Nat.testBit_and] at hz
    have h1 : (rem l).testBit z.val = true := by
      cases hr : (rem l).testBit z.val with
      | true => rfl
      | false => simp [hr] at hz
    have h2 : (occ h k.id K).testBit z.val = false := by
      cases ho : (occ h k.id K).testBit z.val with
      | false => rfl
      | true => simp [h1, ho] at hz
    have hzl := rem_mem.mp h1
    refine ⟨?_, (hl z (List.mem_cons_of_mem _ hzl)).1⟩
    have : z ≠ t := fun e => tl (e ▸ hzl)
    simp [setSq, this, hocc z hzl h2]
  have hw' := walkF_ok hE (e := fun z => (rem l ^^^ (rem l &&& occ h k.id K)).testBit z.val)
    (fun _ => rfl) _ _ _ hwalk
  have heq : setSq (setSq b t none) t (some ⟨k.man.color, k.man.kind⟩) = b := by
    funext z
    by_cases h : z = t <;> simp [setSq, h, hbs]
  have hnk : nk k.man.color k.man.kind t = true := by rw [← hkt]; exact (toks_mem hK hkK).2.1
  obtain ⟨hR, hn⟩ := walk_R hT hf0 hemp
    (fun kd z hz hs => (hb0.set (hemp z hz).1 hs).ks hT (by
      intro w hw
      have : w ≠ z := by rintro rfl; rw [(hemp w hz).2] at hw; cases hw
      simp only [setSq, this, ite_false]
      exact hf0 w hw))
    _ k.man.kind t (by simp [setSq]) (hl t List.mem_cons_self).1 hnk hw' (by rw [heq]; exact hI.reach)
  have hby : b y = none := hocc y hyl hoy
  have hby0 : setSq b t none y = none := by simp [setSq, hyt, hby]
  have hky : ({ k with pos := y } : Tok) ∈ move K k.id y := by
    simp only [move, List.mem_map]
    exact ⟨k, hkK, by simp⟩
  have hmem : ∀ k' ∈ move K k.id y, k'.id ≠ k.id → k' ∈ K := by
    intro k' hk' hn
    simp only [move, List.mem_map] at hk'
    obtain ⟨k0, h1, h2⟩ := hk'
    by_cases he : k0.id = k.id
    · simp only [he, beq_self_eq_true, ite_true] at h2
      exact (hn (by rw [← h2])).elim
    · simp only [(by simpa using he : (k0.id == k.id) = false), Bool.false_eq_true, ite_false] at h2
      rw [← h2]; exact h1
  refine ⟨setSq (setSq b t none) y (some ⟨k.man.color, k.man.kind⟩),
    ⟨hb0.set hby0 hn, ?_, ?_, hR, ?_⟩, by simp [setSq, Ne.symm hyt], ?_⟩
  · intro z hz
    have : z ≠ y := by
      rintro rfl; rw [(hl z (List.mem_cons_of_mem _ hyl)).1] at hz; cases hz
    simp only [setSq, this, ite_false]
    exact hf0 z hz
  · intro z hz
    by_cases hzy : z = y
    · subst hzy
      simp only [setSq, ite_true]
      refine (cont_some hK' hky hUk ?_).symm
      intro k' hk' hp hn
      exact hgone _ (occ_mem hoy k' (hmem k' hk' hn) hp).1 hn
    · by_cases hzt : z = t
      · subst hzt
        simp only [setSq, hzy, ite_false, ite_true]
        refine (cont_none fun k' hk' hp => ?_).symm
        by_cases hn : k'.id = k.id
        · simp only [move, List.mem_map] at hk'
          obtain ⟨k0, h1, h2⟩ := hk'
          by_cases he : k0.id = k.id
          · simp only [he, beq_self_eq_true, ite_true] at h2
            rw [← h2] at hp
            exact (hyt hp).elim
          · simp only [(by simpa using he : (k0.id == k.id) = false), Bool.false_eq_true,
              ite_false] at h2
            exact (he (h2 ▸ hn)).elim
        · exact hoth k' (hmem k' hk' hn) hp hn
      · simp only [setSq, hzy, hzt, ite_false]
        rw [hI.rest z hz]
        refine (cont_move (.inr ⟨hzy, fun k' hk' e => ?_⟩)).symm
        rcases (toks_mem hK hkK).2.2.1 k' hk' with rfl | e'
        · rw [hkt]; exact Ne.symm hzt
        · exact (e' e.symm).elim
  · intro z h1 h2 h3
    have h3' := h3
    simp only [List.mem_cons, not_or] at h3'
    have : z ≠ y := fun e => h3'.2 (e ▸ hyl)
    simpa [setSq, h3'.1, this] using hI.av z h1 h2 h3
  · intro z hz
    simp only [List.mem_cons, not_or] at hz
    have : z ≠ y := fun e => hz.2 (e ▸ hyl)
    simp [setSq, hz.1, this]

/-! ## One level with enclosed kings -/

theorem fro_of {K : List Tok} {t : Sq} {ow : Nat} (how : owOK K t ow = true) (U : Nat) (z : Sq)
    (hz : z ≠ t) : cont K U z = cont K (U ^^^ (U &&& ow)) z := by
  simp only [owOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at how
  apply cont_congr
  intro k hk e
  by_cases h : ow.testBit k.id = true
  · exact (hz (e ▸ ((how k hk).resolve_left (by simp [h])))).elim
  · simp only [Bool.not_eq_true] at h
    simp [Nat.testBit_xor, Nat.testBit_and, h]

theorem stay_safe {T : Tmp} {K : List Tok} (hK : toksOK T K = true) {t : Sq} {l : List Sq} (U : Nat) (b : Board)
    (hI : Inv Safe T K (t :: l) U b) : Inv Safe T K l U b :=
  ⟨hI.safe, hI.free, fun z hz => hI.rest z (List.mem_cons_of_mem _ hz), hI.reach,
    hI.av_tail hK⟩

theorem line_nmem {T : Tmp} {K K' : List Tok} {t : Sq} {l : List Sq}
    {gs : List (Piece × List Hop)} {M ow : Nat} (h1 : lineOK T K K' t l gs M ow = true) : t ∉ l := by
  simp only [lineOK, Bool.and_eq_true, Bool.not_eq_true'] at h1
  simpa using h1.1.1.1.1.1.2

/-- One level; the paths are checked with the fast test. -/
theorem level_fast {T : Tmp} (hT : T.ok = true) {K : List Tok} (hK : toksOK T K = true) {t : Sq}
    {l : List Sq} {gs : List (Piece × List Hop)} {M ow n V E V' : Nat} (hl : listOK T (t :: l) = true)
    (h1 : lineOK T K K t l gs M ow = true) (how : owOK K t ow = true)
    (h2 : tableOK K gs M ow 0 [] true n V E V' = true)
    (hw : (gs.all fun g => g.2.all (hopF K t l g.1)) = true)
    (hV : Right Safe T K l V') : Right Safe T K (t :: l) V := by
  have tl := line_nmem h1
  simp only [List.all_eq_true] at hw
  exact level hK h1 h2
    (fun g hg h hh => works_safe hT hK tl hl (line_av h1 g hg) (hopF_ok (hw g hg h hh)))
    (fun _ _ _ => rfl) (fun _ h => by cases h) (fun _ => stay_safe hK) (fun _ h => .inl h)
    (fro_of how) hV

/-- One level on whose square a man waits who can move to `y`. -/
theorem level_move {T : Tmp} (hT : T.ok = true) {K K' : List Tok} {r : Nat} {y : Sq}
    (hm : K' = move K r y) (hK : toksOK T K = true) (hK' : toksOK T K' = true) {t : Sq}
    {l : List Sq} {gs : List (Piece × List Hop)} {mv : List Hop} {rl : List Nat}
    {M ow n V E V' : Nat} (hl : listOK T (t :: l) = true)
    (h1 : lineOK T K K' t l gs M ow = true) (how : (owOK K t ow && ow.testBit r) = true)
    (h2 : tableOK K' gs M ow (2 ^ r) rl true n V E V' = true)
    (hw : (gs.all fun g => g.2.all (hopF K' t l g.1)) = true)
    (hmv : (mv.all (moveOK K t l r y)) = true) (hrl : rl = mv.map fun h => h.gone ||| 2 ^ r)
    (hV : Right Safe T K' l V') : Right Safe T K (t :: l) V := by
  subst hm
  have tl := line_nmem h1
  rw [Bool.and_eq_true] at how
  simp only [List.all_eq_true] at hw hmv
  refine level hK h1 h2
    (fun g hg h hh => works_safe hT hK' tl hl (line_av h1 g hg) (hopF_ok (hw g hg h hh)))
    ?_ ?_ (fun _ => stay_safe hK') (fun _ h => .inl h) (fro_of how.1) hV
  · intro U z hU
    apply cont_move
    left
    have := congrArg (fun x => Nat.testBit x r) hU
    simpa [Nat.testBit_and, how.2] using this
  · intro m hm
    rw [hrl] at hm
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm
    exact clears_safe hT hK hK' tl hl (hmv h hh)

end Chess.Low
