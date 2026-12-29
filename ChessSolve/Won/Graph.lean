import ChessBound.LowData
import ChessBound.LowGame
import ChessSolve.BoxCheck

/-!
Adapted from ChessBound.LowGraph, LowFast and LowBox. The tables, move checks
and reachability invariants are unchanged. We count only Black to move.
At level l the suffix already certifies the box on l. Each predecessor
adds one square, checking arrivals, empty stays and frozen men separately.
-/
namespace Chess.Low.Won

def fits (B : Nat) (z : Sq) (x : Option Piece) : Bool :=
  (Chess.Box.msk B z).testBit (Chess.Box.enc x)

structure Result (B : Nat) (l : List Sq) (p : Position) : Prop where
  reach : Reachable p
  turn : p.turn = .black
  inside : ∀ z, z ∈ l ∨ z ∉ l0 → fits B z (p.board z) = true

def Good (B : Nat) (T : Tmp) (l : List Sq) (b : Board) (p : Position) : Prop :=
  Result B l p ∧ ∀ z, T.sq z = false → z ∉ l → p.board z = b z

def Right (B : Nat) (SB : Board → Prop) (T : Tmp) (K : List Tok) (l : List Sq) (V : Nat) : Prop :=
  ∀ p b, Inv SB T K l (fld 144 V p % 2 ^ 32) b → Many (fld 144 V p >>> 32) (Good B T l b)

variable {B : Nat}

/-- The chosen edge extends box membership by one square. -/
theorem Result.cons {p l t} (h : Result B l p) (ht : fits B t (p.board t) = true) :
    Result B (t :: l) p := by
  refine ⟨h.reach, h.turn, fun z hz => ?_⟩
  rw [List.mem_cons] at hz
  rcases hz with (rfl | hz) | hz
  · exact ht
  · exact h.inside z (.inl hz)
  · exact h.inside z (.inr hz)

/-- All possible contents of a square, including stays when permitted. -/
def allowed (B : Nat) (K : List Tok) (t : Sq) (gs : List (Piece × List Hop)) (st : Bool) : Bool :=
  (gs.all fun g => fits B t (some g.1)) &&
  (!st || (fits B t none && K.all fun k => k.pos != t || fits B t (some k.man)))

theorem look_many {SB : Board → Prop} {T : Tmp} {K : List Tok} {l : List Sq} {V p N : Nat}
    {b : Board} (hV : Right B SB T K l V) (hI : Inv SB T K l N b) :
    Many (look V p N) (Good B T l b) := by
  rw [look_eq]
  split
  · rename_i h
    subst h
    exact hV p b hI
  · exact Many.zero _

theorem sumE_sound {SB SB' : Board → Prop} {T : Tmp} {K : List Tok} {t : Sq} {l : List Sq}
    {V M U v : Nat} {b : Board} (tt : T.sq t = false) (tl : t ∉ l) (hV : Right B SB' T K l V)
    (hM : maskOK K l M = true) (hI : Inv SB T K (t :: l) U b) (hbt : b t = none) :
    ∀ (gs : List (Piece × List Hop)) (E acc : Nat) (done : List Piece),
      (∀ g ∈ gs, g.1 ∉ done) → (gs.map (·.1)).Nodup →
      (∀ g ∈ gs, ∀ h ∈ g.2, entsOK K h = true ∧ fits B t (some g.1) = true ∧ Works SB SB' T K t l g.1 h) →
      Many acc (fun p => Good B T (t :: l) b p ∧
        (p.board t = none ∨ ∃ a ∈ done, p.board t = some a)) →
      sumE V M U v (gs.map fun g => tab K g.2) E acc = true → Many v (Good B T (t :: l) b)
  | [], E, acc, done, _, _, _, hacc, h => by
    rw [List.map_nil] at h
    exact hacc.mono (Nat.le_of_ble_eq_true h) fun _ h => h.1
  | g :: gs, E, acc, done, hd, hn, hw, hacc, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hd' : ∀ g' ∈ gs, g'.1 ∉ g.1 :: done := by
      intro g' hg' hm
      rcases List.mem_cons.mp hm with e | hm
      · exact hn.1 (e ▸ List.mem_map_of_mem hg')
      · exact hd g' (List.mem_cons_of_mem _ hg') hm
    have hw' := fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')
    have hacc' : Many acc (fun p => Good B T (t :: l) b p ∧
        (p.board t = none ∨ ∃ a ∈ g.1 :: done, p.board t = some a)) := by
      refine hacc.mono (Nat.le_refl _) ?_
      rintro p ⟨h1, h2 | ⟨a, ha, h2⟩⟩
      · exact ⟨h1, .inl h2⟩
      · exact ⟨h1, .inr ⟨a, List.mem_cons_of_mem _ ha, h2⟩⟩
    rw [List.map_cons, sumE_cons] at h
    split at h
    · exact sumE_sound tt tl hV hM hI hbt gs _ _ _ hd' hn.2 hw' hacc' h
    · split at h
      · rename_i h1
        refine sumE_sound tt tl hV hM hI hbt gs _ _ _ hd' hn.2 hw' ?_ h
        rcases fld_tab (fun h' hh => (hw g List.mem_cons_self h' hh).1)
          (E % 2 ^ 18 % 64 - 1) with e | ⟨h', hh, e⟩
        · rw [e] at h1; simp at h1
        · obtain ⟨ho, ha, hW⟩ := hw g List.mem_cons_self h' hh
          obtain ⟨k, hk, -, e1, e2, e3⟩ := ent_parts ho
          rw [e] at h1 ⊢
          rw [e1, e2] at h1
          rw [e3]
          obtain ⟨b', hI', hb1, hb2⟩ := hW k hk U b hI hbt (Nat.succ.inj h1)
          have m1 := look_many (p := E % 2 ^ 18 / 64) hV (hI'.mask hM)
          refine hacc.add (m1.mono (Nat.le_refl _)
            (Q := fun p => Good B T (t :: l) b p ∧ p.board t = some g.1) ?_) ?_ ?_ ?_
          · rintro p ⟨g1, g2⟩
            have ht := (g2 t tt tl).trans hb1
            refine ⟨⟨g1.cons (by rw [ht]; exact ha), fun z hz h => ?_⟩, ht⟩
            · have hz1 : z ≠ t := fun e => h (e ▸ List.mem_cons_self)
              have hz2 : z ∉ l := fun e => h (List.mem_cons_of_mem _ e)
              rw [g2 z hz hz2, hb2 z hz1 hz2]
          · rintro p ⟨-, h | ⟨a, ha, h⟩⟩ ⟨-, h'⟩
            · rw [h] at h'; cases h'
            · rw [h] at h'; cases h'; exact hd g List.mem_cons_self ha
          · rintro p ⟨h1, h2 | ⟨a, ha, h2⟩⟩
            · exact ⟨h1, .inl h2⟩
            · exact ⟨h1, .inr ⟨a, List.mem_cons_of_mem _ ha, h2⟩⟩
          · rintro p ⟨h1, h2⟩
            exact ⟨h1, .inr ⟨g.1, List.mem_cons_self, h2⟩⟩
      · exact sumE_sound tt tl hV hM hI hbt gs _ _ _ hd' hn.2 hw' hacc' h

theorem level {SB SB' : Board → Prop} {T : Tmp} {K K' : List Tok} {t : Sq} {l : List Sq}
    {gs : List (Piece × List Hop)} {M ow rb n V E V' : Nat} {rl : List Nat} {st : Bool}
    (ha : allowed B K t gs st = true) (hKK : toksOK T K = true)
    (h1 : lineOK T K K' t l gs M ow = true) (h2 : tableOK K' gs M ow rb rl st n V E V' = true)
    (hw : ∀ g ∈ gs, ∀ h ∈ g.2, Works SB SB' T K' t l g.1 h)
    (hK : ∀ U z, U &&& ow = 0 → cont K' U z = cont K U z)
    (hr : ∀ m ∈ rl, Clears SB T K K' t l rb m)
    (hs : st = true → ∀ U b, Inv SB T K' (t :: l) U b → Inv SB' T K' l U b)
    (hs' : ∀ b, SB b → SB' b ∨ st = false)
    (hfro : ∀ U z, z ≠ t → cont K U z = cont K (U ^^^ (U &&& ow)) z)
    (hV : Right B SB' T K' l V') : Right B SB T K (t :: l) V := by
  simp only [allowed, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bne_iff_ne] at ha
  have permit : st = true → ∀ U, fits B t (cont K U t) = true := by
    intro h U
    have a := ha.2.resolve_left (by simp [h])
    cases e : cont K U t with
    | none => exact a.1
    | some q =>
      obtain ⟨k, hk, e1, rfl⟩ := cont_mem e
      exact (a.2 k hk).resolve_left (fun hn => hn e1)
  simp only [lineOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h1
  obtain ⟨⟨⟨⟨⟨⟨tt, tl⟩, hn⟩, hM⟩, how⟩, he⟩, -⟩ := h1
  have tl : t ∉ l := by simpa using tl
  simp only [tableOK, withTabs_eq, Bool.and_eq_true] at h2
  obtain ⟨h3, h4⟩ := h2
  have h3 : V < 2 ^ (144 * n) := by
    have := Nat.eq_of_beq_eq_true h3
    rw [Nat.shiftRight_eq_div_pow] at this
    exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) this
  intro p b hI
  by_cases hp : n ≤ p
  · rw [fld_big h3 hp]; simpa using Many.zero _
  obtain ⟨x, hx⟩ := chk_sound h3 h4 p (by omega)
  generalize fld 144 V p = e at *
  simp only [nodeOK, force_eq, raw_mod, raw_pow, raw_shr, raw_land, raw_xor] at hx
  generalize e % 2 ^ 32 = U at *
  have stay : ∀ N b, Inv SB' T K' l N b → fits B t (b t) = true → Many (look V' (x % 4096) (N &&& M))
      (fun p => Good B T (t :: l) b p ∧ p.board t = b t) := by
    intro N b hI' hfit
    refine (look_many hV (hI'.mask hM)).mono (Nat.le_refl _) ?_
    rintro p ⟨g1, g2⟩
    exact ⟨⟨g1.cons (by rw [g2 t tt tl]; exact hfit), fun z hz h => g2 z hz fun h' => h (List.mem_cons_of_mem _ h')⟩, g2 t tt tl⟩
  have key : ∀ b', Inv SB T K' (t :: l) U b' → b' t = none →
      sumE V' M U (e >>> 32) (gs.map fun g => tab K' g.2) (x >>> 12)
        (bif st then look V' (x % 4096) (U &&& M) else 0) = true →
      Many (e >>> 32) (Good B T (t :: l) b') := by
    intro b' hI' hbt hx
    refine sumE_sound tt tl hV hM hI' hbt gs _ _ [] (by simp) hn
      (fun g hg h hh => ⟨he g hg h hh, ha.1 g hg, hw g hg h hh⟩) ?_ hx
    cases hst : st with
    | false => exact Many.zero _
    | true =>
      refine (stay U b' (hs hst _ _ hI') (by rw [hbt]; exact (ha.2.resolve_left (by simp [hst])).1)).mono (Nat.le_refl _) ?_
      rintro p ⟨g1, g2⟩
      exact ⟨g1, .inl (g2.trans hbt)⟩
  cases hc : (Nat.beq (U &&& ow) 0 || clear U rb rl) with
  | true =>
    rw [hc, Bool.cond_true] at hx
    rw [Bool.or_eq_true] at hc
    rcases hc with h5 | h5
    · have h5 := Nat.eq_of_beq_eq_true h5
      have hbt : b t = none := by
        rw [hI.rest t List.mem_cons_self]
        apply cont_none
        intro k hk hkt
        have h6 : ow.testBit k.id = true := (how k hk).resolve_left fun h => h hkt
        have := congrArg (fun y => Nat.testBit y k.id) h5
        simpa [Nat.testBit_and, h6] using this
      exact key b ⟨hI.safe, hI.free, fun z hz => (hI.rest z hz).trans (hK U z h5).symm, hI.reach, hI.av⟩
        hbt hx
    · obtain ⟨m, hm, h6⟩ := clear_mem h5
      obtain ⟨b', hI', hbt, hbb⟩ := hr m hm U b hI h6
      refine (key b' hI' hbt hx).mono (Nat.le_refl _) ?_
      rintro p ⟨g1, g2⟩
      exact ⟨g1, fun z hz h => (g2 z hz h).trans (hbb z h)⟩
  | false =>
    rw [hc, Bool.cond_false] at hx
    cases hst : st with
    | false =>
      rw [hst] at hx
      exact (Many.zero _).mono (Nat.le_of_ble_eq_true hx) fun _ h => h
    | true =>
      rw [hst] at hx
      have hz0 : (U ^^^ (U &&& ow)) &&& ow = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
        cases U.testBit i <;> cases ow.testBit i <;> rfl
      have hI' : Inv SB' T K' l (U ^^^ (U &&& ow)) b := by
        refine ⟨(hs' b hI.safe).resolve_right (by simp [hst]), hI.free, fun z hz => ?_, hI.reach,
          hI.av_tail hKK⟩
        rw [hI.rest z (List.mem_cons_of_mem _ hz), hK _ _ hz0]
        apply hfro
        exact fun e => tl (e ▸ hz)
      exact (stay _ b hI' (by rw [hI.rest t List.mem_cons_self]; exact permit hst U)).mono (Nat.le_of_ble_eq_true hx) fun _ h => h.1

theorem level_fast {T : Tmp} (hT : T.ok = true) {K : List Tok} (hK : toksOK T K = true) {t : Sq}
    {l : List Sq} {gs : List (Piece × List Hop)} {M ow n V E V' : Nat} {st : Bool} (hl : listOK T (t :: l) = true)
    (h1 : lineOK T K K t l gs M ow = true) (how : owOK K t ow = true)
    (h2 : tableOK K gs M ow 0 [] st n V E V' = true)
    (hw : (gs.all fun g => g.2.all (hopF K t l g.1)) = true)
    (ha : allowed B K t gs st = true)
    (hV : Right B Safe T K l V') : Right B Safe T K (t :: l) V := by
  have tl := line_nmem h1
  simp only [List.all_eq_true] at hw
  exact level ha hK h1 h2
    (fun g hg h hh => works_safe hT hK tl hl (line_av h1 g hg) (hopF_ok (hw g hg h hh)))
    (fun _ _ _ => rfl) (fun _ h => by cases h) (fun _ => stay_safe hK) (fun _ h => .inl h)
    (fro_of how) hV

/-- One level on whose square a man waits who can move to `y`. -/
theorem level_move {T : Tmp} (hT : T.ok = true) {K K' : List Tok} {r : Nat} {y : Sq}
    (hm : K' = move K r y) (hK : toksOK T K = true) (hK' : toksOK T K' = true) {t : Sq}
    {l : List Sq} {gs : List (Piece × List Hop)} {mv : List Hop} {rl : List Nat}
    {M ow n V E V' : Nat} {st : Bool} (hl : listOK T (t :: l) = true)
    (h1 : lineOK T K K' t l gs M ow = true) (how : (owOK K t ow && ow.testBit r) = true)
    (h2 : tableOK K' gs M ow (2 ^ r) rl st n V E V' = true)
    (hw : (gs.all fun g => g.2.all (hopF K' t l g.1)) = true)
    (hmv : (mv.all (moveOK K t l r y)) = true) (hrl : rl = mv.map fun h => h.gone ||| 2 ^ r)
    (ha : allowed B K t gs st = true)
    (hV : Right B Safe T K' l V') : Right B Safe T K (t :: l) V := by
  subst hm
  have tl := line_nmem h1
  rw [Bool.and_eq_true] at how
  simp only [List.all_eq_true] at hw hmv
  refine level ha hK h1 h2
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

theorem level_box {T : Tmp} (hT : T.ok = true) {K : List Tok} (hK : toksOK T K = true) {t : Sq}
    {F l : List Sq} {gs : List (Piece × List Hop)} {M ow n V E V' : Nat}
    (hl : (l.all fun z => !T.sq z) = true) (hc : coverOK T F (t :: l) = true)
    (h1 : lineOK T K K t l gs M ow = true) (h2 : tableOK K gs M ow 0 [] false n V E V' = true)
    (hw : (gs.all fun g => g.2.all (boxOK T K F t l g.1)) = true) (how : owOK K t ow = true)
    (ha : allowed B K t gs false = true)
    (hV : Right B (Box (t :: F)) T K l V') : Right B (Box F) T K (t :: l) V := by
  have h1' := h1
  simp only [lineOK, Bool.and_eq_true, Bool.not_eq_true'] at h1'
  have tt := h1'.1.1.1.1.1.1
  have tl : t ∉ l := by simpa using h1'.1.1.1.1.1.2
  simp only [List.all_eq_true, Bool.not_eq_true'] at hw hl
  simp only [owOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at how
  refine level ha hK h1 h2
    (fun g hg h hh => works_box hT hK tt tl hl hc (line_av h1 g hg) (hw g hg h hh))
    (fun _ _ _ => rfl) (fun _ h => by cases h) (fun h => by cases h) (fun _ _ => .inr rfl) ?_ hV
  intro U z hz
  apply cont_congr
  intro k hk e
  have := how k hk
  by_cases h : ow.testBit k.id = true
  · exact (hz (e ▸ (this.resolve_left (by simp [h])))).elim
  · simp only [Bool.not_eq_true] at h
    simp [Nat.testBit_xor, Nat.testBit_and, h]



/-- The identity image of a position with no en passant target is reachable. -/
theorem original {p : Position} (h : Rch p) (he : p.ep = none) : Reachable p := by
  have idp : ∀ q : Position, q.ep = none → Sym.pos ⟨false, false⟩ q = q := by
    intro q hq
    cases q; simp only at hq; subst hq
    simp only [Sym.pos, Option.map_none, Position.mk.injEq, and_true]
    refine ⟨?_, rfl⟩
    funext z
    have e : Sym.sq ⟨false, false⟩ z = z := by
      apply Fin.ext
      simp only [Sym.sq, Sym.ra, Sym.fi, ite_false, Bool.false_eq_true]
      omega
    have e' : Sym.man ⟨false, false⟩ = id := rfl
    simp only [Sym.brd, e, e', Option.map_id, id]
  have := h ⟨false, false⟩
  rwa [idp p he] at this

/-- The king squares and both possible locations of each tempo rook fit the box. -/
def frame (B : Nat) : Prop :=
  fits B 7 (some ⟨.white, .king⟩) = true ∧ fits B 56 (some ⟨.black, .king⟩) = true ∧
  (∀ u, fits B (T.w u) (some ⟨.white, .rook⟩) = true ∧ fits B (T.w u) none = true) ∧
  (∀ v, fits B (T.b v) (some ⟨.black, .rook⟩) = true ∧ fits B (T.b v) none = true)

instance (B : Nat) : Decidable (frame B) := by unfold frame; infer_instance

/-- Select just the four combinations with Black to move. -/
theorem base (hB : frame B) {K : List Tok} {U : Nat} {b : Board}
    (hI : Inv Safe T K [] U b) : Many 4 (Good B T [] b) := by
  obtain ⟨⟨n1, n2, -⟩, -⟩ := T.facts T_ok
  have hw : ∀ u v, put b (T.w u) (T.b v) (T.w u) = some ⟨.white, .rook⟩ := by
    intro u v; simp [put, setSq, T.w_ne T_ok]
  have hw' : ∀ u v, put b (T.w u) (T.b v) (T.w (!u)) = none := by
    intro u v
    have : T.w (!u) ≠ T.w u := by
      cases u
      · exact n1.symm
      · exact n1
    simp [put, setSq, T.w_ne T_ok, this, hI.free _ (T.w_sq _)]
  have hv : ∀ u v, put b (T.w u) (T.b v) (T.b v) = some ⟨.black, .rook⟩ := by
    intro u v; simp [put, setSq]
  have hv' : ∀ u v, put b (T.w u) (T.b v) (T.b (!v)) = none := by
    intro u v
    have : T.b (!v) ≠ T.b v := by
      cases v
      · exact n2.symm
      · exact n2
    simp [put, setSq, (T.w_ne T_ok _ _).symm, this, hI.free _ (T.b_sq _)]
  have two : ∀ v t, Many 2 (fun p => (∃ u, p = ⟨put b (T.w u) (T.b v), t, noC, none⟩)) := by
    intro v t
    refine ⟨fun i => ⟨put b (T.w (i.val == 1)) (T.b v), t, noC, none⟩, fun i j e => ?_,
      fun i => ⟨_, rfl⟩⟩
    have e1 := congrFun (congrArg Position.board e) (T.w (i.val == 1))
    by_cases h : (i.val == 1) = (j.val == 1)
    · apply Fin.ext
      have := i.isLt; have := j.isLt
      have h3 : i.val = 1 ↔ j.val = 1 := by
        rw [← beq_iff_eq (a := i.val), ← beq_iff_eq (a := j.val), h]
      omega
    · have h' : (i.val == 1) = !(j.val == 1) := by
        cases h1 : (i.val == 1) <;> cases h2 : (j.val == 1) <;> simp_all
      simp only [hw] at e1
      rw [h', hw'] at e1; cases e1
  have four : ∀ t, Many 4 (fun p => (∃ u v, p = ⟨put b (T.w u) (T.b v), t, noC, none⟩)) := by
    intro t
    refine (two false t).add (two true t) ?_ ?_ ?_
    · rintro p ⟨u, rfl⟩ ⟨u', h⟩
      have := congrFun (congrArg Position.board h) (T.b false)
      simp only [hv] at this
      rw [show T.b false = T.b (!true) from rfl, hv'] at this; cases this
    · rintro p ⟨u, rfl⟩; exact ⟨_, _, rfl⟩
    · rintro p ⟨u, rfl⟩; exact ⟨_, _, rfl⟩
  refine (four .black).mono (Nat.le_refl _) ?_
  rintro p ⟨u, v, rfl⟩
  refine ⟨⟨original (hI.reach u v _) rfl, rfl, ?_⟩, ?_⟩
  · intro z hz
    have outside : ∀ s : Sq, s ∉ l0 → s = 7 ∨ s = 56 ∨ s = T.w u ∨ s = T.w (!u) ∨
        s = T.b v ∨ s = T.b (!v) := by
      revert u v
      decide +kernel
    have hs := safe_put hI.safe (hI.free _ (T.w_sq u)) (hI.free _ (T.b_sq v)) (T.w_ne T_ok u v)
    change fits B z (put b (T.w u) (T.b v) z) = true
    rcases outside z (hz.resolve_left (by simp)) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs.wk]; exact hB.1
    · rw [hs.bk]; exact hB.2.1
    · rw [hw]; exact (hB.2.2.1 u).1
    · rw [hw']; exact (hB.2.2.1 _).2
    · rw [hv]; exact (hB.2.2.2 v).1
    · rw [hv']; exact (hB.2.2.2 _).2
  · intro z hz _
    simp [put, setSq, sq_ne (T.w_sq u) hz, sq_ne (T.b_sq v) hz]

/-- Terminal table for a restricted graph. -/
theorem right_end (hB : frame B) {K : List Tok} : Right B Safe T K [] (4 <<< 32) := by
  intro p b hI
  refine (base hB hI).mono ?_ fun _ h => h
  by_cases h : p = 0
  · subst h; decide
  · rw [fld_big (n := 1) (by decide) (by omega)]; decide

end Chess.Low.Won
