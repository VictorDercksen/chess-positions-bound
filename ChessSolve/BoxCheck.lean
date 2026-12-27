import ChessSolve.BoxReply

/-! # The certificate checker for boxes

`box_sound`: one accepted certificate proves a forced win on every board of a box. -/

namespace Chess.Box
open Chess

/-- The king bit of a colour on all 64 squares. -/
def kings : Color → Nat
  | .white => 175558649013791436781377175876245644238270430536824018699924089327762130946090816212609179043779389720785645659750807582057870530313918728000949653786928266730405816421628001185371817417864500246356867459120170431153454545966546492932485527956251517180963343004707760545611104601551870657045285802944233536
  | .black => 11235753536882651954008139256079721231249307554356737196795141716976776380549812237606987458801880942130281322224051685251703713940090798592060777842363409070745972250984192075863796314743328015766839517383690907593821090941858975547679073789200097099581653952301296674919110694499319722050898291388430946304

theorem kings_testBit : ∀ (c : Color) (s : Sq),
    (kings c).testBit (16 * s.val + code c .king) = true := by
  intro c; cases c <;> decide +kernel

/-- The king of `c` can stand on `t` only, on every board of the box. -/
def kingAt (n : Nat) (c : Color) (t : Sq) : Bool :=
  Nat.beq (n &&& kings c) (one (16 * t.val + code c .king))

theorem kingAt_spec {n c t} (h : kingAt n c t = true) {b} (hb : Mem n b) {s}
    (hs : b s = some ⟨c, .king⟩) : s = t := by
  have h1 := hb s
  rw [hs, show enc (some (⟨c, .king⟩ : Piece)) = code c .king from rfl, testBit_msk] at h1
  have h1 := (Bool.and_eq_true _ _ ▸ h1).2
  have h2 : (n &&& kings c).testBit (16 * s.val + code c .king) = true := by
    rw [Nat.testBit_and, h1, kings_testBit]; rfl
  rw [Nat.eq_of_beq_eq_true h] at h2
  have := one_testBit h2
  exact Fin.ext (by omega)

/-- A strategy. The winner plays `src → dst`, which gives the check `h`; `replies` holds an answer for
every reply, found by its number. -/
inductive Tree
  | node (src dst : Sq) (pr : Option Kind) (sh : Shape) (h : Hint) (l : List (Nat × Tree))

/-- With `strict`, the winner's king must be certainly safe after the move, standing on `w`. -/
def safeKing (n : Nat) (c : Color) : Bool :=
  let w := sq ((n &&& kings c).log2 / 16)
  kingAt n c w && never n c.opp w

theorem safeKing_spec {n c} (h : safeKing n c = true) {b} (hb : Mem n b) : kingSafe b c = true := by
  simp only [safeKing, Bool.and_eq_true] at h
  simp only [kingSafe, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
  intro s _
  by_cases hs : b s = some ⟨c, .king⟩
  · right; rw [kingAt_spec h.1 hb hs]; exact never_spec h.2 hb
  · exact .inl hs

mutual
/-- The winner `c` is to move; the other king stands on `t`. -/
def win (strict : Bool) (c : Color) : Tree → Nat → Sq → Bool
  | .node src dst pr sh h l, n, t =>
    let n' := after n c src dst pr
    okMove n c src dst pr sh && (!strict || safeKing n' c) &&
    kingAt n' c.opp t && Nat.beq (msk n' t) (one (code c.opp .king)) && hit n' c t h &&
    replies n' c.opp t (stop n' t h) fun n'' t' k =>
      surely n'' c t' || answer strict c l k n'' t'
def answer (strict : Bool) (c : Color) : List (Nat × Tree) → Nat → Nat → Sq → Bool
  | [], _, _, _ => false
  | (k', T) :: r, k, n, t => (Nat.beq k' k && win strict c T n t) || answer strict c r k n t
end

mutual
/-- The winner's moves in the strategy do not leave the winner's own king attacked. -/
def Side (c : Color) : Tree → Position → Prop
  | .node src dst pr _ _ l, p =>
    kingSafe (moveBoard p ⟨src, dst, pr⟩) c = true ∧
    ∀ m, legal (apply p ⟨src, dst, pr⟩) m = true →
      SideL c l (key m.src m.dst m.promo) (apply (apply p ⟨src, dst, pr⟩) m)
def SideL (c : Color) : List (Nat × Tree) → Nat → Position → Prop
  | [], _, _ => True
  | (k', T) :: r, k, p => (k' = k → Side c T p) ∧ SideL c r k p
end

/-- On a definite check, every square that stops it is empty or holds a man of the attacker. -/
theorem stop_own {n c t h} (hh : hit n c t h = true) {b} (hb : Mem n b) :
    ∀ s ∈ stop n t h, ∀ k, b s ≠ some ⟨c.opp, k⟩ := by
  intro s hs k e
  cases h with
  | line d =>
    simp only [hit, Bool.and_eq_true] at hh
    have h1 := walkStop_sub _ hh.2 s hs
    have h2 := or_one_spec (sub_spec h1 (hb s))
    rw [e] at h2
    rcases h2 with h2 | h2
    · rcases lineMask_spec h2 with h3 | h3 <;>
        exact Color.ne_opp c (congrArg Piece.color (Option.some.inj h3)).symm
    · exact code_pos _ _ h2
  | knight a =>
    simp only [hit, Bool.and_eq_true] at hh
    rw [stop, List.mem_singleton] at hs; subst hs
    have := enc_eq_code (one_mem hb hh.2)
    rw [e] at this
    exact Color.ne_opp c (congrArg Piece.color (Option.some.inj this)).symm
  | pawn a =>
    simp only [hit, Bool.and_eq_true] at hh
    rw [stop, List.mem_singleton] at hs; subst hs
    have := enc_eq_code (one_mem hb hh.2)
    rw [e] at this
    exact Color.ne_opp c (congrArg Piece.color (Option.some.inj this)).symm

theorem kingSafe_false {b c t} (hk : b t = some ⟨c, .king⟩) (ha : attacked b c.opp t = true) :
    kingSafe b c = false := by
  cases h : kingSafe b c with
  | false => rfl
  | true =>
    have := List.all_eq_true.1 h t (List.mem_finRange _)
    rw [hk] at this; simp [ha] at this

mutual
/-- **Soundness.** If the checker accepts `T` for the box `n`, then `c` wins from every position with
`c` to move whose board lies in the box. Without `strict` this needs `Side`: the winner's moves must
not leave the winner's own king attacked. Castling rights and en passant targets are arbitrary. -/
theorem box_sound {strict : Bool} {c : Color} : ∀ (T : Tree) (n : Nat) (t : Sq),
    win strict c T n t = true → ∀ p : Position, Mem n p.board → p.turn = c →
    (strict = false → Side c T p) → Wins c p
  | .node src dst pr sh h l, n, t, hw, p, hb, ht, hside => by
    simp only [win, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨⟨hok, hst⟩, hka⟩, hkt⟩, hh⟩, hr⟩ := hw
    obtain ⟨hps, hb', hep⟩ := okMove_spec hok hb ht
    have hsafe : kingSafe (moveBoard p ⟨src, dst, pr⟩) c = true := by
      cases strict with
      | true => exact safeKing_spec (by simpa using hst) hb'
      | false => exact (hside rfl).1
    have hlegal : legal p ⟨src, dst, pr⟩ = true := by simp [legal, hps, ht, hsafe]
    refine .move ht hlegal ?_
    have hk1 : (moveBoard p ⟨src, dst, pr⟩) t = some ⟨c.opp, .king⟩ := enc_eq_code (one_mem hb' hkt)
    have hturn : (apply p ⟨src, dst, pr⟩).turn = c.opp := by simp [apply, ht]
    have hatt : attacked (moveBoard p ⟨src, dst, pr⟩) c t = true :=
      hit_spec h hh (fun s _ => hb' s)
    have key1 : ∀ m, legal (apply p ⟨src, dst, pr⟩) m = true →
        Wins c (apply (apply p ⟨src, dst, pr⟩) m) := by
      intro m hl
      obtain ⟨n'', t', hm, hf, hk⟩ := replies_spec hr (p := apply p ⟨src, dst, pr⟩) hb' hturn hep hl
        (fun s => ⟨kingAt_spec hka hb', fun e => e ▸ hk1⟩)
        (by rw [Color.opp_opp]; exact hatt)
        (fun b' hb1 => by
          rw [Color.opp_opp]
          exact hit_spec h hh (fun s hs => by rw [hb1 s hs]; exact hb' s))
        (stop_own hh hb')
      rcases Bool.or_eq_true _ _ ▸ hf with h1 | h1
      · have h2 := surely_spec h1 hm
        have h3 := kingSafe_false hk (by rw [Color.opp_opp]; exact h2)
        simp only [legal, Bool.and_eq_true] at hl
        rw [hturn, h3] at hl; cases hl.2
      · refine answer_sound l _ n'' t' h1 _ hm ?_ (fun hs => (hside hs).2 m hl)
        simp [apply, ht, Color.opp_opp]
    by_cases he : ∃ m, legal (apply p ⟨src, dst, pr⟩) m = true
    · exact .reply hturn he key1
    · refine .mate hturn ⟨fun m => ?_, ?_⟩
      · cases hx : legal (apply p ⟨src, dst, pr⟩) m with
        | false => rfl
        | true => exact absurd ⟨m, hx⟩ he
      · rw [hturn]; exact kingSafe_false hk1 (by rw [Color.opp_opp]; exact hatt)
theorem answer_sound {strict : Bool} {c : Color} : ∀ (l : List (Nat × Tree)) (k n : Nat) (t : Sq),
    answer strict c l k n t = true → ∀ p : Position, Mem n p.board → p.turn = c →
    (strict = false → SideL c l k p) → Wins c p
  | [], _, _, _, h, _, _, _, _ => by simp [answer] at h
  | (k', T) :: r, k, n, t, h, p, hb, ht, hs => by
    simp only [answer, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact box_sound T n t h.2 p hb ht fun e => (hs e).1 (Nat.eq_of_beq_eq_true h.1)
    · exact answer_sound r k n t h p hb ht fun e => (hs e).2
end

end Chess.Box
