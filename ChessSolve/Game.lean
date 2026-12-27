import ChessBound.Rules

/-!
# The game value of a chess position

Base game: the rules of `ChessBound/Rules.lean`, no move counters, and an infinite play is a draw.
`Wins c p` says that colour `c` can force checkmate from `p`.
-/

namespace Chess

/-- The side to move has no legal move and its king is attacked. -/
def Mated (p : Position) : Prop :=
  (∀ m, legal p m = false) ∧ kingSafe p.board p.turn = false

/-- Colour `c` can force checkmate. -/
inductive Wins (c : Color) : Position → Prop
  | mate {p} : p.turn = c.opp → Mated p → Wins c p
  | move {p m} : p.turn = c → legal p m = true → Wins c (apply p m) → Wins c p
  | reply {p} : p.turn = c.opp → (∃ m, legal p m = true) →
      (∀ m, legal p m = true → Wins c (apply p m)) → Wins c p

/-- Colour `c` can force checkmate within `n` single moves (plies). -/
inductive WinsIn (c : Color) : Nat → Position → Prop
  | mate {n p} : p.turn = c.opp → Mated p → WinsIn c n p
  | move {n p m} : p.turn = c → legal p m = true → WinsIn c n (apply p m) → WinsIn c (n+1) p
  | reply {n p} : p.turn = c.opp → (∃ m, legal p m = true) →
      (∀ m, legal p m = true → WinsIn c n (apply p m)) → WinsIn c (n+1) p

theorem Color.ne_opp (c : Color) : c ≠ c.opp := by cases c <;> decide
theorem Color.opp_opp (c : Color) : c.opp.opp = c := by cases c <;> rfl
theorem Color.eq_or_opp (c d : Color) : d = c ∨ d = c.opp := by cases c <;> cases d <;> decide

/-! ## Safe sets: certificates that a side does not lose -/

/-- A set of positions that `c` never has to leave and in which `c` is never mated. -/
structure SafeSet (c : Color) (S : Position → Prop) : Prop where
  notMated : ∀ p, S p → p.turn = c → ¬ Mated p
  own : ∀ p, S p → p.turn = c → (∃ m, legal p m = true) → ∃ m, legal p m = true ∧ S (apply p m)
  other : ∀ p, S p → p.turn = c.opp → ∀ m, legal p m = true → S (apply p m)

/-- Soundness: on a safe set of `c`, the opponent has no forced win. -/
theorem SafeSet.not_wins {c : Color} {S : Position → Prop} (h : SafeSet c S) :
    ∀ {p}, Wins c.opp p → ¬ S p := by
  intro p w
  induction w with
  | mate ht hm => intro hs; rw [Color.opp_opp] at ht; exact h.notMated _ hs ht hm
  | move ht hl _ ih => intro hs; exact ih (h.other _ hs ht _ hl)
  | reply ht he _ ih =>
    intro hs; rw [Color.opp_opp] at ht
    obtain ⟨m, hl, hm⟩ := h.own _ hs ht he
    exact ih m hl hm

/-- Completeness: the positions that the opponent cannot win form a safe set. -/
theorem safeSet_not_wins (c : Color) : SafeSet c (fun p => ¬ Wins c.opp p) where
  notMated p hs ht hm := hs (.mate (by rw [Color.opp_opp]; exact ht) hm)
  own p hs ht he := by
    apply Classical.byContradiction
    intro hn
    exact hs (.reply (by rw [Color.opp_opp]; exact ht) he fun m hl =>
      Classical.byContradiction fun hw => hn ⟨m, hl, hw⟩)
  other p hs ht m hl hw := hs (.move ht hl hw)

/-- `c` can avoid losing from `p` exactly when a safe set of `c` contains `p`. -/
theorem holds_iff (c : Color) (p : Position) :
    ¬ Wins c.opp p ↔ ∃ S, SafeSet c S ∧ S p :=
  ⟨fun h => ⟨_, safeSet_not_wins c, h⟩, fun ⟨_, hS, hp⟩ hw => hS.not_wins hw hp⟩

/-- The two sides cannot both have a forced win. -/
theorem not_both (c : Color) {p : Position} (h : Wins c p) : ¬ Wins c.opp p := by
  induction h with
  | mate ht hm =>
    intro hw; cases hw with
    | mate h1 _ => rw [Color.opp_opp, ht] at h1; exact Color.ne_opp _ h1.symm
    | move _ hl _ => rw [hm.1] at hl; cases hl
    | reply _ he _ => obtain ⟨m, hl⟩ := he; rw [hm.1] at hl; cases hl
  | move ht hl _ ih =>
    intro hw; cases hw with
    | mate _ hm => rw [hm.1] at hl; cases hl
    | move h1 _ _ => rw [ht] at h1; exact Color.ne_opp _ h1
    | reply _ _ ha => exact ih (ha _ hl)
  | reply ht he _ ih =>
    intro hw; cases hw with
    | mate h1 _ => rw [Color.opp_opp, ht] at h1; exact Color.ne_opp _ h1.symm
    | move _ hl hw' => exact ih _ hl hw'
    | reply h1 _ _ => rw [Color.opp_opp, ht] at h1; exact Color.ne_opp _ h1.symm

/-- A draw is proved by two safe sets, one for each side. -/
theorem draw_iff (p : Position) : (¬ Wins .white p ∧ ¬ Wins .black p) ↔
    (∃ S, SafeSet .white S ∧ S p) ∧ (∃ T, SafeSet .black T ∧ T p) :=
  ⟨fun ⟨hw, hb⟩ => ⟨(holds_iff .white p).1 hb, (holds_iff .black p).1 hw⟩,
   fun ⟨hs, ht⟩ => ⟨(holds_iff .black p).2 ht, (holds_iff .white p).2 hs⟩⟩

/-! ## Extra drawing rules -/

/-- The game in which play also ends in a draw when `D history position` holds, for example by
repetition or a move counter. -/
inductive WinsD (D : List Position → Position → Prop) (c : Color) :
    List Position → Position → Prop
  | mate {h p} : p.turn = c.opp → Mated p → WinsD D c h p
  | move {h p m} : ¬ D h p → p.turn = c → legal p m = true →
      WinsD D c (p :: h) (apply p m) → WinsD D c h p
  | reply {h p} : ¬ D h p → p.turn = c.opp → (∃ m, legal p m = true) →
      (∀ m, legal p m = true → WinsD D c (p :: h) (apply p m)) → WinsD D c h p

/-- Extra draws never create a win. So a draw in the base game is a draw with any such rules. -/
theorem WinsD.wins {D c h p} (w : WinsD D c h p) : Wins c p := by
  induction w with
  | mate ht hm => exact .mate ht hm
  | move _ ht hl _ ih => exact .move ht hl ih
  | reply _ ht he _ ih => exact .reply ht he ih

/-! ## What the number of positions gives: a bound on the length of a win -/

theorem WinsIn.wins {c n p} (h : WinsIn c n p) : Wins c p := by
  induction h with
  | mate ht hm => exact .mate ht hm
  | move ht hl _ ih => exact .move ht hl ih
  | reply ht he _ ih => exact .reply ht he ih

theorem WinsIn.succ {c n p} (h : WinsIn c n p) : WinsIn c (n+1) p := by
  induction h with
  | mate ht hm => exact .mate ht hm
  | move ht hl _ ih => exact .move ht hl ih
  | reply ht he _ ih => exact .reply ht he ih

theorem WinsIn.mono {c n k p} (h : WinsIn c n p) (hk : n ≤ k) : WinsIn c k p := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.succ

def allKinds : List (Option Kind) :=
  [none, some .pawn, some .knight, some .bishop, some .rook, some .queen, some .king]

theorem mem_allKinds (k : Option Kind) : k ∈ allKinds := by
  cases k with
  | none => decide
  | some k => cases k <;> decide

def allMoves : List Move :=
  allSq.flatMap fun s => allSq.flatMap fun d => allKinds.map fun k => ⟨s, d, k⟩

theorem mem_allMoves (m : Move) : m ∈ allMoves := by
  simp only [allMoves, List.mem_flatMap, List.mem_map]
  exact ⟨m.src, List.mem_finRange _, m.dst, List.mem_finRange _, m.promo, mem_allKinds _, rfl⟩

theorem exists_bound {P : Move → Nat → Prop} (mono : ∀ m a b, a ≤ b → P m a → P m b) :
    ∀ l : List Move, (∀ m ∈ l, ∃ n, P m n) → ∃ n, ∀ m ∈ l, P m n
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | m :: l, h => by
    obtain ⟨a, ha⟩ := h m (List.mem_cons_self ..)
    obtain ⟨b, hb⟩ := exists_bound mono l fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨a + b, fun x hx => ?_⟩
    cases List.mem_cons.1 hx with
    | inl e => rw [e]; exact mono _ _ _ (Nat.le_add_right ..) ha
    | inr e => exact mono _ _ _ (Nat.le_add_left ..) (hb x e)

/-- A forced win always has a bound on its length. -/
theorem Wins.bounded {c p} (h : Wins c p) : ∃ n, WinsIn c n p := by
  induction h with
  | mate ht hm => exact ⟨0, .mate ht hm⟩
  | move ht hl _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n+1, .move ht hl hn⟩
  | @reply p ht he _ ih =>
    obtain ⟨n, hn⟩ := exists_bound (P := fun m n => legal p m = true → WinsIn c n (apply p m))
      (fun _ _ _ hab hP hl => (hP hl).mono hab) allMoves fun m _ => by
        cases hl : legal p m with
        | true => obtain ⟨n, hn⟩ := ih m hl; exact ⟨n, fun _ => hn⟩
        | false => exact ⟨0, fun h => by cases h⟩
    exact ⟨n+1, .reply ht he fun m hl => hn m (mem_allMoves m) hl⟩

/-- The shortest forced win has exactly `n` plies. -/
def Exact (c : Color) (n : Nat) (p : Position) : Prop :=
  WinsIn c n p ∧ ∀ k, k < n → ¬ WinsIn c k p

theorem Exact.unique {c a b p} (ha : Exact c a p) (hb : Exact c b p) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd ha.1 (hb.2 a h)
  · exact h
  · exact absurd hb.1 (ha.2 b h)

theorem exact_of_not {c n p} (h : WinsIn c (n+1) p) (hn : ¬ WinsIn c n p) : Exact c (n+1) p :=
  ⟨h, fun _ hk hw => hn (hw.mono (Nat.le_of_lt_succ hk))⟩

theorem Exact.pred {c n p} (hr : Reachable p) (h : Exact c (n+1) p) :
    ∃ q, Reachable q ∧ Exact c n q := by
  have hn := h.2 n (Nat.lt_succ_self n)
  have key : ∃ m, legal p m = true ∧ WinsIn c n (apply p m) ∧
      ∀ k, n = k + 1 → ¬ WinsIn c k (apply p m) := by
    cases h.1 with
    | mate ht hm => exact absurd (.mate ht hm) hn
    | @move _ _ m ht hl hw =>
      exact ⟨m, hl, hw, fun k hk hw' => hn (by subst hk; exact .move ht hl hw')⟩
    | reply ht he ha =>
      cases n with
      | zero => obtain ⟨m, hl⟩ := he; exact ⟨m, hl, ha m hl, fun k hk => by cases hk⟩
      | succ k =>
        apply Classical.byContradiction
        intro hc
        refine hn (.reply ht he fun m hl => Classical.byContradiction fun hw => hc ⟨m, hl, ha m hl, ?_⟩)
        intro j hj; cases hj; exact hw
  obtain ⟨m, hl, hw, hk⟩ := key
  refine ⟨apply p m, .step hr hl, ?_⟩
  cases n with
  | zero => exact ⟨hw, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ k => exact exact_of_not hw (hk k rfl)

theorem Exact.below {c n p} (hr : Reachable p) (h : Exact c n p) :
    ∀ k, k ≤ n → ∃ q, Reachable q ∧ Exact c k q := by
  induction n generalizing p with
  | zero => intro k hk; rw [Nat.le_zero.1 hk]; exact ⟨p, hr, h⟩
  | succ n ih =>
    intro k hk
    cases Nat.eq_or_lt_of_le hk with
    | inl e => rw [e]; exact ⟨p, hr, h⟩
    | inr hlt => obtain ⟨q, hq, he⟩ := h.pred hr; exact ih hq he k (Nat.le_of_lt_succ hlt)

/-- Pigeonhole: an injective function from `Fin a` to `Fin b` needs `a ≤ b`. -/
theorem fin_inj_le : ∀ (b a : Nat) (f : Fin a → Fin b), (∀ x y, f x = f y → x = y) → a ≤ b
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, a+1, f, _ => (f 0).elim0
  | b+1, 0, _, _ => Nat.zero_le _
  | b+1, a+1, f, hf => by
    apply Nat.succ_le_succ
    -- redirect the value `b` to the image of the last argument
    let l := f (Fin.last a)
    let g : Fin a → Fin b := fun x =>
      if h : (f x.castSucc).val = b then
        ⟨l.val, by
          have h1 : l.val ≠ b := fun e => by
            have := hf _ _ (Fin.ext (h.trans e.symm))
            have := congrArg Fin.val this
            simp at this; omega
          have := l.isLt; omega⟩
      else ⟨(f x.castSucc).val, by have := (f x.castSucc).isLt; omega⟩
    have ne : ∀ x : Fin a, (f x.castSucc).val ≠ l.val := fun x e => by
      have := congrArg Fin.val (hf _ _ (Fin.ext e))
      simp at this; omega
    refine fin_inj_le b a g fun x y e => ?_
    have e := congrArg Fin.val e
    have fin : (f x.castSucc).val = (f y.castSucc).val → x = y := fun h => by
      have := congrArg Fin.val (hf _ _ (Fin.ext h))
      exact Fin.ext (by simpa using this)
    by_cases hx : (f x.castSucc).val = b <;> by_cases hy : (f y.castSucc).val = b
    · exact fin (hx.trans hy.symm)
    · simp only [g, hx, hy, dite_true, dite_false] at e; exact absurd e.symm (ne y)
    · simp only [g, hx, hy, dite_true, dite_false] at e; exact absurd e (ne x)
    · simp only [g, hx, hy, dite_false] at e; exact fin e

theorem exists_exact {c n p} (h : WinsIn c n p) : ∃ r, r ≤ n ∧ Exact c r p := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    by_cases hn : WinsIn c n p
    · obtain ⟨r, hr, he⟩ := ih hn; exact ⟨r, Nat.le_succ_of_le hr, he⟩
    · exact ⟨n+1, Nat.le_refl _, exact_of_not h hn⟩

/-- If at most `N` positions are reachable, every forced win from a reachable position takes fewer
than `N` plies. This is the only direct use of the count for the value of the game. -/
theorem Wins.length_lt {N : Nat} (f : {p : Position // Reachable p} → Fin N)
    (hf : Function.Injective f) {c p} (hr : Reachable p) (h : Wins c p) :
    ∃ n, n < N ∧ WinsIn c n p := by
  obtain ⟨n, hn⟩ := h.bounded
  obtain ⟨r, _, he⟩ := exists_exact hn
  have hb := he.below hr
  let g : Fin (r+1) → {p : Position // Reachable p} := fun k =>
    ⟨Classical.choose (hb k.val (Nat.le_of_lt_succ k.isLt)),
     (Classical.choose_spec (hb k.val (Nat.le_of_lt_succ k.isLt))).1⟩
  have hg : ∀ k, Exact c k.val (g k).1 := fun k =>
    (Classical.choose_spec (hb k.val (Nat.le_of_lt_succ k.isLt))).2
  have := fin_inj_le N (r+1) (fun k => f (g k)) fun x y e => by
    have e := hf e
    have h1 := hg x
    rw [e] at h1
    exact Fin.ext (h1.unique (hg y))
  exact ⟨r, this, he.1⟩

end Chess
