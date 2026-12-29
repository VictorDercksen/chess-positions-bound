import ChessSolve.Cert
import ChessSolve.BoxMove

/-! # A bare king cannot win -/

namespace Chess
open Box

/-- Colour `c` has only a king (and no castling rights left). If the other side is to move, the king
of `c` is not attacked, as after every legal move of `c`. -/
structure Bare (c : Color) (p : Position) : Prop where
  men : ∀ s k, p.board s = some ⟨c, k⟩ → k = .king
  castle : p.castling.kingside c = false ∧ p.castling.queenside c = false
  safe : p.turn = c.opp → kingSafe p.board c = true

/-- A move creates no men of the side that does not move. -/
theorem moveBoard_other {p : Position} {m : Move} {c : Color} {q : Piece} (hq : p.board m.src = some q)
    (hc : q.color = c.opp) {s k} (h : moveBoard p m s = some ⟨c, k⟩) : p.board s = some ⟨c, k⟩ := by
  have key : ∀ (b : Board) (t : Sq) (v : Option Piece), (∀ k, v ≠ some ⟨c, k⟩) →
      (∀ s k, b s = some ⟨c, k⟩ → p.board s = some ⟨c, k⟩) →
      ∀ s k, setSq b t v s = some ⟨c, k⟩ → p.board s = some ⟨c, k⟩ := by
    intro b t v hv hb s k h
    unfold setSq at h
    split at h
    · exact absurd h (hv k)
    · exact hb s k h
  have no : ∀ (k k' : Kind), (some ⟨q.color, k⟩ : Option Piece) ≠ some ⟨c, k'⟩ := by
    intro k k' e
    have := congrArg Piece.color (Option.some.inj e)
    simp only at this; rw [hc] at this; exact Color.ne_opp c this.symm
  have base : ∀ v : Piece, v.color = q.color → ∀ s k,
      setSq (setSq p.board m.src none) m.dst (some v) s = some ⟨c, k⟩ → p.board s = some ⟨c, k⟩ :=
    fun v hv => key _ m.dst (some v) (by cases v; simp only at hv; subst hv; exact no _)
      (key p.board m.src none (by simp) (fun _ _ h => h))
  unfold moveBoard at h
  simp only [hq] at h
  have fin : ∀ v : Piece, v.color = q.color →
      ((if (q.kind == .pawn && file m.src != file m.dst && p.board m.dst == none) = true then
        match mkSq (file m.dst) (rank m.src) with
        | some x => setSq (setSq (setSq p.board m.src none) m.dst (some v)) x none
        | none => setSq (setSq p.board m.src none) m.dst (some v)
      else if (q.kind == .king && file m.src == 4 && file m.dst == 6) = true then
        match mkSq 7 (rank m.src), mkSq 5 (rank m.src) with
        | some r, some t => setSq (setSq (setSq (setSq p.board m.src none) m.dst (some v)) r none) t
            (some ⟨q.color, .rook⟩)
        | _, _ => setSq (setSq p.board m.src none) m.dst (some v)
      else if (q.kind == .king && file m.src == 4 && file m.dst == 2) = true then
        match mkSq 0 (rank m.src), mkSq 3 (rank m.src) with
        | some r, some t => setSq (setSq (setSq (setSq p.board m.src none) m.dst (some v)) r none) t
            (some ⟨q.color, .rook⟩)
        | _, _ => setSq (setSq p.board m.src none) m.dst (some v)
      else setSq (setSq p.board m.src none) m.dst (some v)) : Board) s = some ⟨c, k⟩ →
      p.board s = some ⟨c, k⟩ := by
    intro v hv h
    have base := base v hv
    generalize mkSq (file m.dst) (rank m.src) = o1 at h
    generalize mkSq 7 (rank m.src) = o2 at h
    generalize mkSq 5 (rank m.src) = o3 at h
    generalize mkSq 0 (rank m.src) = o4 at h
    generalize mkSq 3 (rank m.src) = o5 at h
    split at h
    · cases o1 with
      | none => exact base s k h
      | some x => exact key _ _ none (by simp) base s k h
    · split at h
      · cases o2 with
        | none => exact base s k h
        | some x => cases o3 with
          | none => exact base s k h
          | some y => exact key _ _ _ (no _) (key _ _ none (by simp) base) s k h
      · split at h
        · cases o4 with
          | none => exact base s k h
          | some x => cases o5 with
            | none => exact base s k h
            | some y => exact key _ _ _ (no _) (key _ _ none (by simp) base) s k h
        · exact base s k h
  cases hp : m.promo with
  | none => rw [hp] at h; exact fin q rfl h
  | some k' => rw [hp] at h; exact fin ⟨q.color, k'⟩ rfl h

theorem newCastling_none {r : Castling} {m : Move} {c : Color}
    (h : r.kingside c = false ∧ r.queenside c = false) :
    (newCastling r m).kingside c = false ∧ (newCastling r m).queenside c = false := by
  cases c <;> simp only [Castling.kingside, Castling.queenside] at h <;>
    simp only [Castling.kingside, Castling.queenside, newCastling, h.1, h.2, Bool.false_and, and_self]

theorem kgT_symm : ∀ s t : Sq, t ∈ kgT s → s ∈ kgT t := by decide +kernel

theorem attacked_bare {c : Color} {b : Board} (h : ∀ s k, b s = some ⟨c, k⟩ → k = .king) {t : Sq}
    (ha : attacked b c t = true) : ∃ s, s ∈ kgT t ∧ b s = some ⟨c, .king⟩ := by
  have bad : ∀ {o : Option Sq} {k : Kind}, k ≠ .king → (o.any fun s => b s == some ⟨c, k⟩) = true → False := by
    intro o k hk ho
    cases o with
    | none => simp at ho
    | some s => exact hk (h s k (by simpa using ho))
  have badm : ∀ {l : List Sq} {k : Kind}, k ≠ .king → firstMan b l = some ⟨c, k⟩ → False := by
    intro l k hk hf
    obtain ⟨s, -, hs⟩ := List.exists_of_findSome?_eq_some hf
    exact hk (h s k hs)
  simp only [attacked, Bool.or_eq_true, List.any_eq_true] at ha
  rcases ha with (((⟨d, hd, h1⟩ | ⟨d, hd, h1⟩) | ⟨d, hd, h1⟩) | ⟨d, hd, h1⟩) | ⟨d, hd, h1⟩
  · exact (bad (by decide) h1).elim
  · cases hs : shift t d with
    | none => rw [hs] at h1; simp at h1
    | some s =>
      rw [hs] at h1
      exact ⟨s, (mem_kgT t s).2 (List.any_eq_true.2 ⟨d, hd, by simp [hs]⟩), by simpa using h1⟩
  · exact (bad (by decide) h1).elim
  · rcases (by simpa using h1 : firstMan b (ray t d) = some ⟨c, .rook⟩ ∨
      firstMan b (ray t d) = some ⟨c, .queen⟩) with h1 | h1
    · exact (badm (by decide) h1).elim
    · exact (badm (by decide) h1).elim
  · rcases (by simpa using h1 : firstMan b (ray t d) = some ⟨c, .bishop⟩ ∨
      firstMan b (ray t d) = some ⟨c, .queen⟩) with h1 | h1
    · exact (badm (by decide) h1).elim
    · exact (badm (by decide) h1).elim

/-- The positions where `c` has a bare king are a safe set for the other side. -/
theorem bare_safe (c : Color) : SafeSet c.opp (Bare c) where
  notMated p hp ht hm := by
    have hs := hp.safe ht
    have h1 := hm.2
    rw [ht] at h1
    have : ∃ s, p.board s = some ⟨c.opp, .king⟩ ∧ attacked p.board c s = true := by
      apply Classical.byContradiction
      intro hn
      have : kingSafe p.board c.opp = true := by
        simp only [kingSafe, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
        intro s _
        by_cases hk : p.board s = some ⟨c.opp, .king⟩
        · right
          cases ha : attacked p.board c.opp.opp s with
          | false => rfl
          | true => rw [Color.opp_opp] at ha; exact absurd ⟨s, hk, ha⟩ hn
        · exact .inl hk
      rw [this] at h1; cases h1
    obtain ⟨s, hk, ha⟩ := this
    obtain ⟨t, ht1, ht2⟩ := attacked_bare hp.men ha
    have h2 := attacked_king (kgT_symm _ _ ht1) hk
    have h3 := List.all_eq_true.1 hs t (List.mem_finRange _)
    rw [ht2] at h3; simp [h2] at h3
  own p hp ht he := by
    obtain ⟨m, hl⟩ := he
    refine ⟨m, hl, ?_⟩
    obtain ⟨q, hq, hc, -⟩ := legal_reach hl
    refine ⟨fun s k h => hp.men s k (moveBoard_other hq (hc.trans ht) h), ?_, ?_⟩
    · exact newCastling_none hp.castle
    · intro h; simp only [apply, ht, Color.opp_opp] at h; exact absurd h (Color.ne_opp c)
  other p hp ht m hl := by
    rw [Color.opp_opp] at ht
    obtain ⟨q, hq, hc, -⟩ := legal_reach hl
    have hq' : p.board m.src = some ⟨c, .king⟩ := by
      cases q with | mk a k => simp only at hc; subst hc; rw [ht] at hq; rw [hq, hp.men _ _ hq]
    simp only [legal, Bool.and_eq_true] at hl
    have hps := hl.1
    simp only [pseudoLegal, hq', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hps
    have hcas : isCastle p m = false := by
      have a := hp.castle.1
      have b := hp.castle.2
      rw [← ht] at a b
      simp only [isCastle, a, b, Bool.and_false, Bool.false_and, Bool.or_false]
    have hd : m.dst ∈ kgT m.src := by
      rcases hps.2.2 with h | h
      · exact (mem_kgT _ _).2 h
      · rw [hcas] at h; cases h
    have hmb := moveBoard_simple (m := m) hq' (by simp) (fun h => kgT_file _ _ hd h.2)
    rw [hps.2.1] at hmb
    refine ⟨?_, ?_, ?_⟩
    · intro s k h
      simp only [apply] at h
      rw [hmb] at h
      unfold setSq at h
      split at h
      · simpa using h.symm
      · split at h
        · cases h
        · exact hp.men s k h
    · exact newCastling_none hp.castle
    · intro _; have := hl.2; rwa [ht] at this

/-- **A side cannot lose to a bare king.** -/
theorem Bare.not_wins {c : Color} {p : Position} (h : Bare c p) : ¬ Wins c p := by
  have := (bare_safe c).not_wins (p := p)
  rw [Color.opp_opp] at this
  exact fun hw => this hw h

end Chess
