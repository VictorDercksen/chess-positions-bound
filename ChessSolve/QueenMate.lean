import ChessSolve.BoxReply

/-! # A protected queen next to a cornered king

The king of the losing side stands on `k`. A queen of the winner moves to `t`, next to the king, such that
every other square next to `k` is also next to `t` (this holds for a corner and its diagonal neighbour). If the
queen is protected and no man except the king can take it, this is mate, whatever else is on the board. -/

namespace Chess
open Box

theorem kgT_comm {s t : Sq} (h : t ∈ kgT s) : s ∈ kgT t := by
  have key : ∀ s t : Sq, t ∈ kgT s → s ∈ kgT t := by decide +kernel
  exact key s t h

/-- The first square of a ray does not depend on anything in between. -/
theorem kgT_ray : ∀ s t : Sq, t ∈ kgT s → ∃ e ∈ kingDirs, (ray s e).head? = some t := by
  decide +kernel

/-- A queen next to a square attacks it. -/
theorem queen_next {b : Board} {c : Color} {s t : Sq} (h : t ∈ kgT s) (hq : b t = some ⟨c, .queen⟩) :
    attacked b c s = true := by
  obtain ⟨e, he, hh⟩ := kgT_ray s t h
  have hf : firstMan b (ray s e) = some ⟨c, .queen⟩ := by
    cases hr : ray s e with
    | nil => rw [hr] at hh; cases hh
    | cons x l =>
      rw [hr] at hh
      have : x = t := by simpa using hh
      simp [firstMan, this, hq]
  simp only [attacked, Bool.or_eq_true, List.any_eq_true]
  rcases List.mem_append.1 he with he | he
  · exact .inl (.inr ⟨e, he, by simp [hf]⟩)
  · exact .inr ⟨e, he, by simp [hf]⟩

/-- No man of `c` other than its king can move to `t` (men of `c` on the board `b`, `t` occupied by the
other side). Pawns included. -/
def NoCapture (b : Board) (c : Color) (t : Sq) : Prop :=
  (∀ s ∈ knT t, b s ≠ some ⟨c, .knight⟩) ∧ (∀ s ∈ pawnT c t, b s ≠ some ⟨c, .pawn⟩) ∧
  (∀ e ∈ rookDirs, firstMan b (ray t e) ≠ some ⟨c, .rook⟩ ∧ firstMan b (ray t e) ≠ some ⟨c, .queen⟩) ∧
  (∀ e ∈ bishopDirs, firstMan b (ray t e) ≠ some ⟨c, .bishop⟩ ∧ firstMan b (ray t e) ≠ some ⟨c, .queen⟩)

theorem ray_back' (s : Sq) (e : Int × Int) (he : e ∈ kingDirs) (d : Sq) (hd : d ∈ ray s e) :
    ∃ e' ∈ kingDirs,
    (e ∈ rookDirs → e' ∈ rookDirs) ∧ (e ∈ bishopDirs → e' ∈ bishopDirs) ∧ s ∈ ray d e' ∧
    ((ray d e').takeWhile (· != s)).all (fun x => ((ray s e).takeWhile (· != d)).contains x) = true := by
  have h : (allSq.all fun s => kingDirs.all fun e => (ray s e).all fun d => kingDirs.any fun e' =>
      (!rookDirs.contains e || rookDirs.contains e') && (!bishopDirs.contains e || bishopDirs.contains e') &&
      (ray d e').contains s &&
      ((ray d e').takeWhile (· != s)).all (fun x => ((ray s e).takeWhile (· != d)).contains x)) = true := by
    decide +kernel
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h s (List.mem_finRange _)) e he) d hd
  obtain ⟨e', he', h2⟩ := List.any_eq_true.1 h1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h2
  obtain ⟨⟨⟨a, b⟩, c⟩, f⟩ := h2
  refine ⟨e', he', fun h => ?_, fun h => ?_, by simpa using c, f⟩
  · rcases a with a | a
    · have : rookDirs.contains e = true := by simpa using h
      rw [a] at this; cases this
    · simpa using a
  · rcases b with a | a
    · have : bishopDirs.contains e = true := by simpa using h
      rw [a] at this; cases this
    · simpa using a

theorem kgT_irrefl : ∀ s : Sq, s ∉ kgT s := by decide +kernel

theorem firstMan_of {b : Board} {s : Sq} {q : Piece} (hs : b s = some q) : ∀ l : List Sq, s ∈ l →
    (∀ x ∈ l.takeWhile (· != s), b x = none) → firstMan b l = some q
  | [], h, _ => by cases h
  | x :: l, h, hw => by
    by_cases e : x = s
    · simp [firstMan, e, hs]
    · have hx : b x = none := hw x (by simp [e])
      have h' : s ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      have := firstMan_of hs l h' fun y hy => hw y (by
        rw [List.takeWhile_cons, ite_eq_left (by simp [e])]; exact List.mem_cons_of_mem _ hy)
      simpa [firstMan, hx] using this

/-- A slider that can go from `s` to `t` is the first man seen from `t`. -/
theorem slide_first {b : Board} {ds : List (Int × Int)} {s t : Sq} {q : Piece} (hs : b s = some q)
    (hd : ∀ e ∈ ds, e ∈ kingDirs) (h : slideOk b ds s t = true) :
    ∃ e ∈ ds, ∃ e' ∈ kingDirs, (e ∈ rookDirs → e' ∈ rookDirs) ∧ (e ∈ bishopDirs → e' ∈ bishopDirs) ∧
      firstMan b (ray t e') = some q := by
  obtain ⟨e, he, h1, h2⟩ := slideOk_spec h
  obtain ⟨e', he', hr, hb, h3, h4⟩ := ray_back' s e (hd e he) t h1
  refine ⟨e, he, e', he', hr, hb, firstMan_of hs _ h3 fun x hx => h2 x ?_⟩
  have := List.all_eq_true.1 h4 x hx
  simpa using this

/-- Removing the men on `k`, where `k` is next to `t` and the ray from `t` over `k` ends at `k`,
does not end an attack on `t`, if the attacker is not a king next to `t`. -/
def Corner (k t : Sq) : Prop :=
  t ∈ kgT k ∧ (∀ f ∈ kgT k, f = t ∨ t ∈ kgT f) ∧ (∀ e ∈ kingDirs, k ∈ ray t e → ray t e = [k])

instance (k t : Sq) : Decidable (Corner k t) := by unfold Corner; infer_instance

theorem corners : Corner 0 9 ∧ Corner 7 14 ∧ Corner 56 49 ∧ Corner 63 54 := by decide +kernel

/-- **The mate.** -/
theorem queen_mate {p : Position} {k t src : Sq} (hc : Corner k t) {c : Color} (hturn : p.turn = c)
    (hk : ∀ s, p.board s = some ⟨c.opp, .king⟩ ↔ s = k)
    (hq : p.board src = some ⟨c, .queen⟩)
    (hslide : slideOk p.board kingDirs src t = true)
    (hfree : ((p.board t).any fun q => q.color == c) = false)
    (hsafe : kingSafe (setSq (setSq p.board src none) t (some ⟨c, .queen⟩)) c = true)
    (hno : NoCapture (setSq (setSq p.board src none) t (some ⟨c, .queen⟩)) c.opp t)
    (hprot : attacked (setSq (setSq (setSq p.board src none) t (some ⟨c.opp, .king⟩)) k none) c t = true) :
    Wins c p := by
  obtain ⟨hkt, hfl, -⟩ := hc
  have htk : t ≠ k := by
    intro e; rw [e] at hkt; exact kgT_irrefl _ hkt
  have hmb : moveBoard p ⟨src, t, none⟩ = setSq (setSq p.board src none) t (some ⟨c, .queen⟩) :=
    moveBoard_simple (m := ⟨src, t, none⟩) hq (by simp) (by simp)
  have hlegal : legal p ⟨src, t, none⟩ = true := by
    simp only [legal, hmb, hturn, hsafe, Bool.and_true, pseudoLegal, hq, hfree]
    simp [hslide]
  refine .move hturn hlegal ?_
  have hep : (apply p ⟨src, t, none⟩).ep = none := newEp_none (m := ⟨src, t, none⟩) hq (by simp)
  have ht2 : (apply p ⟨src, t, none⟩).turn = c.opp := by simp [apply, hturn]
  have hb2 : (apply p ⟨src, t, none⟩).board =
      setSq (setSq p.board src none) t (some ⟨c, .queen⟩) := hmb
  have hsk : src ≠ k := by
    intro e; have := (hk k).2 rfl; rw [← e, hq] at this
    exact absurd (congrArg Piece.kind (Option.some.inj this)) (by simp)
  generalize apply p ⟨src, t, none⟩ = q at hep ht2 hb2
  generalize hB : setSq (setSq p.board src none) t (some (⟨c, .queen⟩ : Piece)) = B at *
  have hBt : B t = some ⟨c, .queen⟩ := by rw [← hB]; simp [setSq]
  have hBk : B k = some ⟨c.opp, .king⟩ := by
    rw [← hB]; simp [setSq, Ne.symm htk, Ne.symm hsk, (hk k).2 rfl]
  have hBking : ∀ s, B s = some ⟨c.opp, .king⟩ → s = k := by
    intro s hs; rw [← hB] at hs; unfold setSq at hs
    split at hs
    · exact absurd (congrArg Piece.kind (Option.some.inj hs)) (by simp)
    · split at hs
      · cases hs
      · exact (hk s).1 hs
  have hchk : attacked q.board c k = true := by rw [hb2]; exact queen_next hkt hBt
  have hchk' : attacked q.board q.turn.opp k = true := by rw [ht2, Color.opp_opp]; exact hchk
  refine .mate ht2 ⟨fun m => ?_, kingSafe_false' ?_ hchk'⟩
  · -- no reply is legal
    cases hl : legal q m with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨s, d, pr⟩ := m
      simp only [legal, Bool.and_eq_true] at hl
      obtain ⟨hps, hks⟩ := hl
      unfold pseudoLegal at hps
      cases hs : q.board s with
      | none => simp [hs] at hps
      | some x =>
      obtain ⟨a, kd⟩ := x
      rw [hs] at hps
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hps
      obtain ⟨⟨ha, hd⟩, hmv⟩ := hps
      rw [ht2] at ha; subst ha
      by_cases hkd : kd = .king
      · subst hkd
        have hsk2 : s = k := hBking s (by rw [← hb2]; exact hs)
        subst hsk2
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmv
        obtain ⟨hpr, hmv⟩ := hmv
        subst hpr
        have hcas : isCastle q ⟨s, d, none⟩ = false := no_castle (by exact hchk')
        rcases hmv with hmv | hmv
        · have hdk := (mem_kgT s d).2 hmv
          have hm2 := moveBoard_simple (m := ⟨s, d, none⟩) hs (by simp) (fun h => kgT_file _ _ hdk h.2)
          simp only at hm2
          have hkd2 : moveBoard q ⟨s, d, none⟩ d = some ⟨c.opp, .king⟩ := by rw [hm2]; simp [setSq]
          have hds : d ≠ s := fun e => by rw [e] at hdk; exact kgT_irrefl _ hdk
          have hattd : attacked (moveBoard q ⟨s, d, none⟩) c d = true := by
            rcases hfl d hdk with e | e
            · subst e
              have : moveBoard q ⟨s, d, none⟩ =
                  setSq (setSq (setSq p.board src none) d (some ⟨c.opp, .king⟩)) s none := by
                rw [hm2, hb2, ← hB]; funext z; unfold setSq
                by_cases h1 : z = d
                · simp [h1, hds]
                · by_cases h2 : z = s <;> simp [h1, h2, Ne.symm hds]
              rw [this]; exact hprot
            · refine queen_next e ?_
              have hdt : t ≠ d := fun h => by rw [← h] at e; exact kgT_irrefl _ e
              rw [hm2, hb2]; simp [setSq, hdt, htk, hBt]
          have := kingSafe_false' hkd2 (by rw [Color.opp_opp]; exact hattd)
          rw [ht2, this] at hks; cases hks
        · rw [hcas] at hmv; cases hmv
      · -- another man: it must take the queen, which `hno` excludes
        have hsk3 : s ≠ k := fun e => by
          subst e; rw [hb2, hBk] at hs
          exact hkd (congrArg Piece.kind (Option.some.inj hs)).symm
        have hdk : d ≠ k := fun e => by subst e; rw [hb2, hBk] at hd; simp at hd
        by_cases hdt : d = t
        · subst hdt
          rw [hb2] at hs hmv
          obtain ⟨hn1, hn2, hn3, hn4⟩ := hno
          cases kd with
          | king => exact hkd rfl
          | knight =>
            simp only [Bool.and_eq_true] at hmv
            exact hn1 s ((knT_symm _ _).1 ((mem_knT s d).2 hmv.2)) hs
          | pawn =>
            simp only [pawnOk, hep, ht2, hb2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hBt] at hmv
            rcases hmv.2 with (h | h) | h
            · exact absurd h.2 (by simp)
            · exact absurd h.1.2 (by simp)
            · exact hn2 s (pawnT_from _ _ _ h.1) hs
          | rook =>
            simp only [Bool.and_eq_true] at hmv
            obtain ⟨e, he, e', -, h1, -, hf⟩ := slide_first hs (fun e he => List.mem_append_left _ he) hmv.2
            exact (hn3 e' (h1 he)).1 hf
          | bishop =>
            simp only [Bool.and_eq_true] at hmv
            obtain ⟨e, he, e', -, -, h1, hf⟩ := slide_first hs (fun e he => List.mem_append_right _ he) hmv.2
            exact (hn4 e' (h1 he)).1 hf
          | queen =>
            simp only [Bool.and_eq_true] at hmv
            obtain ⟨e, he, e', -, h1, h2, hf⟩ := slide_first hs (fun e he => he) hmv.2
            rcases List.mem_append.1 he with he | he
            · exact (hn3 e' (h1 he)).2 hf
            · exact (hn4 e' (h2 he)).2 hf
        · -- the queen stays and still attacks the king
          have hkeep : moveBoard q ⟨s, d, pr⟩ t = some ⟨c, .queen⟩ ∧
              moveBoard q ⟨s, d, pr⟩ k = some ⟨c.opp, .king⟩ := by
            have hst : s ≠ t := fun e => by
              subst e; rw [hb2, hBt] at hs
              exact Color.ne_opp c (congrArg Piece.color (Option.some.inj hs))
            have hpe : ¬ (kd = .pawn ∧ file s ≠ file d ∧ q.board d = none) := by
              rintro ⟨h1, h2, h3⟩; subst h1
              simp only [pawnOk, hep, ht2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmv
              rcases hmv.2 with (h | h) | h
              · exact h2 (push_file _ _ _ h.1).1
              · obtain ⟨_, _, _, _, _, _, hff⟩ := push2_back _ _ _ h.1.1.2 h.1.1.1
                exact h2 hff
              · rw [h3] at h; simp at h
            rw [moveBoard_simple (m := ⟨s, d, pr⟩) hs hpe (fun h => hkd h.1), hb2]
            simp [setSq, Ne.symm hdt, Ne.symm hst, Ne.symm hdk, Ne.symm hsk3, hBt, hBk]
          have := kingSafe_false' hkeep.2 (by rw [Color.opp_opp]; exact queen_next hkt hkeep.1)
          rw [ht2, this] at hks; cases hks
  · rw [ht2, hb2]; exact hBk
where
  kingSafe_false' {b : Board} {c : Color} {t : Sq} (hk : b t = some ⟨c, .king⟩)
      (ha : attacked b c.opp t = true) : kingSafe b c = false := by
    cases h : kingSafe b c with
    | false => rfl
    | true =>
      have := List.all_eq_true.1 h t (List.mem_finRange _)
      rw [hk] at this; simp [ha] at this

end Chess
