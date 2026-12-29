import ChessSolve.BoxMove

/-! # Replies of the losing side

If the king of the side to move is certainly in check, a legal move is a king move or it goes to a
square that stops the check. `replies` tests all of these; `replies_spec` proves that none is missed. -/

namespace Chess.Box
open Chess

/-- Number of a move, used only to find the answer in a certificate. -/
def key (s d : Sq) (pr : Option Kind) : Nat :=
  s.val + 64 * d.val + 4096 * (match pr with | none => 0 | some k => kindIx k)

/-- Men sliding along `e`, walking back from the target. `g n s k` tests the move of a man of kind
`k` from `s`, where `n` already knows that the squares passed are empty. -/
def walkSrc (l : Color) (e : Nat) (g : Nat → Sq → Kind → Bool) : Nat → List Sq → Bool
  | _, [] => true
  | n, s :: r =>
    (!(msk n s).testBit (code l (dirKind e)) || g n s (dirKind e)) &&
    (!(msk n s).testBit (code l .queen) || g n s .queen) &&
    (Nat.beq (msk n s &&& 1) 0 || walkSrc l e g (put n s 1) r)

def promos (l : Color) (d : Sq) : List (Option Kind) :=
  if rank d == lastRank l then [some .queen, some .knight, some .rook, some .bishop] else [none]

/-- Squares from which a pawn of `l` can be pushed to `d`: one step, and two steps. -/
def pushT (l : Color) (d : Sq) : Option Sq := shift d (0, -fwd l)

/-- All replies are handled. `f n' t' k` is the test for the box `n'` after the move number `k`,
with the king of `l` on `t'`. -/
def replies (n : Nat) (l : Color) (t : Sq) (st : List Sq) (f : Nat → Sq → Nat → Bool) : Bool :=
  ((kgT t).all fun d => sub (msk n d) (allMask l) ||
    f (put (put n t 1) d (one (code l .king))) d (key t d none)) &&
  (st.all fun d =>
    ((knT d).all fun s => !(msk n s).testBit (code l .knight) ||
      f (put (put n s 1) d (one (code l .knight))) t (key s d none)) &&
    (dirs.all fun e => walkSrc l e
      (fun n s k => f (put (put n s 1) d (one (code l k))) t (key s d none)) n (rayT d e)) &&
    (Nat.beq (msk n d) 1 || (pawnT l d).all fun s => !(msk n s).testBit (code l .pawn) ||
      (promos l d).all fun pr =>
        f (put (put n s 1) d (one (code l (pr.getD .pawn)))) t (key s d pr)) &&
    (Nat.beq (msk n d &&& 1) 0 || (match pushT l d with
      | none => true
      | some s =>
        (!(msk n s).testBit (code l .pawn) || (promos l d).all fun pr =>
          f (put (put n s 1) d (one (code l (pr.getD .pawn)))) t (key s d pr)) &&
        (Nat.beq (msk n s &&& 1) 0 || (match pushT l s with
          | none => true
          | some r => !(msk n r).testBit (code l .pawn) || !(rank r == pawnRank l) ||
            f (put (put (put n s 1) r 1) d (one (code l .pawn))) t (key r d none))))))

theorem walkSrc_spec {l e g b s k} (hk : k = dirKind e ∨ k = .queen) (hs : b s = some ⟨l, k⟩) :
    ∀ (L : List Sq) (n : Nat), Mem n b → walkSrc l e g n L = true → s ∈ L →
      (∀ x ∈ L.takeWhile (· != s), b x = none) → ∃ n', Mem n' b ∧ g n' s k = true
  | [], _, _, _, h, _ => by cases h
  | x :: r, n, hb, h, hm, hw => by
    simp only [walkSrc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    by_cases e1 : x = s
    · subst e1
      have hbit := hb x
      rw [hs, show enc (some (⟨l, k⟩ : Piece)) = code l k from rfl] at hbit
      refine ⟨n, hb, ?_⟩
      rcases hk with hk | hk <;> subst hk
      · rcases h.1.1 with h1 | h1
        · rw [h1] at hbit; cases hbit
        · exact h1
      · rcases h.1.2 with h1 | h1
        · rw [h1] at hbit; cases hbit
        · exact h1
    · have hx : b x = none := hw x (by simp [e1])
      have hz : Nat.beq (msk n x &&& 1) 0 ≠ true := fun hz => by
        have := hb x; rw [hx, show enc none = 0 from rfl, and_one_testBit _ hz] at this; cases this
      rcases h.2 with h2 | h2
      · exact absurd h2 hz
      · refine walkSrc_spec hk hs r _ (mem_put_self hb x (by decide) (by rw [hx]; decide)) h2 ?_ ?_
        · rcases List.mem_cons.1 hm with h3 | h3
          · exact absurd h3.symm e1
          · exact h3
        · intro y hy
          refine hw y ?_
          rw [List.takeWhile_cons, ite_eq_left (by simp [e1])]
          exact List.mem_cons_of_mem _ hy

theorem opp_mem {e} (h : e ∈ dirs) : opp e ∈ dirs := by revert e; decide
theorem opp_opp {e} (h : e ∈ dirs) : opp (opp e) = e := by revert e; decide
theorem orth_opp {e} (h : e ∈ dirs) : orth (opp e) = orth e := by revert e; decide

theorem push_back : ∀ (c : Color) (s d : Sq), shift s (0, fwd c) = some d → pushT c d = some s := by
  intro c; cases c <;> decide +kernel

theorem push2_back : ∀ (c : Color) (s d : Sq), shift s (0, 2 * fwd c) = some d → rank s = pawnRank c →
    ∃ x, shift s (0, fwd c) = some x ∧ pushT c d = some x ∧ pushT c x = some s ∧
      (rank d == lastRank c) = false ∧ x ≠ s ∧ file s = file d := by
  intro c; cases c <;> decide +kernel

theorem promo_mem {l d pr} (h : (if rank d == lastRank l then isPromo pr else pr == none) = true) :
    pr ∈ promos l d := by
  unfold promos
  split at h
  · rename_i hr
    rw [ite_eq_left hr]
    revert h; cases pr with
    | none => intro h; cases h
    | some k => cases k <;> intro h <;> first | (cases h; done) | simp
  · rename_i hr
    rw [ite_eq_right hr]
    have : pr = none := by simpa using h
    simp [this]

theorem mem_two {n b s d v x} (hb : Mem n b) (hv : v < 2 ^ 16) (hx : v.testBit (enc x) = true) :
    Mem (put (put n s 1) d v) (setSq (setSq b s none) d x) :=
  mem_setSq (mem_setSq hb s (by decide) (by decide)) d hv hx

/-- The side to move is in check, so it cannot castle. -/
theorem no_castle {p : Position} {m : Move} (hk : attacked p.board p.turn.opp m.src = true) :
    isCastle p m = false := by
  cases h : isCastle p m with
  | false => rfl
  | true =>
    simp only [isCastle, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    have hs : safeAt p.board p.turn 4 (homeRank p.turn) = true := by
      rcases h4 with h4 | h4
      · exact h4.1.2
      · exact h4.1.2
    have he : mkSq ((4 : Nat) : Int) ((homeRank p.turn : Nat) : Int) = some m.src := by
      have key : ∀ s : Sq, mkSq (file s) (rank s) = some s := by decide +kernel
      have := key m.src; rw [h2, h1] at this; exact this
    unfold safeAt at hs
    rw [he] at hs
    simp [hk] at hs

/-- Every legal reply is covered: the test `f` succeeded for a box that contains the new board, with
the king on the square used in the test. -/
theorem replies_spec {n l t st f} (h : replies n l t st f = true) {p : Position} {m : Move}
    (hb : Mem n p.board) (ht : p.turn = l) (hep : p.ep = none) (hl : legal p m = true)
    (hking : ∀ s, p.board s = some ⟨l, .king⟩ ↔ s = t)
    (hatt : attacked p.board l.opp t = true)
    (hstop : ∀ b' : Board, (∀ s ∈ st, b' s = p.board s) → attacked b' l.opp t = true)
    (hown : ∀ s ∈ st, ∀ k, p.board s ≠ some ⟨l, k⟩) :
    ∃ n' t', Mem n' (moveBoard p m) ∧ f n' t' (key m.src m.dst m.promo) = true ∧
      moveBoard p m t' = some ⟨l, .king⟩ := by
  obtain ⟨src, dst, pr⟩ := m
  simp only [replies, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hK, hS⟩ := h
  simp only [legal, Bool.and_eq_true] at hl
  obtain ⟨hps, hsafe⟩ := hl
  unfold pseudoLegal at hps
  cases hq : p.board src with
  | none => rw [hq] at hps; simp at hps
  | some q =>
  obtain ⟨c, k⟩ := q
  rw [hq] at hps
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hps
  obtain ⟨⟨hc, hfree⟩, hmv⟩ := hps
  rw [ht] at hc; subst hc
  have hsrc := hb src
  rw [hq, show enc (some (⟨c, k⟩ : Piece)) = code c k from rfl] at hsrc
  by_cases hkk : k = .king
  · -- king moves
    subst hkk
    have hst : src = t := (hking src).1 hq
    subst hst
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmv
    obtain ⟨hpr, hmv⟩ := hmv
    subst hpr
    have hcas : isCastle p ⟨src, dst, none⟩ = false := no_castle (by rw [ht]; exact hatt)
    rcases hmv with hmv | hmv
    · have hd := (mem_kgT src dst).2 hmv
      have hmb := moveBoard_simple (m := ⟨src, dst, none⟩) hq (by simp) (fun h => kgT_file _ _ hd h.2)
      simp only at hmb
      rcases Bool.or_eq_true _ _ ▸ hK dst hd with h1 | h1
      · obtain ⟨q, hq1, hq2⟩ := allMask_spec (sub_spec h1 (hb dst))
        rw [hq1] at hfree; simp [hq2] at hfree
      · refine ⟨_, _, ?_, h1, ?_⟩
        · rw [hmb]; exact mem_two hb (one_lt (code_lt _ _)) (one_self _)
        · rw [hmb]; simp [setSq]
    · rw [hcas] at hmv; cases hmv
  · -- other men: the king stays, so the target must stop the check
    have hne : src ≠ t := fun e => hkk (by
      have := (hking t).2 rfl; rw [← e, hq] at this; simpa using this)
    have hdt : dst ≠ t := fun e => by
      have := (hking t).2 rfl; rw [← e] at this; rw [this] at hfree; simp at hfree
    have hpawnEmpty : k = .pawn → file src ≠ file dst → p.board dst ≠ none := by
      intro hk hf hn; subst hk
      simp only [pawnOk, hep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmv
      rcases hmv.2 with (h | h) | h
      · rw [ht] at h; exact hf (push_file c _ _ h.1).1
      · rw [ht] at h
        obtain ⟨_, _, _, _, _, _, hff⟩ := push2_back c _ _ h.1.1.2 h.1.1.1
        exact hf hff
      · rw [hn] at h; simp at h
    have hmb := moveBoard_simple (m := ⟨src, dst, pr⟩) hq (fun h => hpawnEmpty h.1 h.2.1 h.2.2)
      (fun h => hkk h.1)
    simp only at hmb
    have hkt : moveBoard p ⟨src, dst, pr⟩ t = some ⟨c, .king⟩ := by
      rw [hmb]; simp [setSq, Ne.symm hne, Ne.symm hdt, (hking t).2 rfl]
    have hdst : dst ∈ st := by
      apply Classical.byContradiction
      intro hn
      have := hstop (moveBoard p ⟨src, dst, pr⟩) (fun s hs => by
        rw [hmb]
        have h1 : s ≠ dst := fun e => hn (e ▸ hs)
        have h2 : s ≠ src := fun e => hown s hs k (e ▸ hq)
        simp [setSq, h1, h2])
      have h2 := List.all_eq_true.1 hsafe t (List.mem_finRange _)
      rw [hkt, ht] at h2; simp [this] at h2
    have hD := hS dst hdst
    obtain ⟨⟨⟨hN, hR⟩, hC⟩, hP⟩ := hD
    -- a man that is not a pawn
    have plain : ∀ {n'}, pr = none → Mem n' p.board →
        f (put (put n' src 1) dst (one (code c k))) t (key src dst none) = true →
        ∃ n'' t', Mem n'' (moveBoard p ⟨src, dst, pr⟩) ∧ f n'' t' (key src dst pr) = true ∧
          moveBoard p ⟨src, dst, pr⟩ t' = some ⟨c, .king⟩ := by
      intro n' hp hb' hf
      subst hp
      refine ⟨_, _, ?_, hf, hkt⟩
      rw [hmb]; exact mem_two hb' (one_lt (code_lt _ _)) (one_self _)
    have slider : ∀ ds, (∀ d ∈ ds, ∃ e ∈ dirs, vec e = d ∧ (k = dirKind e ∨ k = .queen)) → pr = none →
        slideOk p.board ds src dst = true →
        ∃ n'' t', Mem n'' (moveBoard p ⟨src, dst, pr⟩) ∧ f n'' t' (key src dst pr) = true ∧
          moveBoard p ⟨src, dst, pr⟩ t' = some ⟨c, .king⟩ := by
      intro ds hds hp hsl
      obtain ⟨d, hd, h1, h2⟩ := slideOk_spec hsl
      obtain ⟨e, he, hv, hke⟩ := hds d hd
      subst hv
      rw [← rayT_eq src e he] at h1 h2
      obtain ⟨h3, h4⟩ := ray_back src e he dst h1
      have hke' : k = dirKind (opp e) ∨ k = .queen := by
        unfold dirKind at *; rw [orth_opp he]; exact hke
      obtain ⟨n', hb', hg⟩ := walkSrc_spec hke' hq _ n hb (hR (opp e) (opp_mem he)) h3
        (fun x hx => h2 x (h4 x hx))
      exact plain hp hb' hg
    have pawnMove : ∀ {n'}, Mem n' p.board → k = .pawn → pr ∈ promos c dst →
        ((promos c dst).all fun pr =>
          f (put (put n' src 1) dst (one (code c (pr.getD .pawn)))) t (key src dst pr)) = true →
        ∃ n'' t', Mem n'' (moveBoard p ⟨src, dst, pr⟩) ∧ f n'' t' (key src dst pr) = true ∧
          moveBoard p ⟨src, dst, pr⟩ t' = some ⟨c, .king⟩ := by
      intro n' hb' hk hp hall
      refine ⟨_, _, ?_, List.all_eq_true.1 hall pr hp, hkt⟩
      rw [hmb]
      refine mem_two hb' (one_lt (code_lt _ _)) ?_
      subst hk
      cases pr <;> exact one_self _
    cases k with
    | king => exact absurd rfl hkk
    | knight =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmv
      have h1 := (knT_symm _ _).1 ((mem_knT src dst).2 hmv.2)
      have h2 := hN src h1
      rw [hsrc] at h2
      exact plain hmv.1 hb (by simpa using h2)
    | bishop =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmv
      refine slider _ (fun d hd => ?_) hmv.1 hmv.2
      obtain ⟨e, he, ho, hv⟩ := vec_surj.2.1 hd
      exact ⟨e, he, hv, .inl (by simp [dirKind, ho])⟩
    | rook =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmv
      refine slider _ (fun d hd => ?_) hmv.1 hmv.2
      obtain ⟨e, he, ho, hv⟩ := vec_surj.1 hd
      exact ⟨e, he, hv, .inl (by simp [dirKind, ho])⟩
    | queen =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hmv
      refine slider _ (fun d hd => ?_) hmv.1 hmv.2
      obtain ⟨e, he, hv⟩ := vec_surj.2.2 hd
      exact ⟨e, he, hv, .inr rfl⟩
    | pawn =>
      simp only [pawnOk, hep, ht, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmv
      obtain ⟨hpr, hmv⟩ := hmv
      have hpm : pr ∈ promos c dst := promo_mem (by simpa using hpr)
      rcases hmv with (⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨h1, h2⟩
      · -- one step
        rw [push_back c _ _ h1] at hP
        have hz : Nat.beq (msk n dst &&& 1) 0 = false := by
          cases hz : Nat.beq (msk n dst &&& 1) 0 with
          | false => rfl
          | true => have := hb dst; rw [h2, show enc none = 0 from rfl, and_one_testBit _ hz] at this; cases this
        simp only [hz, Bool.false_or, hsrc, Bool.not_true, Bool.and_eq_true] at hP
        exact pawnMove hb rfl hpm hP.1
      · -- two steps
        obtain ⟨x, hx1, hx2, hx3, hx4, hx5, -⟩ := push2_back c _ _ h2 h1
        rw [hx1] at h4
        have h4 : p.board x = none := by simpa using h4
        rw [hx2] at hP
        have hz : ∀ y, p.board y = none → Nat.beq (msk n y &&& 1) 0 = false := fun y hy => by
          cases hz : Nat.beq (msk n y &&& 1) 0 with
          | false => rfl
          | true => have := hb y; rw [hy, show enc none = 0 from rfl, and_one_testBit _ hz] at this; cases this
        simp only [hz dst h3, hz x h4, hx3, Bool.false_or, hsrc, Bool.not_true, Bool.and_eq_true, h1,
          beq_self_eq_true] at hP
        have hpn : pr = none := by
          have hx4 : rank dst ≠ lastRank c := by simpa using hx4
          rw [ite_eq_right hx4] at hpr; simpa using hpr
        exact plain hpn (mem_put_self hb x (by decide) (by rw [h4]; decide)) hP.2
      · -- captures
        have h1 := pawnT_from c _ _ h1
        have hcap : p.board dst ≠ none := fun e => by rw [e] at h2; simp at h2
        have hz : Nat.beq (msk n dst) 1 = false := by
          cases hz : Nat.beq (msk n dst) 1 with
          | false => rfl
          | true => exact absurd (empty_mem hb hz) hcap
        have := hC
        simp only [hz, Bool.false_or, List.all_eq_true] at this
        have := this src h1
        rw [hsrc] at this
        exact pawnMove hb rfl hpm (List.all_eq_true.2 (by simpa using this))

end Chess.Box
