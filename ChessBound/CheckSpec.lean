import ChessBound.CheckDouble
/-!
# Use of the check conditions

`atkFrom` agrees with `attacked` of the rules, and the three conditions are restated without lists.
-/

namespace Chess

theorem takeWhile_all {f : Int → Option Sq} {Q : Sq → Bool} {dst : Sq} {n : Int} (l : List Int)
    (hl : l.Pairwise (· < ·)) (hn : n ∈ l) (h : f n = some dst)
    (he : ∀ j ∈ l, j < n → ∀ u, f j = some u → Q u = true) :
    ((l.filterMap f).takeWhile (· != dst)).all Q = true := by
  induction l with
  | nil => cases hn
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases hn with
    | head => rw [List.filterMap_cons_some h, List.takeWhile_cons_of_neg (by simp)]; rfl
    | tail _ hn =>
      have ih' := ih hl.2 hn (fun j hj => he j (List.mem_cons_of_mem _ hj))
      cases ha : f a with
      | none => rw [List.filterMap_cons_none ha]; exact ih'
      | some u =>
        rw [List.filterMap_cons_some ha]
        by_cases hu : u = dst
        · rw [List.takeWhile_cons_of_neg (by simp [hu])]; rfl
        · rw [List.takeWhile_cons_of_pos (by simp [hu]), List.all_cons, ih', Bool.and_true]
          exact he a List.mem_cons_self (hl.1 n hn) u ha

theorem LineAt.slide {b : Board} {k x : Sq} {d : Int × Int} {n : Int} {ds : List (Int × Int)}
    (h : LineAt b k x d n) (hd : d ∈ ds) : slideOk b ds k x = true := by
  unfold slideOk
  rw [List.any_eq_true]
  refine ⟨d, hd, ?_⟩
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  have hn := mem_steps.mpr h.1
  refine ⟨List.mem_filterMap.2 ⟨n, hn, h.2.1⟩, takeWhile_all steps steps_sorted hn h.2.1 ?_⟩
  intro j hj hjn u hu
  rw [h.2.2 j (mem_steps.mp hj).1 hjn u hu]; rfl

/-- `atkFrom` in terms of `Hits`. -/
theorem atkFrom_iff {b : Board} {c : Color} {k x : Sq} :
    atkFrom b c k x = true ↔ ∃ kd, b x = some ⟨c, kd⟩ ∧ Hits b c k x kd := by
  refine ⟨atkFrom_spec, ?_⟩
  rintro ⟨kd, hx, h⟩
  unfold atkFrom
  rw [hx]
  simp only [beq_self_eq_true, Bool.true_and]
  rcases h with ⟨rfl, d, hd, h⟩ | ⟨rfl, d, hd, h⟩ | ⟨rfl, h⟩ | ⟨d, n, hs, h⟩
  · simp only [List.any_eq_true, beq_iff_eq]; exact ⟨d, hd, h⟩
  · simp only [List.any_eq_true, beq_iff_eq]; exact ⟨d, hd, h⟩
  · simpa using h
  · have hk := hs.king
    rcases hs with ⟨rfl | rfl, hd⟩ | ⟨rfl | rfl, hd⟩
    · exact h.slide hd
    · exact h.slide hk
    · exact h.slide hd
    · exact h.slide hk

theorem firstMan_line {b : Board} {k : Sq} {d : Int × Int} {v : Piece}
    (h : firstMan b (ray k d) = some v) : ∃ x n, LineAt b k x d n ∧ b x = some v := by
  have key : ∀ l : List Int, l.Pairwise (· < ·) →
      (l.filterMap fun j : Int => shift k (j * d.1, j * d.2)).findSome? b = some v →
      ∃ x, ∃ n ∈ l, shift k (n * d.1, n * d.2) = some x ∧ b x = some v ∧
        ∀ j ∈ l, j < n → ∀ u, shift k (j * d.1, j * d.2) = some u → b u = none := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro hl h
      rw [List.pairwise_cons] at hl
      cases ha : shift k (a * d.1, a * d.2) with
      | none =>
        rw [List.filterMap_cons_none (f := fun j : Int => shift k (j * d.1, j * d.2)) ha] at h
        obtain ⟨x, n, hn, h1, h2, h3⟩ := ih hl.2 h
        refine ⟨x, n, List.mem_cons_of_mem _ hn, h1, h2, ?_⟩
        intro j hj hjn u hu
        cases hj with
        | head => rw [ha] at hu; cases hu
        | tail _ hj => exact h3 j hj hjn u hu
      | some s =>
        rw [List.filterMap_cons_some (f := fun j : Int => shift k (j * d.1, j * d.2)) ha,
          List.findSome?_cons] at h
        cases hb : b s with
        | some w =>
          rw [hb] at h
          refine ⟨s, a, List.mem_cons_self, ha, by rw [hb]; exact h, ?_⟩
          intro j hj hja
          cases hj with
          | head => omega
          | tail _ hj => have := hl.1 j hj; omega
        | none =>
          rw [hb] at h
          obtain ⟨x, n, hn, h1, h2, h3⟩ := ih hl.2 h
          refine ⟨x, n, List.mem_cons_of_mem _ hn, h1, h2, ?_⟩
          intro j hj hjn u hu
          cases hj with
          | head => rw [ha] at hu; cases hu; exact hb
          | tail _ hj => exact h3 j hj hjn u hu
  obtain ⟨x, n, hn, h1, h2, h3⟩ := key steps steps_sorted h
  exact ⟨x, n, ⟨mem_steps.mp hn, h1, fun j g1 g2 =>
    h3 j (mem_steps.mpr ⟨g1, by have := mem_steps.mp hn; omega⟩) g2⟩, h2⟩

/-- A square is attacked in the sense of the rules iff some man attacks it. -/
theorem attacked_iff {b : Board} {c : Color} {k : Sq} :
    attacked b c k = true ↔ ∃ x, atkFrom b c k x = true := by
  constructor
  · intro h
    have get : ∀ {x : Sq} {kd : Kind}, b x = some ⟨c, kd⟩ → Hits b c k x kd →
        ∃ x, atkFrom b c k x = true := fun h1 h2 => ⟨_, atkFrom_iff.2 ⟨_, h1, h2⟩⟩
    unfold attacked at h
    simp only [Bool.or_eq_true, List.any_eq_true, Option.any_eq_true, beq_iff_eq] at h
    rcases h with (((⟨d, hd, x, h1, h2⟩ | ⟨d, hd, x, h1, h2⟩) | ⟨d, hd, x, h1, h2⟩) |
      ⟨d, hd, h⟩) | ⟨d, hd, h⟩
    · exact get h2 (.inl ⟨rfl, d, hd, h1⟩)
    · exact get h2 (.inr (.inl ⟨rfl, d, hd, h1⟩))
    · refine get h2 (.inr (.inr (.inl ⟨rfl, ?_⟩)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact .inl h1
      · exact .inr h1
    · rcases h with h | h <;> obtain ⟨x, n, h1, h2⟩ := firstMan_line h
      · exact get h2 (.inr (.inr (.inr ⟨d, n, .inl ⟨.inl rfl, hd⟩, h1⟩)))
      · exact get h2 (.inr (.inr (.inr ⟨d, n, .inl ⟨.inr rfl, hd⟩, h1⟩)))
    · rcases h with h | h <;> obtain ⟨x, n, h1, h2⟩ := firstMan_line h
      · exact get h2 (.inr (.inr (.inr ⟨d, n, .inr ⟨.inl rfl, hd⟩, h1⟩)))
      · exact get h2 (.inr (.inr (.inr ⟨d, n, .inr ⟨.inr rfl, hd⟩, h1⟩)))
  · rintro ⟨x, h⟩
    obtain ⟨kd, h1, h2⟩ := atkFrom_spec h
    exact attacked_of h1 h2

/-! ## The conditions without lists -/

theorem NearCheck.unique {p : Position} (h : NearCheck p) {k x y : Sq}
    (hk : p.board k = some ⟨p.turn, .king⟩) (hx : atkFrom p.board p.turn.opp k x = true)
    (hy : atkFrom p.board p.turn.opp k y = true) (hnx : nearSq k x = true)
    (hny : nearSq k y = true) : x = y := by
  have h1 := atKing_spec h hk
  rw [decide_eq_true_eq, List.countP_eq_length_filter] at h1
  have mx : x ∈ (checkers p.board p.turn.opp k).filter (nearSq k) :=
    List.mem_filter.2 ⟨mem_checkers.2 hx, hnx⟩
  have my : y ∈ (checkers p.board p.turn.opp k).filter (nearSq k) :=
    List.mem_filter.2 ⟨mem_checkers.2 hy, hny⟩
  revert h1 mx my
  generalize (checkers p.board p.turn.opp k).filter (nearSq k) = l
  intro h1 mx my
  match l, h1 with
  | [], _ => cases mx
  | [z], _ => simp at mx my; rw [mx, my]
  | _ :: _ :: _, h1 => simp at h1

/-- Any two checkers of a reachable position form a possible double check. -/
theorem reachable_pair {p : Position} (h : Reachable p) {k x y : Sq}
    (hk : p.board k = some ⟨p.turn, .king⟩) (hx : atkFrom p.board p.turn.opp k x = true)
    (hy : atkFrom p.board p.turn.opp k y = true) (hne : x ≠ y) :
    okPair p.board p.turn.opp k x y = true := by
  cases h with
  | start =>
    rw [initial_king k hk] at hx
    have := mem_checkers.2 hx
    rw [show checkers initial.board initial.turn.opp 4 = [] from no_check_initial] at this
    cases this
  | @step p m hp hl =>
    simp only [apply, opp_opp] at hk hx hy ⊢
    exact double_step (reachable_inv hp) hl hk hx hy hne

end Chess
