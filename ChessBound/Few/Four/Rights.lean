import ChessBound.Few.Retro

/-! Rights require the home pieces and a separate last mover. -/
namespace Chess.Few.Four

/-- The two home pairs cannot include the man that just moved. -/
private theorem five {u : Position} {w b d : Sq} (h : men u.board ≤ 4)
    (nw : w = 7 ∨ w = 0) (nb : b = 63 ∨ b = 56)
    (hw : u.board 4 = some ⟨.white,.king⟩ ∧ u.board w = some ⟨.white,.rook⟩)
    (hb : u.board 60 = some ⟨.black,.king⟩ ∧ u.board b = some ⟨.black,.rook⟩)
    (hd : (u.board d).isSome = true)
    (nd : d.val ≠ 4 ∧ d.val ≠ w.val ∧ d.val ≠ 60 ∧ d.val ≠ b.val) : False := by
  have ndp : [d,4,w,60,b].Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl)
      · exact nd.1 rfl
      · exact nd.2.1 rfl
      · exact nd.2.2.1 rfl
      · exact nd.2.2.2 rfl
    · rcases nw with rfl|rfl <;> rcases nb with rfl|rfl <;> decide
  unfold men cnt at h
  rw [List.countP_eq_length_filter] at h
  have sub : [d,4,w,60,b] ⊆ allSq.filter (fun s => (u.board s).isSome) := by
    intro s hs
    apply List.mem_filter.mpr
    refine ⟨mem_allSq s,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp [hw.1,hw.2,hb.1,hb.2,hd]
  have bad : 5 ≤ 4 := Nat.le_trans (ndp.length_le_of_subset sub) h
  omega

/-- With at most four men only one side can retain castling rights. -/
theorem oneSide {u : Position} (hu : Reachable u) (h : men u.board ≤ 4)
    (hw : u.castling.wk = true ∨ u.castling.wq = true)
    (hb : u.castling.bk = true ∨ u.castling.bq = true) : False := by
  have cr := (reachable_inv hu).castling
  cases hu with
  | start => exact (by decide +kernel : ¬ men initial.board ≤ 4) h
  | @step v m rv leg =>
    obtain ⟨k,hd⟩ := (Three.last (reachable_inv rv) leg).dst
    have occ : ((apply v m).board m.dst).isSome = true := by simp [apply,hd]
    rcases hw with hw|hw <;> rcases hb with hb|hb
    all_goals first
      | refine five h (.inl rfl) (.inl rfl) (cr.wk hw) (cr.bk hb) occ ?_
      | refine five h (.inl rfl) (.inr rfl) (cr.wk hw) (cr.bq hb) occ ?_
      | refine five h (.inr rfl) (.inl rfl) (cr.wq hw) (cr.bk hb) occ ?_
      | refine five h (.inr rfl) (.inr rfl) (cr.wq hw) (cr.bq hb) occ ?_
    all_goals
      simp [apply,newCastling] at hw hb ⊢
      omega

end Chess.Few.Four
