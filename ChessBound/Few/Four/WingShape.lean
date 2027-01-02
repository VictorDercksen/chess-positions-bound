import ChessBound.Few.Four.Wings

namespace Chess.Few.Four.Wings

def held (c : Color) := [Three.home c, left c, right c]

/-- Neither home rook nor the home king could just have moved. -/
private theorem untouched {c : Color} {v : Position} {m : Move}
    (h : (apply v m).castling = flags c) : m.dst ∉ held c := by
  cases c <;>
    simp [apply,newCastling,flags,held,Three.home,left,right] at h ⊢
  · exact ⟨fun e => h.1.1.2.2 (congrArg Fin.val e),h.2.1.2.2,fun e => h.1.2.2 (congrArg Fin.val e)⟩
  · exact ⟨fun e => h.2.2.1.1.2.2 (congrArg Fin.val e),fun e => h.2.2.2.2.2 (congrArg Fin.val e),
        fun e => h.2.2.1.2.2 (congrArg Fin.val e)⟩

/-- Identify the home pieces supplied by the two rights. -/
private theorem homes {c : Color} {u : Position} (inv : CastlingInv u)
    (e : u.castling = flags c) :
    u.board (Three.home c) = some ⟨c,.king⟩ ∧ u.board (left c) = some ⟨c,.rook⟩ ∧
      u.board (right c) = some ⟨c,.rook⟩ := by
  cases c with
  | white =>
    have a := inv.wk (by rw [e]; rfl)
    exact ⟨a.1,(inv.wq (by rw [e]; rfl)).2,a.2⟩
  | black =>
    have a := inv.bk (by rw [e]; rfl)
    exact ⟨a.1,(inv.bq (by rw [e]; rfl)).2,a.2⟩

/-- The only possible last arrival is the other king. -/
theorem shape {u : Position} (hr : Reachable u) (h : men u.board ≤ 4)
    {c : Color} (e : u.castling = flags c) :
    ∃ s, s ∉ held c ∧ u = pos (c,s) := by
  have inv := reachable_inv hr
  obtain ⟨hk,hl,hq⟩ := homes inv.castling e
  obtain ⟨s,hs⟩ := locate inv.board c.opp
  have free : s ∉ held c := by
    simp only [held,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl)
    · rw [hk] at hs
      exact opp_ne c (congrArg Piece.color (Option.some.inj hs.symm))
    · rw [hl] at hs; simp at hs
    · rw [hq] at hs; simp at hs
  have nd : (s :: held c).Nodup :=
    List.nodup_cons.mpr ⟨free,by cases c <;> decide⟩
  have empty (x : Sq) (hx : x ∉ s :: held c) : u.board x = none := by
    cases ex : u.board x with
    | none => rfl
    | some pc =>
      have sub : x :: s :: held c ⊆ allSq.filter (fun j => (u.board j).isSome) := by
        intro j hj
        refine List.mem_filter.mpr ⟨mem_allSq _,?_⟩
        simp only [held,List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp [ex,hs,hk,hl,hq]
      unfold men cnt at h
      rw [List.countP_eq_length_filter] at h
      have bad : 5 ≤ 4 := Nat.le_trans
        ((List.nodup_cons.mpr ⟨hx,nd⟩).length_le_of_subset sub) h
      omega
  have b : u.board = (pos (c,s)).board := by
    funext x
    simp only [pos]
    split
    · rename_i a; exact a.symm ▸ hs
    split
    · rename_i a; exact a.symm ▸ hk
    split
    · rename_i a
      rcases a with rfl|rfl
      · exact hl
      · exact hq
    · rename_i a b d
      apply empty
      simp only [held,List.mem_cons,List.not_mem_nil,or_false]
      exact fun h => d ((h.resolve_left a).resolve_left b)
  have ep : u.ep = none := by
    cases eq : u.ep with
    | none => rfl
    | some t =>
      obtain ⟨_,_,_,_,_,_,_,_,hp,_⟩ := inv.ep _ eq
      rw [b] at hp
      simp only [pos] at hp
      split at hp
      · simp at hp
      split at hp
      · simp at hp
      split at hp <;> simp at hp
  have turn : u.turn = c := by
    cases hr with
    | start => cases c <;> cases e
    | @step v m rv leg =>
      obtain ⟨k,hd⟩ := (Three.last (reachable_inv rv) leg).dst
      have eq : m.dst = s := by
        apply Classical.byContradiction
        intro ne
        have no := empty m.dst (by simpa [ne] using untouched e)
        change moveBoard v m m.dst = none at no
        rw [hd] at no; contradiction
      change moveBoard v m s = _ at hs
      rw [eq,hs] at hd
      change v.turn.opp = c
      rw [← show c.opp = v.turn from congrArg Piece.color (Option.some.inj hd),opp_opp]
  refine ⟨s,free,?_⟩
  cases u
  exact (Position.mk.injEq ..).mpr ⟨b,turn,e,ep⟩

end Chess.Few.Four.Wings
