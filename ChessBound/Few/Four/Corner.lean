import ChessBound.Few.Retro

/-! A home pawn seals the only diagonal to a corner on its own back rank. -/
namespace Chess.Few.Four
open Three

variable {f g : Board} {s d p a : Sq} {c t : Color}

/-- A surviving home pawn was already there before the last move. -/
theorem homeBefore (h : Last f g t s d) (hr : rank p = pawnRank c)
    (hp : g p = some ⟨c,.pawn⟩) : f p = some ⟨c,.pawn⟩ := by
  by_cases hd : p = d
  · subst p
    cases h with
    | walk _ _ e => rw [e,mv_dst] at hp; cases hp
    | piece _ _ _ np _ _ e => rw [e,mv_dst] at hp; cases hp; contradiction
    | pawn _ _ _ arr dst _ _ =>
      rw [dst] at hp
      cases hp
      rcases arr with ⟨_,ne⟩|⟨r,_⟩
      · contradiction
      · cases c <;> simp [lastRank,pawnRank] at r hr <;> omega
    | castle _ _ dst _ _ => rw [dst] at hp; cases hp
  · exact h.keep hp hd (by simp)

/-- The geometry needed for a sealed square, checked below on four corners. -/
def Sealed (c : Color) (p a : Sq) : Prop :=
  rank p = pawnRank c ∧ rank a ≠ lastRank c ∧
  initial.board a ≠ some ⟨c,.bishop⟩ ∧
  ∀ x : Sq, x ≠ p →
    slideOk (fun i => if i = p then some ⟨c,.pawn⟩ else none) bishopDirs x a = false

/-- No game can put a bishop through a diagonal blocked since the opening. -/
theorem noSealedBishop (hs : Sealed c p a) {u : Position} (hu : Reachable u)
    (hp : u.board p = some ⟨c,.pawn⟩) : u.board a ≠ some ⟨c,.bishop⟩ := by
  induction hu with
  | start => exact hs.2.2.1
  | @step v m rv leg ih =>
    intro ha
    have h := Three.last (reachable_inv rv) leg
    have before := homeBefore h hs.1 hp
    by_cases e : a = m.dst
    · change moveBoard v m a = _ at ha
      rw [e] at ha
      have different : rank m.dst ≠ lastRank c := e ▸ hs.2.1
      have blocked := hs.2.2.2
      rw [e] at blocked
      generalize v.turn = t at h
      generalize moveBoard v m = g at h ha
      cases h with
      | walk _ _ eq => rw [eq,mv_dst] at ha; cases ha
      | piece _ _ _ _ src geo eq =>
        rw [eq,mv_dst] at ha
        cases ha
        have ne : m.src ≠ p := by intro h; rw [h,before] at src; cases src
        have z := Low.slide_mono (b := fun i => if i = p then some ⟨c,.pawn⟩ else none)
          (fun i hi => ite_eq_right (by intro h; rw [h,before] at hi; cases hi)) geo
        rw [blocked _ ne] at z
        contradiction
      | pawn _ _ _ arr dst _ _ =>
        rw [dst] at ha
        cases ha
        rcases arr with ⟨e,_⟩|⟨e,_⟩ <;> contradiction
      | castle _ _ dst _ _ => rw [dst] at ha; cases ha
    · exact ih before (h.keep ha e (by simp))

/-- All four home-corner obstructions, for arbitrary reachable material. -/
theorem corners {u : Position} (hu : Reachable u) :
    (u.board 9 = some ⟨.white,.pawn⟩ → u.board 0 ≠ some ⟨.white,.bishop⟩) ∧
    (u.board 14 = some ⟨.white,.pawn⟩ → u.board 7 ≠ some ⟨.white,.bishop⟩) ∧
    (u.board 49 = some ⟨.black,.pawn⟩ → u.board 56 ≠ some ⟨.black,.bishop⟩) ∧
    (u.board 54 = some ⟨.black,.pawn⟩ → u.board 63 ≠ some ⟨.black,.bishop⟩) := by
  refine ⟨noSealedBishop ?_ hu, noSealedBishop ?_ hu, noSealedBishop ?_ hu, noSealedBishop ?_ hu⟩
  all_goals unfold Sealed; decide +kernel

end Chess.Few.Four
