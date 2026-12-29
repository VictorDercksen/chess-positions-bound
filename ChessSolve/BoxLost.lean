import ChessSolve.BoxCheck

/-! # Boxes with the losing side to move and in check, and libraries of boxes -/

namespace Chess.Box
open Chess

/-- The side `c.opp` is to move, its king on `t` is in check `h`, and `l` answers every reply. -/
def lost (strict : Bool) (c : Color) (h : Hint) (l : List (Nat × Tree)) (n : Nat) (t : Sq) : Bool :=
  kingAt n c.opp t && Nat.beq (msk n t) (one (code c.opp .king)) && hit n c t h &&
    replies n c.opp t (stop n t h) fun n'' t' k => surely n'' c t' || answer strict c l k n'' t'

theorem lost_sound {strict : Bool} {c : Color} {h l n t} (hw : lost strict c h l n t = true)
    {p : Position} (hb : Mem n p.board) (ht : p.turn = c.opp) (hep : p.ep = none)
    (hside : strict = false → ∀ m, legal p m = true →
      SideL c l (key m.src m.dst m.promo) (apply p m)) : Wins c p := by
  simp only [lost, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨hka, hkt⟩, hh⟩, hr⟩ := hw
  have hk1 : p.board t = some ⟨c.opp, .king⟩ := enc_eq_code (one_mem hb hkt)
  have hatt : attacked p.board c t = true := hit_spec h hh (fun s _ => hb s)
  have key1 : ∀ m, legal p m = true → Wins c (apply p m) := by
    intro m hl
    obtain ⟨n'', t', hm, hf, hk⟩ := replies_spec hr hb ht hep hl
      (fun s => ⟨kingAt_spec hka hb, fun e => e ▸ hk1⟩)
      (by rw [Color.opp_opp]; exact hatt)
      (fun b' hb1 => by
        rw [Color.opp_opp]
        exact hit_spec h hh (fun s hs => by rw [hb1 s hs]; exact hb s))
      (stop_own hh hb)
    rcases Bool.or_eq_true _ _ ▸ hf with h1 | h1
    · have h2 := surely_spec h1 hm
      have h3 := kingSafe_false hk (by rw [Color.opp_opp]; exact h2)
      simp only [legal, Bool.and_eq_true] at hl
      rw [ht, h3] at hl; cases hl.2
    · refine answer_sound l _ n'' t' h1 _ hm ?_ (fun hs => hside hs m hl)
      simp [apply, ht, Color.opp_opp]
  by_cases he : ∃ m, legal p m = true
  · exact .reply ht he key1
  · refine .mate ht ⟨fun m => ?_, ?_⟩
    · cases hx : legal p m with
      | false => rfl
      | true => exact absurd ⟨m, hx⟩ he
    · rw [ht]; exact kingSafe_false hk1 (by rw [Color.opp_opp]; exact hatt)

/-- One entry of a library: the winner, the box, the square of the losing king, and a strategy with
the winner to move or with the losing side to move. -/
inductive Entry
  | win (c : Color) (T : Tree) (n : Nat) (t : Sq)
  | lost (c : Color) (h : Hint) (l : List (Nat × Tree)) (n : Nat) (t : Sq)

def Entry.ok : Entry → Bool
  | .win c T n t => Box.win false c T n t
  | .lost c h l n t => Box.lost false c h l n t

/-- The position is covered by the entry. -/
def Entry.Covers : Entry → Position → Prop
  | .win c T n _, p => Mem n p.board ∧ p.turn = c ∧ Side c T p
  | .lost c _ l n _, p => Mem n p.board ∧ p.turn = c.opp ∧ p.ep = none ∧
      ∀ m, legal p m = true → SideL c l (key m.src m.dst m.promo) (apply p m)

def Entry.winner : Entry → Color
  | .win c _ _ _ => c
  | .lost c _ _ _ _ => c

/-- Every position covered by an accepted entry is won for the winner of the entry. -/
theorem Entry.sound {e : Entry} (h : e.ok = true) {p : Position} (hp : e.Covers p) : Wins e.winner p := by
  cases e with
  | win c T n t => exact box_sound T n t h p hp.1 hp.2.1 fun _ => hp.2.2
  | lost c k l n t => exact lost_sound h hp.1 hp.2.1 hp.2.2.1 fun _ => hp.2.2.2

end Chess.Box
