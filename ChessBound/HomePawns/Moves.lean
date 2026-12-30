import ChessBound.HomePawns.Turn
import ChessBound.HomePawns.Flood

namespace Chess.HomePawns.Bits

theorem Fits.on {r t} (h : Fits r t) (a) : board r t (loc t a) = some (man a) := by
  rw [painted]
  rcases axes a with rfl|rfl|rfl|rfl <;>
    simp [put,setSq,show ∀ i j, loc t i = loc t j ↔ i = j from fun _ _ =>
      ⟨@h.inj _ _,congrArg _⟩]

theorem off (r t s) (h : ∀ i, loc t i ≠ s) : board r t s = base r s := by
  simp [board,h]

theorem update {r q t u a b c}
    (old : Visit (pos r t c)) (ok : edge (pos r t c) ⟨a,b,none⟩)
    (empty : board q u a = none) (moved : board q u b = board r t a)
    (same : ∀ s, s ≠ a → s ≠ b → board q u s = board r t s)
    (rightsEq : newCastling (rights r) ⟨a,b,none⟩ = rights q) :
    Visit (pos q u c.opp) := by
  have eq : play (pos r t c) ⟨a,b,none⟩ = pos q u c.opp := by
    simp only [play,pos,rightsEq]
    congr 1
    funext s
    by_cases hb : s = b
    · simp [hb,setSq,moved]
    by_cases ha : s = a
    · rw [setSq_ne _ _ hb,ha,setSq_same,empty]
    rw [setSq_ne _ _ hb,setSq_ne _ _ ha,same s ha hb]
  rw [← eq]
  exact .step old ok

set_option maxHeartbeats 4000000 in
theorem no_touch : ∀ r s, base r s = none →
    newCastling (rights r) ⟨s,s,none⟩ = rights r := by decide +kernel

private theorem combine (k : Castling) (a b : Sq)
    (x : newCastling k ⟨a,a,none⟩ = k) (y : newCastling k ⟨b,b,none⟩ = k) :
    newCastling k ⟨a,b,none⟩ = k := by
  cases k
  simp only [newCastling, Castling.mk.injEq, Bool.or_self, Bool.not_or] at *
  obtain ⟨w,x,y,z⟩ := x
  rename_i v
  obtain ⟨a,b,c,d⟩ := v
  exact ⟨by grind, by grind, by grind, by grind⟩

theorem vacancy {r t u i} (h : Fits r u)
    (fixed : ∀ j, j ≠ i → loc t j = loc u j) (diff : loc t i ≠ loc u i) :
    board r t (loc u i) = none := by
  rw [off,h.clear]
  intro j
  by_cases e : j = i
  · exact e ▸ diff
  rw [fixed j e]
  exact h.diff e

theorem knight {r t u i} (h : Fits r t) (k : Fits r u)
    (old : Visit (pos r t (owner i))) (safe : danger (board r t) (owner i) = false)
    (fixed : ∀ j, j ≠ i → loc t j = loc u j)
    (diff : loc t i ≠ loc u i) (jump : travel .knight (loc t i) (loc u i)) :
    Visit (pos r u (owner i).opp) := by
  apply update (a := loc t i) (b := loc u i) old
  · simp [edge,route,pos,safe,h.on,man,vacancy k fixed diff,jump]
  · exact vacancy h (fun j e => (fixed j e).symm) diff.symm
  · rw [h.on,k.on]
  · intro s x y
    have eq (j) : loc u j = s ↔ loc t j = s := by
      by_cases e : j = i
      · subst j; simp [Ne.symm x, Ne.symm y]
      rw [fixed _ e]
    simp only [board,eq]
  · exact combine _ _ _ (no_touch _ _ (h.clear _)) (no_touch _ _ (k.clear _))

end Chess.HomePawns.Bits
