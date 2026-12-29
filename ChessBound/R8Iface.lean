import ChessBound.R6IfaceE
import ChessBound.R8Const
/-!
# Own table for two checkers

`TableS2M`: as `TableS2N` of `R6IfaceE` with constants and factors of its own. Same hypotheses, weights (`wt62`), factors `rT` for the kinds of the checkers and
term for bad shapes. Nothing depends on the distance to which the lines through `D`'s king are followed.
-/

namespace Chess.R8
open Count R5 T R6

def d2N (td n a b f : Nat) : Nat := ((((if td < 3 then dXE else dXI).getD n []).getD a []).getD b []).getD f 0
def g2N (tm td n : Nat) : Nat := ((gX.getD (grp6 tm) []).getD td []).getD n 0
def gB2N (tm td n : Nat) : Nat := ((gXB.getD (grp6 tm) []).getD td []).getD n 0

theorem gB2N_le (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) : gB2N tm td n * 1000 ≤ g2N tm td n * (1000 + rhoT.getD n 0) :=
  fac_le_aux (F := gX) (B := gXB) (r := rhoT) (by decide +kernel) tm hd hn

/-- S2 for the types `lo ≤ td < hi` of `D`'s king, own table. -/
def TableS2M (lo hi : Nat) : Prop := ∀ tm < 6, ∀ td < hi, lo ≤ td → ∀ (ty : DC.PTy) (l : List Of) (mk : List Mark) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6E c l → MkOK ty c mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l mk * 16 * 100 * 2 ^ 20 * 512 ^ l.length ≤
    (if badC l = true then gB2N tm td (l.length + mk.length) else g2N tm td (l.length + mk.length)) * d2N td (l.length + mk.length) a b f * rT ty *
      wt62 l * (16 + 3 * bad6 l)

end Chess.R8
