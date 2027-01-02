import ChessBound.R8Fin
import ChessBound.R6XAm
import ChessBound.R6XAc
import ChessBound.R6XQm
import ChessBound.R6XQc
import ChessBound.R8XAr
import ChessBound.R8XQr
import ChessBound.R8CfRowcA
import ChessBound.R8CfRowdA
import ChessBound.R8CfRowcB
import ChessBound.R8CfRowdB
import ChessBound.R8CfRowcQ
import ChessBound.R8CfRowdQ
/-!
# Own table for two checkers: the result

`tableS2ME : R8.TableS2M 0 3`, `tableS2MI : R8.TableS2M 3 6`.
-/

namespace Chess.R5.T.Typ.Cg

theorem d2 : D2 Ex.A.WL Ex.Q.WL where
  cA := rowscA
  cB := rowscB
  cQ := rowscQ
  dA := rowsdA
  dB := rowsdB
  dQ := rowsdQ
  wA := Ex.A.wt
  wQ := Ex.Q.wt
  oA := Ex.A.wok
  oQ := Ex.Q.wok
  sA := Ex.A.ck
  sQ := Ex.Q.ck
  rA := Ex.A.all2
  rQ := Ex.Q.all2

theorem tableS2M {lo hi : Nat} (h : hi ≤ 6) : R8.TableS2M lo hi := s2_all h fun _ htm _ htd _ _ _ _ _ _ _ hF hC hM h30 ha hb hfa hfb hg =>
  s2_good d2 htm htd hF hC hM h30 ha hb hfa hfb hg

theorem tableS2ME : R8.TableS2M 0 3 := tableS2M (by decide)
theorem tableS2MI : R8.TableS2M 3 6 := tableS2M (by decide)

end Chess.R5.T.Typ.Cg

#print axioms Chess.R5.T.Typ.Cg.tableS2ME
#print axioms Chess.R5.T.Typ.Cg.tableS2MI
