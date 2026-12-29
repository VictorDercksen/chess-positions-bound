import ChessBound.R6FinT
import ChessBound.R6XSr
import ChessBound.R6XAr
import ChessBound.R6XQr
import ChessBound.R6CfRowcS
import ChessBound.R6CfRowdS
import ChessBound.R6CfRowcA
import ChessBound.R6CfRowdA
import ChessBound.R6CfRowcB
import ChessBound.R6CfRowdB
import ChessBound.R6CfRowcQ
import ChessBound.R6CfRowdQ
/-!
# The table with exact constants: the result

`tableS1E`, `tableS1I`, `tableS2E`, `tableS2I`: the statements of `R6IfaceE`.
-/

namespace Chess.R5.T.Typ.Cf

theorem tableS1N {lo hi : Nat} (h : hi ≤ 6) : R6.TableS1N lo hi := s1_all h fun _ htm _ htd _ _ _ _ _ hF hC h30 ha hb hfa hfb hg =>
  s1_good rowscS rowsdS Ex.S.wt Ex.S.wok Ex.S.ck Ex.S.all htm htd hF hC h30 ha hb hfa hfb hg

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
  rA := Ex.A.all
  rQ := Ex.Q.all

theorem tableS2N {lo hi : Nat} (h : hi ≤ 6) : R6.TableS2N lo hi := s2_all h fun _ htm _ htd _ _ _ _ _ _ _ hF hC hM h30 ha hb hfa hfb hg =>
  s2_good d2 htm htd hF hC hM h30 ha hb hfa hfb hg

theorem tableS1E : R6.TableS1E := tableS1N (by decide)
theorem tableS1I : R6.TableS1I := tableS1N (by decide)
theorem tableS2E : R6.TableS2E := tableS2N (by decide)
theorem tableS2I : R6.TableS2I := tableS2N (by decide)

end Chess.R5.T.Typ.Cf

#print axioms Chess.R5.T.Typ.Cf.tableS1E
#print axioms Chess.R5.T.Typ.Cf.tableS1I
#print axioms Chess.R5.T.Typ.Cf.tableS2E
#print axioms Chess.R5.T.Typ.Cf.tableS2I
