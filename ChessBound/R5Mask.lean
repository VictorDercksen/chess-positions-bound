import ChessBound.R5Gen
/-! The masks of the evaluation (generated, checked by the kernel). -/
set_option maxRecDepth 100000
set_option Elab.async false

namespace Chess.R5.Gen
open Lean Elab Command

elab "r5_mask" : command => do
  let ms := (List.range 4).map mask
  addE (nm "MM") (mkForall `t .default natT natT) (mkAppN (c0 ``MaskT) (ms.map lit).toArray)
  let ls := (ms.map lit).toArray
  let st ← liftTermElabM do
    let ty ← Meta.inferType (mkAppN (c0 ``MaskOK.of) ls)
    let .forallE _ a b _ := ty | throwError "type"
    let .forallE _ b _ _ := b | throwError "type"
    return (a, b)
  addT (nm "MM_1") st.1 rflB
  addT (nm "MM_2") st.2 rflB
  addT (nm "MM_ok") (mkApp (c0 ``MaskOK) (nmE "MM")) (mkAppN (c0 ``MaskOK.of) (ls ++ #[nmE "MM_1", nmE "MM_2"]))

end Chess.R5.Gen

r5_mask
