import ChessBound.Inv

namespace Chess

/-- Every reachable position satisfies the invariant `Inv`. -/
theorem reachable_inv {p : Position} (h : Reachable p) : Inv p := sorry

end Chess
