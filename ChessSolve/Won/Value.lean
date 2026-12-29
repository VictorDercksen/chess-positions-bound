import ChessSolve.Won.Region.Family

namespace Chess.WonRegion.OA

/-- Count the completions of this particular frame. -/
theorem value : 16776388948919685097569036480 ≤ Vs (Hh pm) (its.map (·.2)) 0 :=
  ble_le _ _ (by decide +kernel)

end Chess.WonRegion.OA
