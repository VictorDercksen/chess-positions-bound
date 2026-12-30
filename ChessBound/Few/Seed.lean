import ChessBound.LowGame

namespace Chess.Few

-- The game and its final position are from work/C9.md.
def kingsPos : Nat := 996920996838686904677855295210651648

/-- The supplied 48 plies reach bare kings on e1 and f4. -/
theorem kings_reachable : Reachable (Low.dec kingsPos) := Low.play_next Low.reach_initial
  (l := [⟨1,16,none⟩, ⟨49,33,none⟩, ⟨16,33,none⟩, ⟨55,47,none⟩, ⟨33,48,none⟩, ⟨56,48,none⟩, ⟨9,17,none⟩, ⟨48,8,none⟩, ⟨0,8,none⟩, ⟨58,40,none⟩, ⟨8,40,none⟩, ⟨57,40,none⟩, ⟨17,25,none⟩, ⟨40,25,none⟩, ⟨14,22,none⟩, ⟨25,10,none⟩, ⟨3,10,none⟩, ⟨59,56,none⟩, ⟨10,50,none⟩, ⟨56,7,none⟩, ⟨50,51,none⟩, ⟨60,51,none⟩, ⟨12,20,none⟩, ⟨7,6,none⟩, ⟨2,9,none⟩, ⟨6,15,none⟩, ⟨9,54,none⟩, ⟨15,22,none⟩, ⟨54,63,none⟩, ⟨22,20,none⟩, ⟨11,20,none⟩, ⟨61,54,none⟩, ⟨63,54,none⟩, ⟨53,45,none⟩, ⟨54,47,none⟩, ⟨62,47,none⟩, ⟨5,19,none⟩, ⟨47,37,none⟩, ⟨19,37,none⟩, ⟨52,44,none⟩, ⟨37,44,none⟩, ⟨51,44,none⟩, ⟨20,28,none⟩, ⟨45,37,none⟩, ⟨28,37,none⟩, ⟨44,37,none⟩, ⟨13,29,none⟩, ⟨37,29,none⟩]) (by decide +kernel)

end Chess.Few
