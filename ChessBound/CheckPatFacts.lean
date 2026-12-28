import ChessBound.CheckRule
import ChessBound.CheckPatFin
/-!
# Facts about the patterns, for counting

What a counting proof needs from `pats DK K`: no pattern is listed twice, the king, the two men and the empty
squares are different squares, the source square of the last move is an empty square, the lines of the two men,
the mirror symmetry, the numbers of patterns; and `S1`, `S2` without lists of checkers.
-/

namespace Chess.DC

theorem mem_pats {DK : Nat} {K : Sq} {q : Pat} : q ∈ pats DK K ↔ q ∈ allPats K ∧ q.near DK K = true :=
  List.mem_filter

/-- No pattern is listed twice. -/
theorem allPats_nodup (K : Sq) : (allPats K).Nodup := by
  have h := nodupN_spec (List.all_eq_true.1 codes_check K (mem_allSq K))
  rw [← allPats_code] at h
  exact List.Pairwise.of_map Pat.code (fun _ _ (h : _ ≠ _) e => h (congrArg _ e)) h

theorem pats_nodup (DK : Nat) (K : Sq) : (pats DK K).Nodup := (allPats_nodup K).sublist List.filter_sublist

section
variable {DK : Nat} {K : Sq} {q : Pat}

theorem code_x (q : Pat) : q.code / 64 % 64 = q.x.val := congrArg (fun q => q.x.val) (Pat.dec_code q)
theorem code_y (q : Pat) : q.code % 64 = q.y.val := congrArg (fun q => q.y.val) (Pat.dec_code q)
theorem code_ty (q : Pat) : tyOf (q.code / 4096) = q.ty := congrArg (fun q => q.ty) (Pat.dec_code q)

theorem pats_facts (h : q ∈ pats DK K) : factN q.ty K.val q.x.val q.y.val = true ∧
    lineN q.ty K.val q.x.val q.y.val = true := by
  have h1 : q.code ∈ patTab.getD K.val [] := by
    rw [← allPats_code]; exact List.mem_map.2 ⟨q, (mem_pats.1 h).1, rfl⟩
  have := List.all_eq_true.1 (rowAll_spec facts_check K) _ h1
  unfold bothN at this
  rwa [force_eq, force_eq, code_x, code_y, code_ty, Bool.and_eq_true] at this

/-- The king, `x`, `y` and the empty squares of a pattern are pairwise different. -/
theorem pats_squares (h : q ∈ pats DK K) : (K :: q.x :: q.y :: q.empty K).Nodup := by
  have := (pats_facts h).1
  unfold factN at this
  rw [Bool.and_eq_true] at this
  have := nodupN_spec this.1
  refine List.Pairwise.of_map Fin.val (fun _ _ (h : _ ≠ _) e => h (congrArg _ e)) ?_
  change (List.map Fin.val _).Nodup
  simpa only [Pat.empty, List.map_cons, List.map_append, betw_val] using this

theorem pats_distinct (h : q ∈ pats DK K) : q.x ≠ K ∧ q.y ≠ K ∧ q.x ≠ q.y ∧ K ∉ q.empty K ∧
    q.x ∉ q.empty K ∧ q.y ∉ q.empty K ∧ (q.empty K).Nodup := by
  have := pats_squares h
  simp only [List.nodup_cons, List.mem_cons, not_or] at this
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := this
  exact ⟨Ne.symm h1, Ne.symm h2, h4, h3, h5, h6, h7⟩

/-- The source square of the last move is one of the empty squares, on the line of `x`. -/
theorem pats_source (h : q ∈ pats DK K) :
    ∃ s ∈ q.empty K, s ∈ betw K q.x ∧ srcN q.ty K.val q.y.val s.val = true := by
  have := (pats_facts h).1
  unfold factN at this
  rw [Bool.and_eq_true, ← betw_val] at this
  obtain ⟨n, hn, h2⟩ := List.any_eq_true.1 this.2
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
  exact ⟨s, List.mem_append_left _ hs, hs, h2⟩

end

theorem Pat.kx_king (q : Pat) : Kind.king ∉ q.kx := by
  obtain ⟨ty, x, y⟩ := q
  cases ty <;> simp [Pat.kx]

theorem Pat.ky_king (K : Sq) (q : Pat) : Kind.king ∉ q.ky K := by
  obtain ⟨ty, x, y⟩ := q
  have h : Kind.king ∉ kindsAt K y := by rcases kindsAt_cases K y with h | h | h <;> rw [h] <;> decide
  cases ty <;> first | exact h | simp [Pat.ky]

/-! ## What the counting side gets -/

/-- `S1` without lists: two checkers at distance at most `DK` are the same man. -/
theorem S1.unique {DK : Nat} {p : Position} (h : S1 DK p) {k x y : Sq}
    (hk : p.board k = some ⟨p.turn, .king⟩)
    (hx : atkFrom p.board p.turn.opp k x = true) (wx : within p.board DK k x = true)
    (hy : atkFrom p.board p.turn.opp k y = true) (wy : within p.board DK k y = true) : x = y := by
  have h1 := atKing_spec h hk
  unfold oneCheck at h1
  rw [decide_eq_true_eq] at h1
  have mx : x ∈ nearCheckers DK p.board p.turn.opp k := List.mem_filter.2 ⟨mem_checkers.2 hx, wx⟩
  have my : y ∈ nearCheckers DK p.board p.turn.opp k := List.mem_filter.2 ⟨mem_checkers.2 hy, wy⟩
  revert h1 mx my
  generalize nearCheckers DK p.board p.turn.opp k = l
  intro h1 mx my
  match l, h1 with
  | [], _ => cases mx
  | [z], _ => simp at mx my; rw [mx, my]
  | _ :: _ :: _, h1 => simp at h1

/-- `S2` without lists. All squares of `q` are seen from the attacking side `c = p.turn.opp`:
the square on the board is `side c`. -/
theorem S2.pattern {DK : Nat} {p : Position} (h : S2 DK p) {k : Sq}
    (hk : p.board k = some ⟨p.turn, .king⟩) :
    ∃ q ∈ pats DK (side p.turn.opp k),
      (∀ s ∈ q.empty (side p.turn.opp k), p.board (side p.turn.opp s) = none) ∧
      (∃ kd ∈ q.kx, p.board (side p.turn.opp q.x) = some ⟨p.turn.opp, kd⟩) ∧
      (∃ kd ∈ q.ky (side p.turn.opp k), p.board (side p.turn.opp q.y) = some ⟨p.turn.opp, kd⟩) ∧
      ∀ z, atkFrom p.board p.turn.opp k z = true → within p.board DK k z = true →
        z = side p.turn.opp q.x ∨ z = side p.turn.opp q.y := by
  have h1 := atKing_spec h hk
  unfold patCheck at h1
  obtain ⟨q, hq, h1⟩ := List.any_eq_true.1 h1
  rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h1
  obtain ⟨g1, g2, g3⟩ := fits_iff.1 h1.1
  refine ⟨q, hq, g1, g2, g3, fun z hz wz => ?_⟩
  have mz : z ∈ nearCheckers DK p.board p.turn.opp k := List.mem_filter.2 ⟨mem_checkers.2 hz, wz⟩
  rcases h1.2 with e | e <;> rw [e] at mz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mz
  · exact mz
  · exact mz.symm

/-- The colors may be exchanged: with `seen .black b` this moves patterns of Black to patterns of White. -/
theorem Shows.swap {B : Board} {c : Color} {K : Sq} {q : Pat} (h : Shows B c K q) :
    Shows (fun s => (B s).map fun v => ⟨v.color.opp, v.kind⟩) c.opp K q := by
  obtain ⟨h1, ⟨kx, h2, h3⟩, ky, h4, h5⟩ := h
  exact ⟨fun s hs => by simp only [h1 s hs, Option.map_none], ⟨kx, h2, by simp only [h3, Option.map_some]⟩,
    ky, h4, by simp only [h5, Option.map_some]⟩

/-! ## Mirror -/

/-- Files a and h exchanged. -/
def mirF (s : Sq) : Sq := ⟨8 * (s.val / 8) + (7 - s.val % 8), by omega⟩

def Pat.mir (q : Pat) : Pat := ⟨q.ty, mirF q.x, mirF q.y⟩

theorem file_mirF (s : Sq) : file (mirF s) = 7 - file s := by unfold file mirF; simp only; omega
theorem rank_mirF (s : Sq) : rank (mirF s) = rank s := by unfold rank mirF; simp only; omega

theorem distK_mirF (k x : Sq) : distK (mirF k) (mirF x) = distK k x := by
  unfold distK
  rw [file_mirF, file_mirF, rank_mirF, rank_mirF]
  have := file_lt k
  have := file_lt x
  congr 1
  omega

theorem kindsAt_mirF (K y : Sq) : kindsAt (mirF K) (mirF y) = kindsAt K y := by
  unfold kindsAt
  rw [file_mirF, file_mirF, rank_mirF, rank_mirF]
  have h1 := file_lt K
  have h2 := file_lt y
  have e1 : (7 - file K = 7 - file y ∨ rank K = rank y) ↔ (file K = file y ∨ rank K = rank y) := by omega
  have e2 : (((7 - file K : Nat) : Int) - (7 - file y : Nat)).natAbs = ((file K : Int) - file y).natAbs := by
    omega
  simp only [e1, e2]

/-- The patterns of the mirrored king are the mirrored patterns. -/
theorem pats_mir {DK : Nat} {K : Sq} {q : Pat} (h : q ∈ pats DK K) : q.mir ∈ pats DK (mirF K) := by
  obtain ⟨h1, h2⟩ := mem_pats.1 h
  refine mem_pats.2 ⟨?_, ?_⟩
  · have hm : q.code ∈ patTab.getD K.val [] := by
      rw [← allPats_code]; exact List.mem_map.2 ⟨q, h1, rfl⟩
    have := List.all_eq_true.1 (rowAll_spec mir_check K) _ hm
    rw [force_eq] at this
    obtain ⟨n, hn, h3⟩ := List.any_eq_true.1 this
    rw [show mirN K.val = (mirF K).val from rfl, ← allPats_code] at hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
    have h4 := Nat.eq_of_beq_eq_true h3
    rw [code_x, code_y] at h4
    have ht : q.code / 4096 = tyCode q.ty := by
      have := q.x.isLt; have := q.y.isLt
      simp only [Pat.code]; omega
    rw [ht] at h4
    rw [Pat.code_inj (q := q.mir) (r := r) h4]
    exact hr
  · have e : q.mir.ky (mirF K) = q.ky K := by
      obtain ⟨t, x, y⟩ := q
      cases t <;> first | rfl | exact kindsAt_mirF K y
    unfold Pat.near at h2 ⊢
    rw [e]
    simp only [Pat.mir, distK_mirF]
    exact h2

/-! ## Numbers -/

theorem pats_length (DK : Nat) (r f : Fin 8) :
    (pats DK ⟨8 * r.val + f.val, by omega⟩).length = (rowNum DK r).getD f.val 0 := by
  have h1 : (rowNum DK r).getD f.val 0 = (patTab.getD (8 * r.val + f.val) []).countP fun n =>
      (Pat.dec n).near DK ⟨8 * r.val + f.val, by omega⟩ := by
    unfold rowNum
    simp [List.getD_eq_getElem?_getD]
  rw [h1, pats, ← List.countP_eq_length_filter, allPats_eq, List.countP_map]
  rfl

/-- The number of patterns with sliders at distance at most 3, for a king on file `f`, rank `r`. -/
theorem pats_length_three (r f : Fin 8) : (pats 3 ⟨8 * r.val + f.val, by omega⟩).length =
    (patNum3.getD r.val []).getD f.val 0 := by
  rw [pats_length, ← num_three]; simp [List.getD_eq_getElem?_getD]

theorem pats_length_four (r f : Fin 8) : (pats 4 ⟨8 * r.val + f.val, by omega⟩).length =
    (patNum4.getD r.val []).getD f.val 0 := by
  rw [pats_length, ← num_four]; simp [List.getD_eq_getElem?_getD]

theorem pats_length_five (r f : Fin 8) : (pats 5 ⟨8 * r.val + f.val, by omega⟩).length =
    (patNum5.getD r.val []).getD f.val 0 := by
  rw [pats_length, ← num_five]; simp [List.getD_eq_getElem?_getD]

/-- `DK = 7`: all patterns. -/
theorem pats_length_seven (r f : Fin 8) : (pats 7 ⟨8 * r.val + f.val, by omega⟩).length =
    (patNum7.getD r.val []).getD f.val 0 := by
  rw [pats_length, ← num_seven]; simp [List.getD_eq_getElem?_getD]

/-- Sums over the 64 squares; half of them for the files a to d. -/
theorem patNum_sum : ((patNum3.map List.sum).sum, (patNum4.map List.sum).sum, (patNum5.map List.sum).sum,
    (patNum7.map List.sum).sum) = (1942, 3168, 4340, 5368) := by decide

theorem patNum_half : (patNum3.map fun l => (l.take 4).sum).sum = 971 := by decide

/-! ## All rules for reachable positions together -/

/-- What the next upper bound uses of a reachable position. -/
theorem reachable_rules (DK : Nat) {p : Position} (h : Reachable p) :
    Inv p ∧ KInv p ∧ (S1 DK p ∨ S2 DK p) :=
  ⟨reachable_inv h, reachable_kinv h, reachable_S1_or_S2 DK h⟩

end Chess.DC
