import ChessBound.InvariantCount
/-!
# Facing pawn pairs under single-square updates
-/

namespace Chess

/-- Pairs matched on the rest of a file when `w` white pawns are waiting. -/
def rest (l : List (Option Piece)) (w : Nat) : Nat := (l.foldl faceStep (w, 0)).2

def isPawn : Option Piece → Bool
  | some ⟨_, .pawn⟩ => true
  | _ => false

theorem faceStep_nonpawn {x : Option Piece} (h : isPawn x = false) (st : Nat × Nat) :
    faceStep st x = st := by
  obtain ⟨w, m⟩ := st
  match x, h with
  | none, _ => cases w <;> rfl
  | some ⟨c, k⟩, h =>
    cases c <;> cases k <;> first | (simp [isPawn] at h; done) | (cases w <;> rfl)

theorem step_white (w m : Nat) : faceStep (w, m) (some ⟨.white, .pawn⟩) = (w + 1, m) := by
  cases w <;> rfl
theorem step_black0 (m : Nat) : faceStep (0, m) (some ⟨.black, .pawn⟩) = (0, m) := rfl
theorem step_blackS (w m : Nat) : faceStep (w + 1, m) (some ⟨.black, .pawn⟩) = (w, m + 1) := rfl

theorem pawn_cases {x : Option Piece} (h : isPawn x = true) :
    x = some ⟨.white, .pawn⟩ ∨ x = some ⟨.black, .pawn⟩ := by
  match x, h with
  | some ⟨c, k⟩, h => cases c <;> cases k <;> simp_all [isPawn]

theorem foldl_eq (l : List (Option Piece)) : ∀ w m,
    (l.foldl faceStep (w, m)).2 = m + rest l w := by
  induction l with
  | nil => intro w m; simp [rest]
  | cons x l ih =>
    intro w m
    unfold rest
    simp only [List.foldl_cons]
    cases hx : isPawn x with
    | false => rw [faceStep_nonpawn hx, faceStep_nonpawn hx, ih, ih]; omega
    | true =>
      rcases pawn_cases hx with rfl | rfl
      · rw [step_white, step_white, ih, ih]; omega
      · cases w with
        | zero => rw [step_black0, step_black0, ih, ih]; omega
        | succ w => rw [step_blackS, step_blackS, ih, ih]; omega

theorem rest_nonpawn {x : Option Piece} (h : isPawn x = false) (l : List (Option Piece))
    (w : Nat) : rest (x :: l) w = rest l w := by
  simp [rest, faceStep_nonpawn h]
theorem rest_white (l : List (Option Piece)) (w : Nat) :
    rest (some ⟨.white, .pawn⟩ :: l) w = rest l (w + 1) := by
  simp [rest, step_white]
theorem rest_black0 (l : List (Option Piece)) :
    rest (some ⟨.black, .pawn⟩ :: l) 0 = rest l 0 := by
  simp [rest, step_black0]
theorem rest_blackS (l : List (Option Piece)) (w : Nat) :
    rest (some ⟨.black, .pawn⟩ :: l) (w + 1) = 1 + rest l w := by
  have := foldl_eq l w 1
  simpa only [rest, List.foldl_cons, step_blackS] using this

/-- One more waiting white pawn matters by at most one pair. -/
theorem rest_succ (l : List (Option Piece)) : ∀ w,
    rest l w ≤ rest l (w + 1) ∧ rest l (w + 1) ≤ rest l w + 1 := by
  induction l with
  | nil => intro w; simp [rest]
  | cons x l ih =>
    intro w
    cases hx : isPawn x with
    | false => rw [rest_nonpawn hx, rest_nonpawn hx]; exact ih w
    | true =>
      rcases pawn_cases hx with rfl | rfl
      · rw [rest_white, rest_white]; exact ih _
      · cases w with
        | zero => rw [rest_black0, rest_blackS]; omega
        | succ w =>
          rw [rest_blackS, rest_blackS]
          have := ih w
          omega

theorem rest_append (l1 l2 : List (Option Piece)) (w : Nat) :
    ∃ w' m, (∀ l, rest (l1 ++ l) w = m + rest l w') ∧ rest (l1 ++ l2) w = m + rest l2 w' := by
  have h : ∀ l, rest (l1 ++ l) w
      = (l1.foldl faceStep (w, 0)).2 + rest l (l1.foldl faceStep (w, 0)).1 := by
    intro l
    rw [← foldl_eq l]
    simp [rest]
  exact ⟨_, _, h, h l2⟩

/-- Replacing any entry by a non-pawn loses at most one pair. -/
theorem rest_replace_nonpawn (l1 l2 : List (Option Piece)) (x : Option Piece)
    {y : Option Piece} (hy : isPawn y = false) (w : Nat) :
    rest (l1 ++ x :: l2) w ≤ rest (l1 ++ y :: l2) w + 1 := by
  obtain ⟨w', m, h, -⟩ := rest_append l1 [] w
  rw [h, h, rest_nonpawn hy]
  cases hx : isPawn x with
  | false => rw [rest_nonpawn hx]; omega
  | true =>
    rcases pawn_cases hx with rfl | rfl
    · rw [rest_white]
      have := rest_succ l2 w'
      omega
    · cases w' with
      | zero => rw [rest_black0]; omega
      | succ w' =>
        rw [rest_blackS]
        have := rest_succ l2 w'
        omega

/-- Replacing a non-pawn by anything loses nothing. -/
theorem rest_replace_from_nonpawn (l1 l2 : List (Option Piece)) (x : Option Piece)
    {y : Option Piece} (hy : isPawn y = false) (w : Nat) :
    rest (l1 ++ y :: l2) w ≤ rest (l1 ++ x :: l2) w := by
  obtain ⟨w', m, h, -⟩ := rest_append l1 [] w
  rw [h, h, rest_nonpawn hy]
  cases hx : isPawn x with
  | false => rw [rest_nonpawn hx]; omega
  | true =>
    rcases pawn_cases hx with rfl | rfl
    · rw [rest_white]
      have := rest_succ l2 w'
      omega
    · cases w' with
      | zero => rw [rest_black0]; omega
      | succ w' =>
        rw [rest_blackS]
        have := rest_succ l2 w'
        omega

/-! ## From files to the board -/

def fileOf (s : Sq) : Fin 8 := ⟨file s, Nat.mod_lt _ (by decide)⟩

theorem sum_update {α : Type} (l : List α) (f g : α → Nat) (s : α)
    (hn : l.Nodup) (hs : s ∈ l) (h : ∀ t, t ≠ s → f t = g t) :
    (l.map f).sum + g s = (l.map g).sum + f s := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = s
    · subst ha
      have : l.map f = l.map g := by
        apply List.map_congr_left
        intro x hx
        exact h x (fun e => hn.1 (e ▸ hx))
      rw [this]; omega
    · have hs' : s ∈ l := by
        cases hs with
        | head => exact absurd rfl ha
        | tail _ h => exact h
      have := ih hn.2 hs'
      rw [h a ha]
      omega

/-- If two boards agree off one file, their facing counts differ by that file's. -/
theorem facing_file {b b' : Board} (f : Fin 8) (h : ∀ t, fileOf t ≠ f → b' t = b t) :
    facing b' + facingOn b f = facing b + facingOn b' f := by
  apply sum_update _ _ _ f (List.nodup_finRange 8) (List.mem_finRange f)
  intro g hg
  unfold facingOn fileCells
  congr 2
  apply List.map_congr_left
  intro r _
  apply h
  intro e
  apply hg
  rw [← e]
  apply Fin.ext
  simp only [fileOf, file]
  omega

theorem facingOn_rest (b : Board) (f : Fin 8) : facingOn b f = rest (fileCells b f) 0 := rfl

theorem finRange_split : ∀ r : Fin 7, List.finRange 8 =
    (List.finRange 8).take r.val ++ r.castSucc :: r.succ :: (List.finRange 8).drop (r.val + 2) := by
  decide

theorem finRange_split1 : ∀ r : Fin 8, List.finRange 8 =
    (List.finRange 8).take r.val ++ r :: (List.finRange 8).drop (r.val + 1) := by
  decide

theorem not_mem_split1 : ∀ r : Fin 8,
    r ∉ (List.finRange 8).take r.val ∧ r ∉ (List.finRange 8).drop (r.val + 1) := by
  decide

theorem not_mem_split : ∀ r : Fin 7,
    (∀ x ∈ (List.finRange 8).take r.val, x ≠ r.castSucc ∧ x ≠ r.succ) ∧
    (∀ x ∈ (List.finRange 8).drop (r.val + 2), x ≠ r.castSucc ∧ x ≠ r.succ) := by
  decide

/-- The cells of the file through `s`, split at `s`. -/
theorem cells_split (b : Board) (s : Sq) : ∃ l1 l2, ∀ v,
    fileCells (setSq b s v) (fileOf s) = l1 ++ v :: l2 := by
  let r : Fin 8 := ⟨rank s, by unfold rank; omega⟩
  let g : Board → Fin 8 → Option Piece :=
    fun b r => b ⟨8 * r.val + (fileOf s).val, by omega⟩
  have hsq : (⟨8 * r.val + (fileOf s).val, by omega⟩ : Sq) = s := by
    apply Fin.ext
    simp only [r, fileOf, file, rank]
    omega
  have hne : ∀ x : Fin 8, x ≠ r → (⟨8 * x.val + (fileOf s).val, by omega⟩ : Sq) ≠ s := by
    intro x hx e
    apply hx
    have := congrArg Fin.val (e.trans hsq.symm)
    simp only at this
    apply Fin.ext
    omega
  refine ⟨((List.finRange 8).take r.val).map (g b), ((List.finRange 8).drop (r.val + 1)).map (g b),
    fun v => ?_⟩
  have hm := not_mem_split1 r
  show (List.finRange 8).map (g (setSq b s v)) = _
  rw [finRange_split1 r]
  rw [List.map_append, List.map_cons]
  have e0 : g (setSq b s v) r = v := by simp only [g, hsq, setSq_same]
  have ex : ∀ x, x ≠ r → g (setSq b s v) x = g b x := fun x hx => setSq_ne _ _ (hne x hx)
  rw [e0, ← finRange_split1 r]
  congr 1
  · exact List.map_congr_left fun x hx => ex x fun e => hm.1 (e ▸ hx)
  · congr 1
    exact List.map_congr_left fun x hx => ex x fun e => hm.2 (e ▸ hx)

theorem setSq_self (b : Board) (s : Sq) : setSq b s (b s) = b := by
  funext t
  by_cases h : t = s
  · rw [h, setSq_same]
  · rw [setSq_ne _ _ h]

theorem facing_setSq_file (b : Board) (s : Sq) (v : Option Piece) :
    facing (setSq b s v) + facingOn b (fileOf s)
      = facing b + facingOn (setSq b s v) (fileOf s) :=
  facing_file _ fun _ ht => setSq_ne _ _ fun e => ht (e ▸ rfl)

/-- Replacing a square's content by a non-pawn loses at most one facing pair. -/
theorem facing_remove (b : Board) (s : Sq) {v : Option Piece} (hv : isPawn v = false) :
    facing b ≤ facing (setSq b s v) + 1 := by
  have h1 := facing_setSq_file b s v
  obtain ⟨l1, l2, h⟩ := cells_split b s
  have h2 := rest_replace_nonpawn l1 l2 (b s) hv 0
  rw [← h, ← h, setSq_self, ← facingOn_rest, ← facingOn_rest] at h2
  omega

/-- Overwriting a non-pawn loses no facing pair. -/
theorem facing_add (b : Board) (s : Sq) (v : Option Piece) (hb : isPawn (b s) = false) :
    facing b ≤ facing (setSq b s v) := by
  have h1 := facing_setSq_file b s v
  obtain ⟨l1, l2, h⟩ := cells_split b s
  have h2 := rest_replace_from_nonpawn l1 l2 v hb 0
  rw [← h, ← h, setSq_self, ← facingOn_rest, ← facingOn_rest] at h2
  omega

/-- The cells of a file split at two vertically adjacent squares. -/
theorem cells_adj (b : Board) (s t : Sq) (hf : file t = file s) (hr : rank t = rank s + 1) :
    ∃ l1 l2, (rank s = 0 → l1 = []) ∧ (rank s = 6 → l2 = []) ∧
      ∀ b' : Board, (∀ u, u ≠ s → u ≠ t → b' u = b u) →
        fileCells b' (fileOf s) = l1 ++ b' s :: b' t :: l2 := by
  have hr6 : rank s < 7 := by unfold rank at *; omega
  let r : Fin 7 := ⟨rank s, hr6⟩
  let g : Board → Fin 8 → Option Piece :=
    fun b r => b ⟨8 * r.val + (fileOf s).val, by omega⟩
  have hs : (⟨8 * r.castSucc.val + (fileOf s).val, by omega⟩ : Sq) = s := by
    apply Fin.ext
    simp only [r, fileOf, file, rank, Fin.val_castSucc]
    omega
  have ht : (⟨8 * r.succ.val + (fileOf s).val, by omega⟩ : Sq) = t := by
    apply Fin.ext
    simp only [r, fileOf, file, rank, Fin.val_succ] at *
    omega
  have hinj : ∀ x y : Fin 8, x ≠ y → (⟨8 * x.val + (fileOf s).val, by omega⟩ : Sq) ≠
      ⟨8 * y.val + (fileOf s).val, by omega⟩ := by
    intro x y hx e
    apply hx
    have := congrArg Fin.val e
    simp only at this
    apply Fin.ext
    omega
  refine ⟨((List.finRange 8).take r.val).map (g b), ((List.finRange 8).drop (r.val + 2)).map (g b),
    ?_, ?_, fun b' hb' => ?_⟩
  · intro h; simp [r, h]
  · intro h; simp [r, h]
  have hm := not_mem_split r
  have ex : ∀ x, x ≠ r.castSucc ∧ x ≠ r.succ → g b' x = g b x := by
    intro x hx
    apply hb'
    · intro e; exact hinj _ _ hx.1 (e.trans hs.symm)
    · intro e; exact hinj _ _ hx.2 (e.trans ht.symm)
  show (List.finRange 8).map (g b') = _
  rw [finRange_split r, List.map_append, List.map_cons, List.map_cons, ← finRange_split r]
  have e1 : g b' r.castSucc = b' s := by simp only [g, hs]
  have e2 : g b' r.succ = b' t := by simp only [g, ht]
  rw [e1, e2]
  congr 1
  · exact List.map_congr_left fun x hx => ex x (hm.1 x hx)
  · congr 2
    exact List.map_congr_left fun x hx => ex x (hm.2 x hx)

/-- Two boards that agree off two adjacent squares have files, hence facing counts, that
compare as those two cells do. -/
theorem facing_adj {b b' : Board} {s t : Sq} (hf : file t = file s) (hr : rank t = rank s + 1)
    (hb : ∀ u, u ≠ s → u ≠ t → b' u = b u) :
    ∃ l1 l2, (rank s = 0 → l1 = []) ∧ (rank s = 6 → l2 = []) ∧
      facing b' + rest (l1 ++ b s :: b t :: l2) 0 = facing b + rest (l1 ++ b' s :: b' t :: l2) 0 := by
  obtain ⟨l1, l2, h1, h2, h⟩ := cells_adj b s t hf hr
  refine ⟨l1, l2, h1, h2, ?_⟩
  rw [← h b' hb, ← h b (fun _ _ _ => rfl)]
  apply facing_file
  intro u hu
  apply hb
  · rintro rfl; exact hu rfl
  · rintro rfl; exact hu (Fin.ext hf)

/-- Swapping a vertically adjacent man and non-pawn keeps all facing pairs. -/
theorem facing_swap {b b' : Board} {s t : Sq} (hf : file t = file s)
    (hr : rank t = rank s + 1) (hb : ∀ u, u ≠ s → u ≠ t → b' u = b u)
    (h : (b' s = b t ∧ isPawn (b t) = false ∧ b' t = b s) ∨
         (b' t = b s ∧ isPawn (b s) = false ∧ b' s = b t)) :
    facing b' = facing b := by
  obtain ⟨l1, l2, -, -, h1⟩ := facing_adj hf hr hb
  have : rest (l1 ++ b s :: b t :: l2) 0 = rest (l1 ++ b' s :: b' t :: l2) 0 := by
    obtain ⟨w', m, hh, -⟩ := rest_append l1 [] 0
    rw [hh, hh]
    rcases h with ⟨e1, hp, e2⟩ | ⟨e1, hp, e2⟩
    · rw [e1, e2]
      simp only [rest, List.foldl_cons, faceStep_nonpawn hp]
    · rw [e1, e2]
      simp only [rest, List.foldl_cons, faceStep_nonpawn hp]
  omega

/-- A white pawn on the seventh rank with a non-pawn above it is in no pair. -/
theorem facing_white_last {b b' : Board} {s t : Sq} (hf : file t = file s)
    (hr : rank t = rank s + 1) (h6 : rank s = 6) (hb : ∀ u, u ≠ s → u ≠ t → b' u = b u)
    (hs : b s = some ⟨.white, .pawn⟩) (ht : isPawn (b t) = false)
    (hs' : isPawn (b' s) = false) (ht' : isPawn (b' t) = false) :
    facing b' = facing b := by
  obtain ⟨l1, l2, -, h2, h1⟩ := facing_adj hf hr hb
  rw [h2 h6] at h1
  obtain ⟨w', m, hh, -⟩ := rest_append l1 [] 0
  rw [hh, hh, hs, rest_white, rest_nonpawn ht, rest_nonpawn hs', rest_nonpawn ht'] at h1
  simp only [rest, List.foldl_nil] at h1
  omega

/-- A black pawn on the second rank with a non-pawn below it is in no pair. -/
theorem facing_black_last {b b' : Board} {s t : Sq} (hf : file t = file s)
    (hr : rank t = rank s + 1) (h0 : rank s = 0) (hb : ∀ u, u ≠ s → u ≠ t → b' u = b u)
    (ht : b t = some ⟨.black, .pawn⟩) (hs : isPawn (b s) = false)
    (hs' : isPawn (b' s) = false) (ht' : isPawn (b' t) = false) :
    facing b' = facing b := by
  obtain ⟨l1, l2, h2, -, h1⟩ := facing_adj hf hr hb
  rw [h2 h0] at h1
  simp only [List.nil_append] at h1
  rw [ht, rest_nonpawn hs, rest_black0, rest_nonpawn hs', rest_nonpawn ht'] at h1
  omega

end Chess
