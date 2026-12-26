import ChessBound.CountMat
/-!
# From boards to pawn patterns and letters

A board is encoded by its pawn pattern (one symbol per square, files from a to h, each read
from rank 1 upward) and by the tags of the remaining squares. Squares with prescribed
contents (castling and en passant cases) carry the symbol `x`.
-/

namespace Chess.Count

/-- Pawn pattern symbols: other (`h`), white pawn, black pawn, prescribed. -/
inductive Sy | h | w | b | x
  deriving DecidableEq, Repr

def sq (f r : Fin 8) : Sq := ⟨8 * r.val + f.val, by omega⟩

def fileSqs (f : Fin 8) : List Sq := (List.finRange 8).map (sq f)

/-- All squares, file by file. -/
def sqs : List Sq := (List.finRange 8).flatMap fileSqs

theorem sqs_perm : sqs.Perm allSq := by decide
theorem mem_sqs (s : Sq) : s ∈ sqs := sqs_perm.mem_iff.2 (by simp [allSq])
theorem length_sqs : sqs.length = 64 := by decide

/-- A pattern prescribes the contents of some squares and restricts pawns on the others. -/
structure Pat where
  fix : Sq → Option (Option Piece)
  al : Sq → List Sy

def sy : Option Piece → Sy
  | some ⟨.white, .pawn⟩ => .w
  | some ⟨.black, .pawn⟩ => .b
  | _ => .h

def Pat.shp (P : Pat) (b : Board) (s : Sq) : Sy := if (P.fix s).isSome then .x else sy (b s)
def Pat.alph (P : Pat) (s : Sq) : List Sy := if (P.fix s).isSome then [.x] else P.al s

/-- The board agrees with the pattern. -/
def Pat.OK (P : Pat) (b : Board) : Prop :=
  ∀ s, (∀ v, P.fix s = some v → b s = v) ∧ (P.fix s = none → sy (b s) ∈ P.al s)

/-- Squares carrying the symbol `h`. -/
def holes : List Sq → List Sy → List Sq
  | s :: ss, y :: ys => if y = .h then s :: holes ss ys else holes ss ys
  | _, _ => []

theorem holes_map (f : Sq → Sy) (l : List Sq) :
    holes l (l.map f) = l.filter (fun s => f s = .h) := by
  induction l with
  | nil => rfl
  | cons s l ih => by_cases h : f s = .h <;> simp [holes, h, ih]

def tagOf (s : Sq) : Option Piece → Tag
  | none => .e
  | some ⟨c, .knight⟩ => .m c .N
  | some ⟨c, .bishop⟩ => .m c (if isDark s then .Bd else .Bl)
  | some ⟨c, .rook⟩ => .m c .R
  | some ⟨c, .queen⟩ => .m c .Q
  | some ⟨c, .king⟩ => .m c .K
  | some ⟨_, .pawn⟩ => .e

theorem tagOf_inj (s : Sq) (u v : Option Piece) (hu : sy u = .h) (hv : sy v = .h)
    (h : tagOf s u = tagOf s v) : u = v := by
  revert hu hv h
  by_cases hd : isDark s = true
  all_goals
    rcases u with _ | ⟨c, k⟩ <;> rcases v with _ | ⟨d, l⟩
    · simp
    · cases d <;> cases l <;> simp [tagOf, sy, hd]
    · cases c <;> cases k <;> simp [tagOf, sy, hd]
    · cases c <;> cases k <;> cases d <;> cases l <;> simp [tagOf, sy, hd]

/-- Matching state on symbols, mirroring `faceStep`. -/
def stepS : Nat × Nat → Sy → Nat × Nat
  | (w, m), .w => (w + 1, m)
  | (w + 1, m), .b => (w, m + 1)
  | st, _ => st

/-- Packed index of a file pattern: white pawns, black pawns, matched pairs. -/
def colIdx (u : List Sy) : Nat :=
  2048 * u.countP (· = .w) + 32 * u.countP (· = .b) + (u.foldl stepS (0, 0)).2

/-- Packed index of `n` consecutive file patterns. -/
def idxs : Nat → List Sy → Nat
  | 0, _ => 0
  | n + 1, σ => colIdx (σ.take 8) + idxs n (σ.drop 8)

/-- Options for the squares not holding pawns. -/
def allG (kw kb : Nat) : List (Sq → Option Tag) :=
  (if kw = 1 then [gL .white .K] else []) ++ ((if kb = 1 then [gL .black .K] else []) ++
    (sideG isDark .white ++ (sideG isDark .black ++ [gE])))

/-- The set of codes of boards agreeing with a pattern. -/
def codes (P : Pat) (kw kb : Nat) : List (List Sy × List Tag) :=
  (pi (sqs.map P.alph)).flatMap fun σ =>
    (pi ((holes sqs σ).map (opts (allG kw kb)))).map fun τ => (σ, τ)

def Pat.code (P : Pat) (b : Board) : List Sy × List Tag :=
  (sqs.map (P.shp b), (sqs.filter fun s => P.shp b s = .h).map fun s => tagOf s (b s))

theorem code_inj (P : Pat) (b b' : Board) (h : P.OK b) (h' : P.OK b')
    (he : P.code b = P.code b') : b = b' := by
  simp only [Pat.code, Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  have hs : ∀ s, P.shp b s = P.shp b' s := by
    intro s; exact List.map_inj_left.1 h1 s (mem_sqs s)
  funext s
  have hs1 := hs s
  simp only [hs] at h2
  cases hf : P.fix s with
  | some v => rw [(h s).1 v hf, (h' s).1 v hf]
  | none =>
    simp only [Pat.shp, hf, Option.isSome_none, Bool.false_eq_true, ite_false] at hs1
    by_cases hh : sy (b' s) = .h
    · have hm : s ∈ sqs.filter fun s => P.shp b' s = .h := by
        rw [List.mem_filter]
        exact ⟨mem_sqs s, by simp [Pat.shp, hf, hh]⟩
      have := List.map_inj_left.1 h2 s hm
      exact tagOf_inj s _ _ (hs1.trans hh) hh this
    · revert hs1 hh
      rcases b s with _ | ⟨c, k⟩ <;> rcases b' s with _ | ⟨d, l⟩ <;>
        try (cases c <;> cases k) <;> try (cases d <;> cases l)
      all_goals (try cases d <;> cases l) <;> simp [sy]

theorem opts_tag (kw kb : Nat) (s : Sq) (v : Option Piece)
    (hw : v = some ⟨.white, .king⟩ → kw = 1) (hb : v = some ⟨.black, .king⟩ → kb = 1) :
    tagOf s v ∈ opts (allG kw kb) s := by
  have hK : ∀ g ∈ allG kw kb, ∀ t, g s = some t → t ∈ opts (allG kw kb) s := by
    intro g hg t ht; exact List.mem_filterMap.2 ⟨g, hg, ht⟩
  have hE : gE ∈ allG kw kb := by
    unfold allG
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_singleton.2 rfl))))
  have hS : ∀ c, ∀ g ∈ sideG isDark c, g ∈ allG kw kb := by
    intro c g hg
    unfold allG
    cases c
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hg))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hg)))
  rcases v with _ | ⟨c, k⟩
  · exact hK gE hE _ rfl
  · cases k
    · exact hK gE hE _ rfl
    · exact hK (gL c .N) (hS c _ (by simp only [sideG, List.mem_cons, true_or, or_true])) _ rfl
    · exact hK (gB isDark c) (hS c _ (by simp only [sideG, List.mem_cons, true_or])) _ rfl
    · exact hK (gL c .R) (hS c _ (by simp only [sideG, List.mem_cons, true_or, or_true])) _ rfl
    · exact hK (gL c .Q) (hS c _ (by simp only [sideG, List.mem_cons, true_or, or_true])) _ rfl
    · cases c
      · refine hK (gL .white .K) ?_ _ rfl
        unfold allG; rw [hw rfl]
        exact List.mem_append_left _ (List.mem_singleton.2 rfl)
      · refine hK (gL .black .K) ?_ _ rfl
        unfold allG; rw [hb rfl]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.2 rfl))

theorem code_mem (P : Pat) (kw kb : Nat) (b : Board) (h : P.OK b)
    (hw : ∀ s, P.fix s = none → b s = some ⟨.white, .king⟩ → kw = 1)
    (hb : ∀ s, P.fix s = none → b s = some ⟨.black, .king⟩ → kb = 1) :
    P.code b ∈ codes P kw kb := by
  unfold codes Pat.code
  rw [List.mem_flatMap]
  refine ⟨_, mem_pi_map sqs P.alph (P.shp b) ?_, ?_⟩
  · intro s _
    unfold Pat.alph Pat.shp
    cases hf : P.fix s with
    | some v => simp
    | none => simpa using (h s).2 hf
  · rw [List.mem_map]
    refine ⟨_, ?_, rfl⟩
    rw [holes_map]
    apply mem_pi_map
    intro s hs
    have hf : P.fix s = none := by
      rw [List.mem_filter] at hs
      have := hs.2
      unfold Pat.shp at this
      cases hf : P.fix s with
      | none => rfl
      | some v => simp [hf] at this
    exact opts_tag kw kb s _ (hw s hf) (hb s hf)

/-! ## Numbers of men -/

theorem countP_eq_S {α : Type u} (l : List α) (q : α → Bool) :
    l.countP q = S l (fun a => if q a then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, S_cons, ih, Nat.add_comm]

theorem cnt_eq_S {α : Type u} (l : List α) (f : α → Bool) (g : α → Tag) (t : Tag) :
    Chess.Count.cnt ((l.filter f).map g) t = S l (fun s => if f s = true ∧ g s = t then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : f a = true
    · simp only [List.filter_cons, h, ite_true, List.map_cons, Chess.Count.cnt, ih, S_cons, true_and]
      rw [Nat.add_comm]
      by_cases h2 : g a = t
      · simp [h2]
      · have h3 : ¬ t = g a := fun h => h2 h.symm
        simp [h2, h3]
    · simp [h, ih]

theorem cnt_sq (f : Sq → Bool) : Chess.cnt f = S sqs (fun s => if f s then 1 else 0) := by
  unfold Chess.cnt
  rw [← sqs_perm.countP_eq, countP_eq_S]

/-- Numerical data of a pattern: `kw`, `kb` tell whether the kings are free, `occ` is the number
of prescribed men. -/
structure Pat.Data (P : Pat) (kw kb occ : Nat) : Prop where
  nopawn : ∀ s v, P.fix s = some v → sy v = .h
  kingW : kw + S sqs (fun s => if P.fix s = some (some ⟨.white, .king⟩) then 1 else 0) = 1
  kingB : kb + S sqs (fun s => if P.fix s = some (some ⟨.black, .king⟩) then 1 else 0) = 1
  occ_eq : S sqs (fun s => if ((P.fix s).any Option.isSome) = true then 1 else 0) = occ

section
variable (P : Pat) (b : Board)

theorem num_eq (c : Color) (k : Kind) :
    num b c k = S sqs (fun s => if b s = some ⟨c, k⟩ then 1 else 0) := by
  unfold num; rw [cnt_sq]; apply S_congr; intro s _; simp

/-- Occurrences of a tag among the squares carrying `h`. -/
theorem code_cnt (t : Tag) : Chess.Count.cnt (P.code b).2 t =
    S sqs (fun s => if P.shp b s = .h ∧ tagOf s (b s) = t then 1 else 0) := by
  unfold Pat.code
  rw [cnt_eq_S]; apply S_congr; intro s _; simp

theorem shp_countP (y : Sy) : (P.code b).1.countP (· = y) =
    S sqs (fun s => if P.shp b s = y then 1 else 0) := by
  unfold Pat.code
  rw [List.countP_map, countP_eq_S]; apply S_congr; intro s _; simp

variable {P b}

theorem shp_free {s : Sq} (h : P.fix s = none) : P.shp b s = sy (b s) := by simp [Pat.shp, h]
theorem shp_fix {s : Sq} {v} (h : P.fix s = some v) : P.shp b s = .x := by simp [Pat.shp, h]

theorem pawnsW {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) :
    (P.code b).1.countP (· = .w) = num b .white .pawn := by
  rw [shp_countP, num_eq]; apply S_congr; intro s _
  cases hf : P.fix s with
  | none =>
    rw [shp_free hf]
    rcases b s with _ | ⟨c, k⟩
    · simp [sy]
    · cases c <;> cases k <;> simp [sy]
  | some v =>
    rw [shp_fix hf, (h s).1 v hf]
    have := hD.nopawn s v hf
    rcases v with _ | ⟨c, k⟩
    · simp
    · revert this; cases c <;> cases k <;> simp [sy]

theorem pawnsB {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) :
    (P.code b).1.countP (· = .b) = num b .black .pawn := by
  rw [shp_countP, num_eq]; apply S_congr; intro s _
  cases hf : P.fix s with
  | none =>
    rw [shp_free hf]
    rcases b s with _ | ⟨c, k⟩
    · simp [sy]
    · cases c <;> cases k <;> simp [sy]
  | some v =>
    rw [shp_fix hf, (h s).1 v hf]
    have := hD.nopawn s v hf
    rcases v with _ | ⟨c, k⟩
    · simp
    · revert this; cases c <;> cases k <;> simp [sy]

/-- Every letter is backed by a man on the board. -/
theorem letter_le (c : Color) (k : Kind) (l : Lt)
    (hl : ∀ s v, tagOf s v = .m c l → v = some ⟨c, k⟩) :
    Chess.Count.cnt (P.code b).2 (.m c l) ≤ num b c k := by
  rw [code_cnt, num_eq]; apply S_mono; intro s _
  by_cases h : P.shp b s = .h ∧ tagOf s (b s) = .m c l
  · rw [ite_eq_left h]; simp [hl s _ h.2]
  · simp [h]

theorem tag_kind (s : Sq) (v : Option Piece) (c : Color) (l : Lt) (h : tagOf s v = .m c l) :
    v = some ⟨c, match l with
      | .K => .king | .Q => .queen | .R => .rook | .N => .knight | .Bl => .bishop | .Bd => .bishop⟩ ∧
    (l = .Bd → isDark s = true) ∧ (l = .Bl → isDark s = false) := by
  revert h
  rcases v with _ | ⟨d, k⟩
  · simp [tagOf]
  · by_cases hd : isDark s = true <;> cases d <;> cases k <;> cases c <;> cases l <;>
      simp [tagOf, hd]

theorem bishop_le (c : Color) (dark : Bool) :
    Chess.Count.cnt (P.code b).2 (.m c (if dark then .Bd else .Bl)) ≤ bishopsOn b c dark := by
  rw [code_cnt]; unfold bishopsOn; rw [cnt_sq]; apply S_mono; intro s _
  by_cases h : P.shp b s = .h ∧ tagOf s (b s) = .m c (if dark then .Bd else .Bl)
  · have := tag_kind s _ c _ h.2
    rw [ite_eq_left h]
    cases dark
    · simp at this; simp [this]
    · simp at this; simp [this]
  · simp [h]

theorem exc_le (c : Color) : exc (Chess.Count.cnt (P.code b).2) c ≤ excess b c := by
  have hq := letter_le (P := P) (b := b) c .queen .Q fun s v h => (tag_kind s v c _ h).1
  have hr := letter_le (P := P) (b := b) c .rook .R fun s v h => (tag_kind s v c _ h).1
  have hn := letter_le (P := P) (b := b) c .knight .N fun s v h => (tag_kind s v c _ h).1
  have h1 := bishop_le (P := P) (b := b) c true
  have h2 := bishop_le (P := P) (b := b) c false
  simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2
  unfold exc excess; omega

theorem king_eq {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) (c : Color)
    (hk : num b c .king = 1) :
    Chess.Count.cnt (P.code b).2 (.m c .K) = (match c with | .white => kw | .black => kb) := by
  have key : Chess.Count.cnt (P.code b).2 (.m c .K) +
      S sqs (fun s => if P.fix s = some (some ⟨c, .king⟩) then 1 else 0) = num b c .king := by
    rw [code_cnt, num_eq, ← S_add]; apply S_congr; intro s _
    cases hf : P.fix s with
    | none =>
      rw [shp_free hf]
      rcases b s with _ | ⟨d, k⟩
      · simp [tagOf]
      · by_cases hd : isDark s = true <;> cases c <;> cases d <;> cases k <;>
          simp [sy, tagOf, hd]
    | some v =>
      rw [shp_fix hf, (h s).1 v hf]; simp
  have h1 := hD.kingW
  have h2 := hD.kingB
  cases c <;> simp only <;> omega

theorem men_ge {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) :
    occ + Chess.Count.cnt (P.code b).2 (.m .white .K) + Chess.Count.cnt (P.code b).2 (.m .black .K) +
      tot (Chess.Count.cnt (P.code b).2) .white + tot (Chess.Count.cnt (P.code b).2) .black +
      num b .white .pawn + num b .black .pawn ≤ men b := by
  rw [← hD.occ_eq]
  unfold tot men
  rw [cnt_sq]
  simp only [code_cnt, num_eq, ← S_add]
  apply S_mono; intro s _
  cases hf : P.fix s with
  | none =>
    rw [shp_free hf]
    rcases b s with _ | ⟨d, k⟩
    · simp [tagOf]
    · by_cases hd : isDark s = true <;> cases d <;> cases k <;> simp [sy, tagOf, hd]
  | some v =>
    rw [shp_fix hf, (h s).1 v hf]
    have := hD.nopawn s v hf
    rcases v with _ | ⟨d, k⟩
    · simp
    · revert this; cases d <;> cases k <;> simp [sy]

/-! ## The packed index -/

theorem foldl_step (l : List Sq) (hx : ∀ s v, P.fix s = some v → sy v = .h) (h : P.OK b)
    (st : Nat × Nat) :
    (l.map (P.shp b)).foldl stepS st = (l.map b).foldl faceStep st := by
  induction l generalizing st with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons, List.foldl_cons]
    have : stepS st (P.shp b s) = faceStep st (b s) := by
      obtain ⟨w, m⟩ := st
      cases hf : P.fix s with
      | none =>
        rw [shp_free hf]
        rcases b s with _ | ⟨d, k⟩
        · cases w <;> simp [sy, stepS, faceStep]
        · cases w <;> cases d <;> cases k <;> simp [sy, stepS, faceStep]
      | some v =>
        rw [shp_fix hf, (h s).1 v hf]
        have := hx s v hf
        rcases v with _ | ⟨d, k⟩
        · cases w <;> simp [stepS, faceStep]
        · revert this; cases w <;> cases d <;> cases k <;> simp [sy, stepS, faceStep]
    rw [this, ih]

theorem facingOn_eq (f : Fin 8) : facingOn b f = ((fileSqs f).map b |>.foldl faceStep (0, 0)).2 := by
  unfold facingOn fileCells fileSqs; rw [List.map_map]; rfl

theorem idxs_flatMap (φ : Sq → Sy) (fs : List (Fin 8)) :
    idxs fs.length ((fs.flatMap fileSqs).map φ) =
      S fs (fun f => colIdx ((fileSqs f).map φ)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hl : ((fileSqs f).map φ).length = 8 := by simp [fileSqs]
    simp only [List.flatMap_cons, List.map_append, List.length_cons, idxs, S_cons]
    rw [List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.drop_append_of_le_length
      (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl),
      List.drop_of_length_le (Nat.le_of_eq hl), List.nil_append, ih]

theorem sum_eq_S (l : List (Fin 8)) (f : Fin 8 → Nat) : (l.map f).sum = S l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem idx_eq {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) :
    idxs 8 (P.code b).1 =
      2048 * num b .white .pawn + 32 * num b .black .pawn + facing b := by
  have h1 : idxs 8 (P.code b).1 = S (List.finRange 8)
      (fun f => colIdx ((fileSqs f).map (P.shp b))) := idxs_flatMap (P.shp b) (List.finRange 8)
  rw [h1, ← pawnsW hD h, ← pawnsB hD h]
  unfold facing
  rw [sum_eq_S]
  unfold colIdx Pat.code sqs
  simp only [S_add, S_mul_left]
  have hc : ∀ y : Sy, S (List.finRange 8) (fun f => ((fileSqs f).map (P.shp b)).countP (· = y)) =
      (((List.finRange 8).flatMap fileSqs).map (P.shp b)).countP (· = y) := by
    intro y
    generalize List.finRange 8 = l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [S_cons, ih, List.flatMap_cons, List.map_append, List.countP_append]
  rw [hc, hc]
  congr 1
  apply S_congr; intro f _
  rw [facingOn_eq, foldl_step _ hD.nopawn h]

/-- The content of a valid board satisfies the material conditions. -/
theorem code_ok {kw kb occ} (hD : P.Data kw kb occ) (h : P.OK b) (hI : BoardInv b) :
    matF (num b .white .pawn) (num b .black .pawn) (facing b) (occ + kw + kb) kw kb
      (Chess.Count.cnt (P.code b).2) = 1 := by
  have h1 := king_eq hD h .white hI.whiteKing
  have h2 := king_eq hD h .black hI.blackKing
  have h3 := men_ge hD h
  have h4 := exc_le (P := P) (b := b) .white
  have h5 := exc_le (P := P) (b := b) .black
  have := hI.whitePawns
  have := hI.blackPawns
  have := hI.budget
  simp only at h1 h2
  unfold matF
  rw [ite_eq_left]
  refine ⟨h1, h2, ?_⟩
  simp only [matOk, Bool.and_eq_true, decide_eq_true_eq]
  rw [h1, h2] at h3
  omega

end

end Chess.Count
