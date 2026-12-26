import ChessBound.CountCode
/-!
# Encoding boards with a safe king, and the resulting bound
-/

namespace Chess.Count

/-! ## Squares and files in reading order -/

def sideFs (f : Nat) (δ : Bool) : Nat → List (Fin 8)
  | 0 => []
  | n + 1 => gAt f δ (n + 1) :: sideFs f δ n

/-- All files: the king's file, then both sides from the outside in. -/
def filesK (f : Fin 8) : List (Fin 8) :=
  f :: (sideFs f.val true (7 - f.val) ++ sideFs f.val false f.val)

theorem filesK_perm (f : Fin 8) : (filesK f).Perm (List.finRange 8) := by
  revert f; decide

/-- All squares in reading order. -/
def sqsK (f : Fin 8) : List Sq := (filesK f).flatMap fileSqs

theorem perm_flatMap {α β : Type} {l l' : List α} (h : l.Perm l') (g : α → List β) :
    (l.flatMap g).Perm (l'.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sqsK_perm (f : Fin 8) : (sqsK f).Perm sqs := perm_flatMap (filesK_perm f) _

theorem mem_sqsK (f : Fin 8) (s : Sq) : s ∈ sqsK f := (sqsK_perm f).mem_iff.2 (mem_sqs s)

theorem sideB_eq (c : Color) (b : Board) (f : Nat) (δ : Bool) (n : Nat) :
    sideB c b f δ n = (sideFs f δ n).map (colB c b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sideB, sideFs, ih]

/-! ## Positions of the men -/

section
variable (c : Color) (b : Board)

def isM (s : Sq) : Bool := decide (shOf c (b s) = .m)

theorem posAt_snd (cl : Nat → Cls) (g : Fin 8) (l : List (Fin 8)) (y : Nat)
    (h : ∀ j (hj : j < l.length), (l[j]).val = y + j) :
    (posAt cl g y (l.map fun z => shOf c (b (sq g z)))).map Prod.snd =
      (l.map (sq g)).filter (isM c b) := by
  induction l generalizing y with
  | nil => rfl
  | cons z l ih =>
    have hz : z.val = y := by have := h 0 (by simp); simpa using this
    have h1 := ih (y + 1) (fun j hj => by
      have := h (j + 1) (by simpa using hj)
      simp only [List.getElem_cons_succ] at this; omega)
    simp only [List.map_cons, posAt, List.map_append, h1, List.filter_cons, isM]
    by_cases hm : shOf c (b (sq g z)) = .m
    · simp only [hm, ite_true, decide_true, List.map_cons, List.map_nil, List.singleton_append]
      rw [sq_eq_sqN, hz]
    · simp [hm]

theorem posAt_colB (cl : Nat → Cls) (g : Fin 8) :
    (posAt cl g 0 (colB c b g)).map Prod.snd = (fileSqs g).filter (isM c b) := by
  unfold colB fileSqs
  apply posAt_snd
  intro j hj; simp

theorem posS_snd (r f : Nat) (δ : Bool) (n : Nat) :
    (posS c r f δ (sideB c b f δ n)).map Prod.snd =
      ((sideFs f δ n).flatMap fileSqs).filter (isM c b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sideB, posS, List.map_append, ih, sideFs, List.flatMap_cons, List.filter_append,
      sideB_length, posAt_colB]

/-- Positions of the men of a board, with classes. -/
def posB (f r : Fin 8) : List (Cls × Sq) :=
  posAll c r.val f.val f (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)

theorem posB_snd (f r : Fin 8) : (posB c b f r).map Prod.snd = (sqsK f).filter (isM c b) := by
  unfold posB posAll posK sqsK filesK
  simp only [List.map_append, posS_snd, posAt_colB, List.flatMap_cons, List.flatMap_append,
    List.filter_append]

/-! ## Codes -/

abbrev Code := List Sh × List (List Sh) × List (List Sh) × List Tag

def codeK (f r : Fin 8) : Code :=
  (colB c b f, sideB c b f.val true (7 - f.val), sideB c b f.val false f.val,
    (posB c b f r).map fun p => tagOf p.2 (b p.2))

end

theorem colB_inj {c : Color} {b b' : Board} {g : Fin 8} (h : colB c b g = colB c b' g) (y : Fin 8) :
    shOf c (b (sq g y)) = shOf c (b' (sq g y)) := by
  unfold colB at h
  exact List.map_inj_left.1 h y (by simp)

theorem code_shape {c : Color} {b b' : Board} {f r : Fin 8} (h : codeK c b f r = codeK c b' f r)
    (s : Sq) : shOf c (b s) = shOf c (b' s) := by
  simp only [codeK, Prod.mk.injEq, sideB_eq] at h
  obtain ⟨h1, h2, h3, _⟩ := h
  have hs := mem_sqsK f s
  unfold sqsK filesK at hs
  simp only [List.mem_flatMap, List.mem_cons, List.mem_append, fileSqs, List.mem_map] at hs
  obtain ⟨g, hg, y, _, rfl⟩ := hs
  apply colB_inj
  rcases hg with rfl | hg | hg
  · exact h1
  · exact List.map_inj_left.1 h2 g hg
  · exact List.map_inj_left.1 h3 g hg

theorem shOf_cases {c : Color} {u v : Option Piece} (h : shOf c u = shOf c v)
    (hm : shOf c v ≠ .m) : u = v := by
  cases hv : shOf c v with
  | e => rw [shOf_e hv, shOf_e (h.trans hv)]
  | w => rw [shOf_w hv, shOf_w (h.trans hv)]
  | b => rw [shOf_b hv, shOf_b (h.trans hv)]
  | o => rw [shOf_o hv, shOf_o (h.trans hv)]
  | x => rw [shOf_x hv, shOf_x (h.trans hv)]
  | m => exact (hm hv).elim

theorem shOf_m_sy {c : Color} {v : Option Piece} (h : shOf c v = .m) : sy v = .h := by
  rcases v with _ | ⟨d, k⟩
  · rfl
  · cases d <;> cases k <;> simp [shOf, sy] at h ⊢

theorem codeK_inj {c : Color} {b b' : Board} {f r : Fin 8} (h : codeK c b f r = codeK c b' f r) :
    b = b' := by
  have hs := code_shape h
  have hB : posB c b f r = posB c b' f r := by
    simp only [codeK, Prod.mk.injEq] at h
    unfold posB; rw [h.1, h.2.1, h.2.2.1]
  have h4 : (posB c b f r).map (fun p => tagOf p.2 (b p.2)) =
      (posB c b' f r).map (fun p => tagOf p.2 (b' p.2)) := by
    simp only [codeK, Prod.mk.injEq] at h; exact h.2.2.2
  rw [hB] at h4
  funext s
  by_cases hm : shOf c (b' s) = .m
  · have : s ∈ (posB c b' f r).map Prod.snd := by
      rw [posB_snd, List.mem_filter]; exact ⟨mem_sqsK f s, by simp [isM, hm]⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
    have := List.map_inj_left.1 h4 p hp
    exact tagOf_inj _ _ _ (shOf_m_sy ((hs _).trans hm)) (shOf_m_sy hm) this
  · exact shOf_cases (hs s) hm

/-- Codes of boards with the king of color `c` on file `f`, rank `r`. -/
def codesK (c : Color) (f r : Fin 8) : List Code :=
  Cols.flatMap fun col => (Side (7 - f.val)).flatMap fun R => (Side f.val).flatMap fun L =>
    (pi ((posAll c r.val f.val f col R L).map (opts (G2 c)))).map fun τ => (col, R, L, τ)

theorem colB_mem (c : Color) (b : Board) (g : Fin 8) : colB c b g ∈ Cols := by
  unfold colB Cols
  have : List.replicate 8 allSh = (List.finRange 8).map fun _ => allSh := rfl
  rw [this]
  exact mem_pi_map _ (fun _ => allSh) _ fun _ _ => mem_allSh _

theorem sideB_mem (c : Color) (b : Board) (f : Nat) (δ : Bool) (n : Nat) :
    sideB c b f δ n ∈ Side n := by
  rw [sideB_eq]
  unfold Side
  have : List.replicate n Cols = (sideFs f δ n).map fun _ => Cols := by
    have hl : (sideFs f δ n).length = n := by
      induction n with
      | zero => rfl
      | succ n ih => simp [sideFs, ih]
    rw [List.map_const', hl]
  rw [this]
  exact mem_pi_map _ (fun _ => Cols) _ fun g _ => colB_mem c b g

theorem codeK_mem {b : Board} {c : Color} {f r : Fin 8} (h : KB b c f r) :
    codeK c b f r ∈ codesK c f r := by
  unfold codesK codeK
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨_, colB_mem c b f, _, sideB_mem c b _ true _, _, sideB_mem c b _ false _, _, ?_, rfl⟩
  apply mem_pi_map
  intro p hp
  unfold posB posAll at hp
  rw [List.mem_append, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact tag_king h p hp
  · exact tag_side h true (7 - f.val) (by simp [nSide]) p hp
  · exact tag_side h false f.val (by simp [nSide]) p hp

/-! ## Numbers -/

/-- Total statistics. -/
def stK (col : List Sh) (R L : List (List Sh)) : Stat :=
  (cstat col).add ((statS R).add (statS L))

theorem statS_map (c : Color) (b : Board) (gs : List (Fin 8)) (π : Stat → Nat)
    (h0 : π .zero = 0) (hπ : ∀ s t, π (s.add t) = π s + π t) :
    π (statS (gs.map (colB c b))) = S gs fun g => π (cstat (colB c b g)) := by
  induction gs with
  | nil => exact h0
  | cons g gs ih => simp only [List.map_cons, statS, hπ, S_cons, ih]

theorem stK_eq (c : Color) (b : Board) (f : Fin 8) (π : Stat → Nat)
    (h0 : π .zero = 0) (hπ : ∀ s t, π (s.add t) = π s + π t) :
    π (stK (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)) =
      S (List.finRange 8) fun g => π (cstat (colB c b g)) := by
  unfold stK
  rw [hπ, hπ, sideB_eq, sideB_eq, statS_map c b _ π h0 hπ, statS_map c b _ π h0 hπ, ← S_append,
    ← S_cons (f := fun g => π (cstat (colB c b g)))]
  exact S_perm (filesK_perm f) _

theorem colB_countP (c : Color) (b : Board) (a : Sh) :
    S (List.finRange 8) (fun g => (colB c b g).countP (· = a)) =
      S sqs fun s => if shOf c (b s) = a then 1 else 0 := by
  unfold sqs fileSqs colB
  simp only [S_flatMap, S_map, countP_eq_S]
  apply S_congr; intro g _; apply S_congr; intro y _; simp

theorem st_w (c : Color) (b : Board) (f : Fin 8) :
    (stK (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)).w =
      num b .white .pawn := by
  rw [stK_eq c b f (·.w) rfl (fun _ _ => rfl)]
  simp only [cstat]
  rw [colB_countP, num_eq]
  apply S_congr; intro s _
  by_cases h : shOf c (b s) = .w
  · simp [shOf_w h, shOf]
  · have : b s ≠ some ⟨.white, .pawn⟩ := fun e => h (by rw [e]; rfl)
    simp [h, this]

theorem st_b (c : Color) (b : Board) (f : Fin 8) :
    (stK (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)).b =
      num b .black .pawn := by
  rw [stK_eq c b f (·.b) rfl (fun _ _ => rfl)]
  simp only [cstat]
  rw [colB_countP, num_eq]
  apply S_congr; intro s _
  by_cases h : shOf c (b s) = .b
  · simp [shOf_b h, shOf]
  · have : b s ≠ some ⟨.black, .pawn⟩ := fun e => h (by rw [e]; rfl)
    simp [h, this]

theorem st_x (c : Color) (b : Board) (f : Fin 8) :
    (stK (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)).x =
      num b c.opp .king := by
  rw [stK_eq c b f (·.x) rfl (fun _ _ => rfl)]
  simp only [cstat]
  rw [colB_countP, num_eq]
  apply S_congr; intro s _
  by_cases h : shOf c (b s) = .x
  · have := shOf_x h; rw [h, this]; simp
  · have : b s ≠ some ⟨c.opp, .king⟩ := fun e => h (by rw [e]; cases c <;> simp [shOf, Color.opp])
    simp [h, this]

theorem st_m (c : Color) (b : Board) (f : Fin 8) :
    (stK (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)).m =
      facing b := by
  rw [stK_eq c b f (·.m) rfl (fun _ _ => rfl)]
  unfold facing
  rw [sum_eq_S]
  apply S_congr; intro g _
  rw [facingOn_eq]
  unfold cstat colB fileSqs
  simp only [List.map_map]
  have : ∀ (l : List (Fin 8)) (st : Nat × Nat),
      (l.map fun y => shOf c (b (sq g y))).foldl stepH st =
        (l.map (b ∘ sq g)).foldl faceStep st := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons y l ih =>
      intro st
      simp only [List.map_cons, List.foldl_cons, ih, Function.comp]
      congr 1
      obtain ⟨w, m⟩ := st
      rcases b (sq g y) with _ | ⟨d, k⟩
      · cases w <;> simp [shOf, stepH, faceStep]
      · cases w <;> cases d <;> cases k <;> cases c <;> simp [shOf, stepH, faceStep]
  rw [this]

theorem st_k (c : Color) (b : Board) (f r : Fin 8) :
    (stK (colB c b f) (sideB c b f.val true (7 - f.val)) (sideB c b f.val false f.val)).k =
      (posB c b f r).length := by
  rw [stK_eq c b f (·.k) rfl (fun _ _ => rfl)]
  simp only [cstat]
  rw [colB_countP, ← List.length_map (f := Prod.snd), posB_snd, ← List.countP_eq_length_filter,
    (sqsK_perm f).countP_eq, countP_eq_S]
  apply S_congr; intro s _; simp [isM]

/-- Tags of a board: number of occurrences. -/
theorem codeK_cnt (c : Color) (b : Board) (f r : Fin 8) (t : Tag) :
    Chess.Count.cnt ((posB c b f r).map fun p => tagOf p.2 (b p.2)) t =
      S sqs fun s => if isM c b s = true ∧ tagOf s (b s) = t then 1 else 0 := by
  have : (posB c b f r).map (fun p => tagOf p.2 (b p.2)) =
      ((posB c b f r).map Prod.snd).map fun s => tagOf s (b s) := by rw [List.map_map]; rfl
  rw [this, posB_snd, cnt_eq_S]
  exact S_perm (sqsK_perm f) _

theorem letterK_le (c : Color) (b : Board) (f r : Fin 8) (d : Color) (k : Kind) (l : Lt)
    (hl : ∀ s v, tagOf s v = .m d l → v = some ⟨d, k⟩) :
    Chess.Count.cnt ((posB c b f r).map fun p => tagOf p.2 (b p.2)) (.m d l) ≤ num b d k := by
  rw [codeK_cnt, num_eq]; apply S_mono; intro s _
  by_cases h : isM c b s = true ∧ tagOf s (b s) = .m d l
  · rw [ite_eq_left h]; simp [hl s _ h.2]
  · simp [h]

theorem bishopK_le (c : Color) (b : Board) (f r : Fin 8) (d : Color) (dark : Bool) :
    Chess.Count.cnt ((posB c b f r).map fun p => tagOf p.2 (b p.2))
      (.m d (if dark then .Bd else .Bl)) ≤ bishopsOn b d dark := by
  rw [codeK_cnt]; unfold bishopsOn; rw [cnt_sq]; apply S_mono; intro s _
  by_cases h : isM c b s = true ∧ tagOf s (b s) = .m d (if dark then .Bd else .Bl)
  · have := tag_kind s _ d _ h.2
    rw [ite_eq_left h]
    cases dark
    · simp at this; simp [this]
    · simp at this; simp [this]
  · simp [h]

theorem excK_le (c : Color) (b : Board) (f r : Fin 8) (d : Color) :
    exc (Chess.Count.cnt ((posB c b f r).map fun p => tagOf p.2 (b p.2))) d ≤ excess b d := by
  have hq := letterK_le c b f r d .queen .Q fun s v h => (tag_kind s v d _ h).1
  have hr := letterK_le c b f r d .rook .R fun s v h => (tag_kind s v d _ h).1
  have hn := letterK_le c b f r d .knight .N fun s v h => (tag_kind s v d _ h).1
  have h1 := bishopK_le c b f r d true
  have h2 := bishopK_le c b f r d false
  simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2
  unfold exc excess; omega

theorem kingsK (c : Color) (b : Board) (f r : Fin 8) (d : Color) :
    Chess.Count.cnt ((posB c b f r).map fun p => tagOf p.2 (b p.2)) (.m d .K) = 0 := by
  rw [codeK_cnt]; apply S_eq_zero; intro s _
  apply ite_eq_right
  rintro ⟨h1, h2⟩
  have := (tag_kind s _ d _ h2).1
  simp only at this
  unfold isM at h1
  rw [this] at h1
  cases c <;> cases d <;> simp [shOf] at h1

theorem menK_ge (c : Color) (b : Board) (f r : Fin 8) :
    let μ := Chess.Count.cnt ((posB c b f r).map fun p => tagOf p.2 (b p.2))
    tot μ .white + tot μ .black + num b .white .king + num b .black .king +
      num b .white .pawn + num b .black .pawn ≤ men b := by
  intro μ
  unfold tot men
  rw [cnt_sq]
  simp only [μ, codeK_cnt, num_eq, ← S_add]
  apply S_mono; intro s _
  unfold isM
  rcases b s with _ | ⟨d, k⟩
  · simp [shOf]
  · by_cases hd : isDark s = true <;> cases c <;> cases d <;> cases k <;> simp [shOf, tagOf, hd]

theorem codeK_ok (c : Color) (b : Board) (f r : Fin 8) (hI : BoardInv b) :
    matF (num b .white .pawn) (num b .black .pawn) (facing b) 2 0 0
      (Chess.Count.cnt ((posB c b f r).map fun p => tagOf p.2 (b p.2))) = 1 := by
  have h1 := kingsK c b f r .white
  have h2 := kingsK c b f r .black
  have h3 := menK_ge c b f r
  have h4 := excK_le c b f r .white
  have h5 := excK_le c b f r .black
  have := hI.whitePawns
  have := hI.blackPawns
  have := hI.budget
  have := hI.whiteKing
  have := hI.blackKing
  unfold matF
  rw [ite_eq_left]
  refine ⟨h1, h2, ?_⟩
  simp only [matOk, Bool.and_eq_true, decide_eq_true_eq]
  simp only at h3
  omega

/-! ## The bound -/

/-- Number of men per class for which the letter bound has to be checked. -/
def cO (ps : List (Cls × Sq)) : Nat := ps.countP fun p => isO p.1
def cG (ps : List (Cls × Sq)) : Nat := ps.countP fun p => isG p.1
def cH (ps : List (Cls × Sq)) : Nat := ps.countP isH

theorem isJ_split (ps : List (Cls × Sq)) : ps.countP isJ = cO ps + cG ps := by
  unfold cO cG
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.countP_cons, ih]
    obtain ⟨q, s⟩ := p
    cases q <;> simp [isJ, isO, isG] <;> omega

/-- `cc k a b m` bounds the weighted number of letterings of `k` men. -/
def LetterBound (c : Color) (cc : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ (ps : List (Cls × Sq)) (a b m : Nat), m ≤ a → m ≤ b → cO ps ≤ 4 → cG ps ≤ 4 → cH ps ≤ 8 →
    asg (G2 c) ps (matF a b m 2 0 0) * (4 ^ (cO ps + cG ps) * 8 ^ cH ps) ≤
      cc ps.length a b m * (3 ^ (cO ps + cG ps) * 7 ^ cH ps)

def cS (cc : Nat → Nat → Nat → Nat → Nat) (s : Stat) : Nat :=
  if s.x = 1 then cc s.k s.w s.b s.m else 0

theorem posAt_length (cl : Nat → Cls) (g : Fin 8) (col : List Sh) (y : Nat) :
    (posAt cl g y col).length = (cstat col).k := by
  unfold cstat
  induction col generalizing y with
  | nil => rfl
  | cons a col ih =>
    simp only [posAt, List.length_append, ih, List.countP_cons]
    by_cases h : a = .m <;> simp [h]; omega

theorem posS_length (c : Color) (r f : Nat) (δ : Bool) (R : List (List Sh)) :
    (posS c r f δ R).length = (statS R).k := by
  induction R with
  | nil => rfl
  | cons col R ih => simp only [posS, List.length_append, posAt_length, ih, statS, Stat.add]

theorem posAll_length (c : Color) (r f : Nat) (g : Fin 8) (col : List Sh) (R L : List (List Sh)) :
    (posAll c r f g col R L).length = (stK col R L).k := by
  simp only [posAll, posK, List.length_append, posAt_length, posS_length, stK, Stat.add]

theorem foldH_le (u : List Sh) (st : Nat × Nat) :
    (u.foldl stepH st).1 + (u.foldl stepH st).2 ≤ st.1 + st.2 + u.countP (· = .w) ∧
    (u.foldl stepH st).2 ≤ st.2 + u.countP (· = .b) := by
  induction u generalizing st with
  | nil => simp
  | cons y u ih =>
    simp only [List.foldl_cons, List.countP_cons]
    have h := ih (stepH st y)
    refine ⟨Nat.le_trans h.1 ?_, Nat.le_trans h.2 ?_⟩ <;> obtain ⟨w, m⟩ := st <;>
      cases w <;> cases y <;> simp [stepH] <;> omega

theorem cstat_m_le (col : List Sh) : (cstat col).m ≤ (cstat col).w ∧ (cstat col).m ≤ (cstat col).b := by
  have := foldH_le col (0, 0)
  simp only [cstat] at this ⊢
  omega

theorem statS_m_le (R : List (List Sh)) : (statS R).m ≤ (statS R).w ∧ (statS R).m ≤ (statS R).b := by
  induction R with
  | nil => simp [statS, Stat.zero]
  | cons col R ih =>
    have := cstat_m_le col
    simp only [statS, Stat.add]; omega

theorem stK_m_le (col : List Sh) (R L : List (List Sh)) :
    (stK col R L).m ≤ (stK col R L).w ∧ (stK col R L).m ≤ (stK col R L).b := by
  have h1 := cstat_m_le col
  have h2 := statS_m_le R
  have h3 := statS_m_le L
  simp only [stK, Stat.add]; omega

/-- Boards with an unattacked king of color `c` on a given square. -/
theorem king_card (c : Color) (cc : Nat → Nat → Nat → Nat → Nat) (hcc : LetterBound c cc)
    (f r : Fin 8) :
    ∃ N, 2 ^ 40 * N ≤ ev (totF c r.val f.val) (cS cc) ∧
      CardLE (fun b : Board => KB b c f r) N := by
  classical
  let good : List Sh → List (List Sh) → List (List Sh) → Prop := fun col R L =>
    okKing r.val col ∧ okSide c r.val R ∧ okSide c r.val L ∧ (stK col R L).x = 1
  let Q : Code → Bool := fun z =>
    decide (good z.1 z.2.1 z.2.2.1 ∧ matF (stK z.1 z.2.1 z.2.2.1).w (stK z.1 z.2.1 z.2.2.1).b
      (stK z.1 z.2.1 z.2.2.1).m 2 0 0 (Chess.Count.cnt z.2.2.2) = 1)
  refine ⟨S (codesK c f r) fun z => if Q z then 1 else 0, ?_, ?_⟩
  · refine Nat.le_trans ?_ (totF_ge c r.val f.val r.isLt (cS cc))
    unfold codesK
    simp only [S_flatMap, S_map, ← S_mul_left]
    apply S_mono; intro col _
    apply S_mono; intro R hR
    apply S_mono; intro L hL
    simp only [S_mul_left]
    have hRl : R.length = 7 - f.val := by simpa using length_of_mem_pi hR
    have hLl : L.length = f.val := by simpa using length_of_mem_pi hL
    by_cases hg : good col R L
    · have hrel := all_rel c r.val f.val r.isLt f col R L hg.1 (by omega) hg.2.1 (by omega) hg.2.2.1
      simp only [hRl, hLl, isJ_split] at hrel
      rw [show (posAll c r.val f.val f col R L).countP isH =
        cH (posAll c r.val f.val f col R L) from rfl] at hrel
      have hc1 := king_counts r.val r.isLt f col hg.1.1
      have hc2 := side_counts c r.val f.val true r.isLt R (by omega) hg.2.1
      have hc3 := side_counts c r.val f.val false r.isLt L (by omega) hg.2.2.1
      have hk1 := knT_le r.val R.length r.isLt (by omega)
      have hk2 := knT_le r.val L.length r.isLt (by omega)
      have hlb := hcc (posAll c r.val f.val f col R L) (stK col R L).w (stK col R L).b
        (stK col R L).m (stK_m_le col R L).1 (stK_m_le col R L).2
        (by simp only [cO, posAll, List.countP_append]; omega)
        (by simp only [cG, posAll, List.countP_append]; omega)
        (by simp only [cH, posAll, List.countP_append]; omega)
      rw [posAll_length] at hlb
      have hA : S (pi ((posAll c r.val f.val f col R L).map (opts (G2 c)))) (fun τ =>
          if Q (col, R, L, τ) = true then 1 else 0) ≤
          asg (G2 c) (posAll c r.val f.val f col R L)
            (matF (stK col R L).w (stK col R L).b (stK col R L).m 2 0 0) := by
        apply S_mono; intro τ _
        by_cases h : Q (col, R, L, τ) = true
        · rw [ite_eq_left h]
          have := (of_decide_eq_true h).2
          exact Nat.le_of_eq this.symm
        · simp [h]
      generalize cO (posAll c r.val f.val f col R L) + cG (posAll c r.val f.val f col R L) = J at *
      generalize cH (posAll c r.val f.val f col R L) = H at *
      have hcS : cS cc (stK col R L) = cc (stK col R L).k (stK col R L).w (stK col R L).b
          (stK col R L).m := ite_eq_left hg.2.2.2
      change _ ≤ _ * cS cc (stK col R L)
      rw [hcS]
      generalize cc (stK col R L).k (stK col R L).w (stK col R L).b (stK col R L).m = C at *
      refine Nat.le_trans (Nat.mul_le_mul_left _ hA) ?_
      have hp : 0 < 4 ^ J * 8 ^ H := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      apply Nat.le_of_mul_le_mul_right _ hp
      calc _ = 2 ^ 40 * (asg (G2 c) (posAll c r.val f.val f col R L)
            (matF (stK col R L).w (stK col R L).b (stK col R L).m 2 0 0) * (4 ^ J * 8 ^ H)) := by
              ac_rfl
        _ ≤ 2 ^ 40 * (C * (3 ^ J * 7 ^ H)) := Nat.mul_le_mul_left _ hlb
        _ = C * (3 ^ J * 7 ^ H * 2 ^ 40) := by ac_rfl
        _ = _ := by rw [← hrel]; ac_rfl
    · have : S (pi ((posAll c r.val f.val f col R L).map (opts (G2 c)))) (fun τ =>
          if Q (col, R, L, τ) = true then 1 else 0) = 0 := by
        apply S_eq_zero; intro τ _
        apply ite_eq_right
        intro h; exact hg (of_decide_eq_true h).1
      rw [this]; exact Nat.zero_le _
  · apply CardLE.of_list (codesK c f r) (fun b => codeK c b f r) Q
    · intro b b' _ _ h; exact codeK_inj h
    · intro b h
      refine ⟨codeK_mem h, ?_⟩
      apply decide_eq_true
      refine ⟨⟨okKing_board h, okSide_board h true _ (by simp [nSide]),
        okSide_board h false _ (by simp [nSide]), ?_⟩, ?_⟩
      · simp only [codeK, st_x]; exact numK h.inv _
      · simp only [codeK, st_w, st_b, st_m]; exact codeK_ok c b f r h.inv

/-- Sum over all squares of the own king. -/
def geoSum (c : Color) (φ : Stat → Nat) : Nat :=
  S (List.finRange 8) fun r => S (List.finRange 8) fun f => ev (totF c r.val f.val) φ

theorem safe_card (c : Color) (cc : Nat → Nat → Nat → Nat → Nat) (hcc : LetterBound c cc) :
    CardLE (fun b : Board => BoardInv b ∧ kingSafe b c = true) (geoSum c (cS cc) / 2 ^ 40) := by
  have h := fun f r => king_card c cc hcc f r
  have h1 : CardLE (fun b : Board => ∃ r ∈ List.finRange 8, ∃ f ∈ List.finRange 8, KB b c f r)
      (S (List.finRange 8) fun r => S (List.finRange 8) fun f => (h f r).choose) :=
    CardLE.exists_mem _ _ fun r _ => CardLE.exists_mem _ _ fun f _ => (h f r).choose_spec.2
  refine h1.mono ?_ ?_
  · rintro b ⟨hI, hs⟩
    have hk := numK hI c
    have : ∃ s, b s = some ⟨c, .king⟩ := by
      apply Classical.byContradiction
      intro hn
      have h0 : num b c .king = 0 := by
        rw [num_eq]; apply S_eq_zero; intro s _
        exact ite_eq_right fun e => hn ⟨s, e⟩
      omega
    obtain ⟨s, hs'⟩ := this
    have hsq : ∃ f r : Fin 8, s = sqN f r.val := by
      refine ⟨⟨s.val % 8, by omega⟩, ⟨s.val / 8, by omega⟩, ?_⟩
      apply Fin.ext; simp only [sqN]; omega
    obtain ⟨f, r, rfl⟩ := hsq
    exact ⟨r, by simp, f, by simp, hI, hs', unatt_of_safe hs hs'⟩
  · rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
    unfold geoSum
    rw [← S_mul_left]
    apply S_mono; intro r _
    rw [← S_mul_left]
    apply S_mono; intro f _
    exact (h f r).choose_spec.1

end Chess.Count
