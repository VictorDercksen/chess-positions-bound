import ChessBound.CountTab
import ChessBound.CountFast
/-!
# First bound: material, bishop colours and pawn structure

All numerical facts here are checked by the kernel.
-/

namespace Chess.Count

set_option maxRecDepth 100000
-- One kernel evaluation at a time keeps memory below about 1.5 GB.
set_option Elab.async false

theorem chkW_append (l l' : List Nat) (N : Nat) (h : chkW N l = true)
    (h' : chkW (N + l.length) l' = true) : chkW N (l ++ l') = true := by
  induction l generalizing N with
  | nil => simpa using h'
  | cons v l ih =>
    simp only [List.cons_append, chkW, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih (N + 1) h.2 (by
      rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h')⟩

theorem mt0 : chkW 0 matTab0 = true := by decide +kernel
theorem mt1 : chkW 7 matTab1 = true := by decide +kernel
theorem mt2 : chkW 14 matTab2 = true := by decide +kernel
theorem mt3 : chkW 21 matTab3 = true := by decide +kernel
theorem mt4 : chkW 28 matTab4 = true := by decide +kernel
theorem mt5 : chkW 35 matTab5 = true := by decide +kernel
theorem mt6 : chkW 42 matTab6 = true := by decide +kernel
theorem mt7 : chkW 49 matTab7 = true := by decide +kernel
theorem mt8 : chkW 56 matTab8 = true := by decide +kernel

theorem matTab_ok : tabOK matTab :=
  tabOK_of_chk (chkW_append _ _ _ mt0 (chkW_append _ _ _ mt1 (chkW_append _ _ _ mt2
    (chkW_append _ _ _ mt3 (chkW_append _ _ _ mt4 (chkW_append _ _ _ mt5 (chkW_append _ _ _ mt6
      (chkW_append _ _ _ mt7 mt8)))))))) (by decide) (by decide +kernel)

/-- Literal pawn table of a kind of case. -/
def pawnTab : Option Color → List (List (List Nat))
  | none => pawn0
  | some .white => pawnW
  | some .black => pawnB

theorem pawnTab_ok (o : Option Color) : chkC (pawnTab o) (TT o % Bp ^ 18432) = true := by
  rcases o with _ | c
  · decide +kernel
  · cases c <;> decide +kernel

/-- Data of a case: kind, prescribed squares, prescribed men, free white and black kings. -/
abbrev Par := Option Color × Nat × Nat × Nat × Nat

/-- Prescribed men of one side: king and rooks that may castle. -/
def cw (a b : Bool) : Nat := if a || b then 1 + (if a then 1 else 0) + (if b then 1 else 0) else 0

def Case.par (k : Case) : Par :=
  let o := cw k.cas.wk k.cas.wq + cw k.cas.bk k.cas.bq
  (k.cls, o + (if k.ep.isSome then 2 else 0), o, if k.cas.wk || k.cas.wq then 0 else 1,
    if k.cas.bk || k.cas.bq then 0 else 1)

def okFix : Option (Option Piece) → Bool
  | none => true
  | some none => true
  | some (some ⟨_, .pawn⟩) => false
  | some (some _) => true

def isKing (c : Color) : Option (Option Piece) → Nat
  | some (some ⟨d, .king⟩) => if d = c then 1 else 0
  | _ => 0

def isMan : Option (Option Piece) → Nat
  | some (some _) => 1
  | _ => 0

/-- All side conditions of a case as one Boolean. -/
def Case.chk (k : Case) : Bool :=
  sqs.all (fun s => okFix (k.pat.fix s) && !(k.pat.al s).contains .x) &&
  (Nat.beq (k.par.2.2.2.1 + S sqs fun s => isKing .white (k.pat.fix s)) 1 &&
  (Nat.beq (k.par.2.2.2.2 + S sqs fun s => isKing .black (k.pat.fix s)) 1 &&
  (Nat.beq (S sqs fun s => isMan (k.pat.fix s)) k.par.2.2.1 &&
  (Nat.beq (k.pat.nfix sqs) k.par.2.1 &&
  Nat.blt (prodL ((sqs.map k.pat.alph).map List.length)) Bp))))

theorem chk_all : ∀ k ∈ cases, k.chk = true := by
  have h : ∀ t a b, (casesOf t a b).all Case.chk = true := by
    intro t a b
    cases t <;> cases a <;> cases b <;> decide +kernel
  exact forall_cases fun t a b k hk => List.all_eq_true.1 (h t a b) k hk

theorem case_good (k : Case) (hk : k ∈ cases) :
    k.pat.Good (TT k.cls) k.par.2.1 k.par.2.2.1 k.par.2.2.2.1 k.par.2.2.2.2 := by
  have h := chk_all k hk
  simp only [Case.chk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have a1 : ∀ s, (k.pat.fix s).all (fun v => sy v = .h) = true := by
    intro s
    have := List.all_eq_true.1 h1 s (mem_sqs s)
    rw [Bool.and_eq_true] at this
    revert this
    rcases k.pat.fix s with _ | _ | ⟨c, k⟩
    · simp
    · simp [sy]
    · cases c <;> cases k <;> simp [sy, okFix]
  have hK : ∀ c v, isKing c v = if v = some (some ⟨c, .king⟩) then 1 else 0 := by
    intro c v
    rcases v with _ | _ | ⟨d, k⟩
    · rfl
    · rfl
    · cases c <;> cases d <;> cases k <;> rfl
  have hM : ∀ v, isMan v = if (v.any Option.isSome) = true then 1 else 0 := by
    intro v; rcases v with _ | _ | p <;> rfl
  have a2 := Nat.eq_of_beq_eq_true h2
  have a3 := Nat.eq_of_beq_eq_true h3
  have a4 := Nat.eq_of_beq_eq_true h4
  have a6 := Nat.eq_of_beq_eq_true h5
  rw [Nat.blt_eq] at h6
  simp only [hK, hM] at a2 a3 a4
  have a5 : ∀ s, .x ∉ k.pat.al s := by
    intro s hs
    have := List.all_eq_true.1 h1 s (mem_sqs s)
    rw [Bool.and_eq_true] at this
    simp [hs] at this
  exact { nopawn := fun s v h => by have := a1 s; rw [h] at this; simpa using this
          kingW := a2, kingB := a3, occ_eq := a4, nox := a5, size := h6, nf_eq := a6
          T_eq := T_cls k hk }

/-- Value of a case, computed from the literal tables. -/
def parN (x : Par) : Nat :=
  patF (puT matTab 63) (pvT matTab 63) (cumL (pawnTab x.1)) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem case_card' (k : Case) (hk : k ∈ cases) : CardLE k.Has (parN k.par) := by
  have h := case_card k _ _ _ _ _ (case_good k hk)
  have hN : 64 - k.par.2.1 - k.par.2.2.2.1 - k.par.2.2.2.2 < matTab.length := by
    have hl : matTab.length = 63 := by decide +kernel
    have h : cases.all (fun k =>
        Nat.blt (64 - k.par.2.1 - k.par.2.2.2.1 - k.par.2.2.2.2) 63) = true := by decide +kernel
    have h := List.all_eq_true.1 h k hk
    rw [Nat.blt_eq] at h
    rw [hl]; exact h
  rw [patE_eq matTab_ok _ (getC (pawnTab k.cls)) (chkC_ok (pawnTab_ok k.cls)) _ _ _ _ hN,
    ← patF_eq matTab matTab.length _ _ (cumL_ok (pawnTab k.cls)) _ _ _ _ hN] at h
  have hl : matTab.length = 63 := by decide +kernel
  rw [hl] at h
  exact h

/-- Data of one kind and one state of the white castling rights, with multiplicities. -/
def rowOf (e : Nat × Option Color) (w : Nat × Nat) : List (Nat × Par) :=
  [(1, 0), (2, 2), (1, 3)].map fun b =>
    (e.1 * w.1 * b.1, (e.2, w.2 + b.2 + (if e.2.isSome then 2 else 0), w.2 + b.2,
      if w.2 = 0 then 1 else 0, if b.2 = 0 then 1 else 0))

/-- The different data of one kind with their multiplicities. -/
def classesOf (e : Nat × Option Color) : List (Nat × Par) :=
  rowOf e (1, 0) ++ (rowOf e (2, 2) ++ rowOf e (1, 3))

def classes : List (Nat × Par) :=
  classesOf (2, none) ++ (classesOf (14, some .white) ++ classesOf (14, some .black))

theorem classes_perm : (cases.map Case.par).Perm
    (classes.flatMap fun x => List.replicate x.1 x.2) := by decide +kernel

theorem S_perm {α : Type u} {l l' : List α} (h : l.Perm l') (f : α → Nat) : S l f = S l' f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [S_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem S_cases : S cases (fun k => parN k.par) = S classes (fun x => x.1 * parN x.2) := by
  rw [← S_map, S_perm classes_perm, S_flatMap]
  apply S_congr; intro x _
  rw [S_congr (l := List.replicate x.1 x.2) (g := fun _ => parN x.2), S_const, List.length_replicate]
  intro y hy; rw [List.eq_of_mem_replicate hy]

/-- Positions with some castling right and no en passant target. -/
def castleN : Nat := 56339957261132196149015708347774995576588998
/-- Positions with an en passant target. -/
def epN : Nat := 18944484291788757957191502863355107531242418 + 18944259010432029262690947057668003228645404

theorem cas0 : S (rowOf (2, none) (1, 0)).tail (fun x => x.1 * parN x.2) = 28079843135767870919757905410766985474939846 := by
  decide +kernel
theorem cas1 : S (rowOf (2, none) (2, 2)) (fun x => x.1 * parN x.2) = 26014960500238780024282786666455196383408732 := by
  decide +kernel
theorem cas2 : S (rowOf (2, none) (1, 3)) (fun x => x.1 * parN x.2) = 2245153625125545204975016270552813718240420 := by
  decide +kernel
theorem epW0 : S (rowOf (14, some .white) (1, 0)) (fun x => x.1 * parN x.2) = 18831917577754990505184917247513337821128186 := by
  decide +kernel
theorem epW1 : S (rowOf (14, some .white) (2, 2)) (fun x => x.1 * parN x.2) = 104334115695844018782422663468355172851884 := by
  decide +kernel
theorem epW2 : S (rowOf (14, some .white) (1, 3)) (fun x => x.1 * parN x.2) = 8232598337923433224162952373414537262348 := by
  decide +kernel
theorem epB0 : S (rowOf (14, some .black) (1, 0)) (fun x => x.1 * parN x.2) = 18831693710583963428597056439483892524473146 := by
  decide +kernel
theorem epB1 : S (rowOf (14, some .black) (2, 2)) (fun x => x.1 * parN x.2) = 104332779278014430092872989425452789694460 := by
  decide +kernel
theorem epB2 : S (rowOf (14, some .black) (1, 3)) (fun x => x.1 * parN x.2) = 8232520570051404001017628758657914477798 := by
  decide +kernel

/-- Plain positions with a given side to move. -/
def plainN : Nat := 2591054260765307615913081468434079235246361952

theorem plain_eq : parN (none, 0, 0, 1, 1) = plainN := by decide +kernel

/-- The first bound. -/
def N1 : Nat := 5276337222093968215195061095136956576829200724

theorem inv_card1 : CardLE Inv N1 := by
  refine (CardLE.exists_mem cases (fun k => parN k.par) case_card').mono
    (fun p hp => inv_case hp) ?_
  rw [S_cases]
  simp only [classes, classesOf, S_append, cas1, cas2, epW0, epW1, epW2, epB0, epB1, epB2]
  rw [show rowOf (2, none) (1, 0) = (2, (none, 0, 0, 1, 1)) :: (rowOf (2, none) (1, 0)).tail from rfl,
    S_cons, cas0]
  simp only [plain_eq]
  decide +kernel

end Chess.Count
