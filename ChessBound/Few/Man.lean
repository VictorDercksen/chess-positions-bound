import ChessBound.CheckSpec
import ChessBound.Few.Classify

/-! A layer fixes the extra man, its owner, square and possible castling right.
The owner's king is w, the defender's king b. The turn flag is true for the defender. -/
namespace Chess.Few.Three

structure Layer where
  c : Color
  k : Kind
  p : Sq
  right : Bool
  deriving DecidableEq, Repr

def flags (c : Color) (p : Sq) : Castling :=
  ⟨c == .white && p == 7, c == .white && p == 0, c == .black && p == 63,
    c == .black && p == 56⟩

def board (l : Layer) (w b : Sq) : Board :=
  setSq (bare l.c w b).board l.p (some ⟨l.c,l.k⟩)

def pos (l : Layer) (w b : Sq) (t : Bool) : Position :=
  ⟨board l w b, if t then l.c.opp else l.c, if l.right then flags l.c l.p else Low.noC, none⟩

structure Fits (l : Layer) (w b : Sq) : Prop where
  sep : far w b = true
  wp : w ≠ l.p
  bp : b ≠ l.p
  nk : l.k ≠ .king

variable {l : Layer} {w b : Sq}

theorem Fits.wb (h : Fits l w b) : w ≠ b := apart h.sep

theorem Fits.owner (h : Fits l w b) : board l w b w = some ⟨l.c,.king⟩ := by
  simp [board, setSq, bare, h.wp]

theorem Fits.defender (h : Fits l w b) : board l w b b = some ⟨l.c.opp,.king⟩ := by
  simp [board, setSq, bare, h.bp, h.wb.symm]

theorem extra (l : Layer) (w b : Sq) : board l w b l.p = some ⟨l.c,l.k⟩ :=
  setSq_same ..

theorem Fits.king (h : Fits l w b) {s : Sq} {d : Color}
    (hs : board l w b s = some ⟨d,.king⟩) :
    (s = w ∧ d = l.c) ∨ (s = b ∧ d = l.c.opp) := by
  by_cases hp : s = l.p
  · rw [hp, extra] at hs
    exact (h.nk (congrArg Piece.kind (Option.some.inj hs))).elim
  by_cases hw : s = w
  · rw [hw,h.owner] at hs
    exact .inl ⟨hw, congrArg Piece.color (Option.some.inj hs.symm)⟩
  by_cases hb : s = b
  · rw [hb,h.defender] at hs
    exact .inr ⟨hb, congrArg Piece.color (Option.some.inj hs.symm)⟩
  simp [board,setSq,bare,hp,hw,hb] at hs

theorem Fits.own (h : Fits l w b) {s : Sq} {k : Kind}
    (hs : board l w b s = some ⟨l.c,k⟩) :
    (s = w ∧ k = .king) ∨ (s = l.p ∧ k = l.k) := by
  by_cases hp : s = l.p
  · rw [hp,extra] at hs
    exact .inr ⟨hp,congrArg Piece.kind (Option.some.inj hs.symm)⟩
  by_cases hw : s = w
  · rw [hw,h.owner] at hs
    exact .inl ⟨hw,congrArg Piece.kind (Option.some.inj hs.symm)⟩
  simp [board,setSq,bare,hp,hw,opp_ne] at hs

theorem Fits.enemy (h : Fits l w b) {s : Sq} {k : Kind}
    (hs : board l w b s = some ⟨l.c.opp,k⟩) : s = b ∧ k = .king := by
  by_cases hb : s = b
  · rw [hb,h.defender] at hs
    exact ⟨hb,congrArg Piece.kind (Option.some.inj hs.symm)⟩
  simp only [board,setSq,bare] at hs
  split at hs
  · exact (opp_ne l.c (congrArg Piece.color (Option.some.inj hs.symm))).elim
  split at hs
  · exact (opp_ne l.c (congrArg Piece.color (Option.some.inj hs.symm))).elim
  simp at hs

theorem Fits.count (h : Fits l w b) : men (board l w b) = 3 := by
  have a := cntP_setSq isM (bare l.c w b).board l.p (some ⟨l.c,l.k⟩)
  have e : (bare l.c w b).board l.p = none := by simp [bare,h.wp.symm,h.bp.symm]
  rw [e, ← men_eq, ← men_eq, two h.wb] at a
  exact a

/-- Geometry as seen from the defending king, without the board lookup. -/
def check (f : Board) (c : Color) (k : Kind) (b p : Sq) : Bool :=
  match k with
  | .knight => knightDirs.any fun d => shift b d == some p
  | .king => kingDirs.any fun d => shift b d == some p
  | .pawn => [((1 : Int), -fwd c), (-1, -fwd c)].any fun d => shift b d == some p
  | .rook => slideOk f rookDirs b p
  | .bishop => slideOk f bishopDirs b p
  | .queen => slideOk f kingDirs b p

theorem from_eq {f : Board} {c : Color} {k : Kind} {p : Sq} (s : Sq)
    (h : f p = some ⟨c,k⟩) : atkFrom f c s p = check f c k s p := by
  cases k <;> simp [atkFrom,h,check]

theorem far_safe {x y : Sq} (h : far x y = true) (f : Board) (c : Color) :
    check f c .king x y = false ∧ check f c .king y x = false := by
  constructor <;> rw [Bool.eq_false_iff] <;> intro ha
  · have hs := (step_iff x y).mpr ha
    simp [step,far] at hs h
    omega
  · have hs := (step_iff y x).mpr ha
    simp [step,far] at hs h
    omega

theorem Fits.safeOwner (h : Fits l w b) : kingSafe (board l w b) l.c = true := by
  apply Low.kingSafe_of _ _ w
  · intro s hs
    exact ((h.king hs).resolve_right fun g => opp_ne l.c g.2.symm).1
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨s,hs⟩ := attacked_iff.mp ha
  obtain ⟨k,hk,_⟩ := atkFrom_spec hs
  obtain ⟨rfl,rfl⟩ := h.enemy hk
  rw [from_eq _ hk,(far_safe h.sep _ _).1] at hs
  contradiction

theorem Fits.safeDefender (h : Fits l w b) (hc : check (board l w b) l.c l.k b l.p = false) :
    kingSafe (board l w b) l.c.opp = true := by
  apply Low.kingSafe_of _ _ b
  · intro s hs
    exact ((h.king hs).resolve_left fun g => opp_ne l.c g.2).1
  rw [opp_opp, Bool.eq_false_iff]
  intro ha
  obtain ⟨s,hs⟩ := attacked_iff.mp ha
  obtain ⟨k,hk,_⟩ := atkFrom_spec hs
  rcases h.own hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [from_eq _ hk,(far_safe h.sep _ _).2] at hs
    contradiction
  · rw [from_eq _ hk,hc] at hs
    contradiction

end Chess.Few.Three
