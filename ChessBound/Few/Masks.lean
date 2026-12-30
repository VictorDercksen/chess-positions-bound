import ChessBound.Few.Bits

namespace Chess.Few.Three

/-- A slider attacks exactly until the owner's king blocks it. -/
def rays (ds : List (Int × Int)) (b p : Sq) : Nat :=
  union ds fun d =>
    let r := ray b d
    if r.contains p then diff ones (Low.rem (r.takeWhile (· != p))) else 0

theorem offRay : ∀ b : Sq, ∀ d ∈ kingDirs, b ∉ ray b d := by decide +kernel

theorem rays_iff (ds : List (Int × Int)) (sub : ∀ d ∈ ds, d ∈ kingDirs)
    (l : Layer) (w b : Sq) :
    (rays ds b l.p).testBit w.val = true ↔ slideOk (board l w b) ds b l.p = true := by
  have one : ones.testBit w.val = true :=
    (Nat.testBit_two_pow_sub_one 64 w.val).trans (decide_eq_true w.isLt)
  simp only [rays, in_union, slideOk, List.any_eq_true, Bool.and_eq_true]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  by_cases hc : (ray b d).contains l.p = true
  · rw [ite_eq_left hc, diff, Nat.testBit_xor, Nat.testBit_and, one]
    simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff,
      hc, true_and, List.all_eq_true, beq_iff_eq]
    constructor
    · intro h s hs
      have hw : s ≠ w := by rintro rfl; exact h (Low.rem_mem.mpr hs)
      have hb : s ≠ b := by rintro rfl; exact offRay _ _ (sub d hd) (List.takeWhile_subset _ hs)
      have hp : s ≠ l.p := bne_iff_ne.mp (List.all_eq_true.mp List.all_takeWhile s hs)
      simp [board,setSq,bare,hp,hw,hb]
    · intro h hw
      have a := h w (Low.rem_mem.mp hw)
      by_cases hp : w = l.p <;> simp [board,setSq,bare,hp] at a
  · rw [ite_eq_right hc]; simp_all

def attackedRow (l : Layer) (b : Sq) : Nat :=
  match l.k with
  | .bishop => rays bishopDirs b l.p
  | .rook => rays rookDirs b l.p
  | .queen => rays kingDirs b l.p
  | _ => if check (fun _ => none) l.c l.k b l.p then ones else 0

theorem row_iff (l : Layer) (w b : Sq) :
    (attackedRow l b).testBit w.val = true ↔ check (board l w b) l.c l.k b l.p = true := by
  have one : ones.testBit w.val = true :=
    (Nat.testBit_two_pow_sub_one 64 w.val).trans (decide_eq_true w.isLt)
  have flag (v : Bool) : (if v then ones else 0).testBit w.val = true ↔ v = true := by
    cases v <;> simp [one]
  unfold attackedRow
  cases hk : l.k with
  | bishop => exact rays_iff _ (fun _ h => List.mem_append.mpr (.inr h)) l w b
  | rook => exact rays_iff _ (fun _ h => List.mem_append.mpr (.inl h)) l w b
  | queen => exact rays_iff _ (fun _ h => h) l w b
  | _ => simp only [check]; exact flag _

def home (c : Color) : Sq := if c == .white then 4 else 60

def allowed (l : Layer) : Nat :=
  if l.right then base l.p &&& liftBits false (2^(home l.c).val) else base l.p

def onMove (l : Layer) := diff (allowed l) (pack (attackedRow l))

/-- The third man cannot be a king, a back-rank pawn or an off-home castling rook. -/
def ok (l : Layer) : Bool :=
  l.k != .king && (l.k != .pawn || (1 ≤ rank l.p && rank l.p ≤ 6)) &&
  (!l.right || (l.k == .rook && flags l.c l.p != Low.noC))

theorem notKing {l : Layer} (h : ok l = true) : l.k ≠ .king := by
  simp only [ok, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1

theorem allowed_iff {l : Layer} (h : ok l = true) {w b : Sq} :
    Has (allowed l) w b ↔ Fits l w b ∧ (l.right = true → w = home l.c) := by
  unfold allowed
  cases hr : l.right <;> simp [hit_and,hit_lift,Nat.testBit_two_pow,base_iff (notKing h),
    Fin.ext_iff, eq_comm]

theorem on_iff {l : Layer} (h : ok l = true) {w b : Sq} :
    Has (onMove l) w b ↔ (Fits l w b ∧ (l.right = true → w = home l.c)) ∧
      check (board l w b) l.c l.k b l.p = false := by
  rw [onMove,hit_diff,allowed_iff h, hit_pack,row_iff,Bool.eq_false_iff]

end Chess.Few.Three
