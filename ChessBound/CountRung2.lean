import ChessBound.CountRung1
import ChessBound.CountSafeCard
import ChessBound.CountLet3
/-!
# Second bound: king safety

Positions without castling rights and en passant target are counted with the king of the side
not to move unattacked. The other cases keep the bounds of `CountRung1`. All numerical facts
are checked by the kernel.
-/

namespace Chess.Count

set_option maxRecDepth 100000

/-- Contributions of the eight ranks for a black (white) king that is not to move. -/
def rankB : List Nat := [144307124368424037964262230477709427566947807901339615232,
  96555724916053482149743411477361104813164257968956776704,
  72884947307556638422479529466274147334183394676930922658,
  70128650774575476366902772416031892302027317543243596430,
  70431215087807528518292441893135107903249489238394141294,
  73813394590238082511259327960613645789535265808220070306,
  89153037626779467050895316611967961770542206164349676800,
  134044340034566728968053858095683636607688062966050062336]
def rankW : List Nat := [134044340034566728968053858095683636607688062966050062336,
  89153037626779467050895316611967961770542206164349676800,
  73813394590238082511259327960613645789535265808220070306,
  70431215087807528518292441893135107903249489238394141294,
  70128650774575476366902772416031892302027317543243596430,
  72884947307556638422479529466274147334183394676930922658,
  96555724916053482149743411477361104813164257968956776704,
  144307124368424037964262230477709427566947807901339615232]

def ranks : Color → List Nat
  | .black => rankB
  | .white => rankW

theorem rank_all (c : Color) : ∀ r < 8, rankOK c r (ccOf ccT c) ((ranks c).getD r 0) = true := by
  intro r hr
  cases c
  · match r, hr with
    | 0, _ => exact rank0_white
    | 1, _ => exact rank1_white
    | 2, _ => exact rank2_white
    | 3, _ => exact rank3_white
    | 4, _ => exact rank4_white
    | 5, _ => exact rank5_white
    | 6, _ => exact rank6_white
    | 7, _ => exact rank7_white
  · match r, hr with
    | 0, _ => exact rank0_black
    | 1, _ => exact rank1_black
    | 2, _ => exact rank2_black
    | 3, _ => exact rank3_black
    | 4, _ => exact rank4_black
    | 5, _ => exact rank5_black
    | 6, _ => exact rank6_black
    | 7, _ => exact rank7_black

theorem let_all : ∀ K < 31, chkK matTab K (ccT.getD K []) = true := by
  intro K hK
  match K, hK with
  | 0, _ => exact let0
  | 1, _ => exact let1
  | 2, _ => exact let2
  | 3, _ => exact let3
  | 4, _ => exact let4
  | 5, _ => exact let5
  | 6, _ => exact let6
  | 7, _ => exact let7
  | 8, _ => exact let8
  | 9, _ => exact let9
  | 10, _ => exact let10
  | 11, _ => exact let11
  | 12, _ => exact let12
  | 13, _ => exact let13
  | 14, _ => exact let14
  | 15, _ => exact let15
  | 16, _ => exact let16
  | 17, _ => exact let17
  | 18, _ => exact let18
  | 19, _ => exact let19
  | 20, _ => exact let20
  | 21, _ => exact let21
  | 22, _ => exact let22
  | 23, _ => exact let23
  | 24, _ => exact let24
  | 25, _ => exact let25
  | 26, _ => exact let26
  | 27, _ => exact let27
  | 28, _ => exact let28
  | 29, _ => exact let29
  | 30, _ => exact let30
  | n + 31, h => exact absurd h (by omega)

/-- Bound for the boards with the king of a given color unattacked. -/
def safeN : Nat := 683320135709438038203997064919146327235773971

theorem safe_total (c : Color) :
    CardLE (fun b : Board => BoardInv b ∧ kingSafe b c = true) safeN := by
  refine (safe_card c (ccOf ccT c) (letterBound_of_chk matTab_ok (by decide +kernel) ccT let_all c)).mono
    (fun _ h => h) ?_
  refine Nat.le_trans (Nat.div_le_div_right (geo_total c (ccOf ccT c) (ranks c)
    (ccOf_zero (by decide +kernel) c) (rank_all c))) ?_
  cases c <;> decide +kernel

/-- Data of a position without castling rights and without en passant target. -/
def plainPar : Par := (none, 0, 0, 1, 1)

theorem S_cases' (g : Par → Nat) : S cases (fun k => g k.par) = S classes (fun x => x.1 * g x.2) := by
  rw [← S_map, S_perm classes_perm, S_flatMap]
  apply S_congr; intro x _
  rw [S_congr (l := List.replicate x.1 x.2) (g := fun _ => g x.2), S_const, List.length_replicate]
  intro y hy; rw [List.eq_of_mem_replicate hy]

theorem plain_case (k : Case) (hk : k ∈ cases) (h : k.par = plainPar) :
    k.cas = ⟨false, false, false, false⟩ ∧ k.ep = none := by
  have h1 : cases.all (fun k => !(decide (k.par = plainPar)) ||
      (decide (k.cas = ⟨false, false, false, false⟩) && k.ep.isNone)) = true := by decide +kernel
  have := List.all_eq_true.1 h1 k hk
  simp only [h, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at this
  exact this

/-- Plain positions with side `t` to move. -/
def PlainSafe (t : Color) (p : Position) : Prop :=
  p.turn = t ∧ p.castling = ⟨false, false, false, false⟩ ∧ p.ep = none ∧
    BoardInv p.board ∧ kingSafe p.board t.opp = true

theorem plain_card (t : Color) : CardLE (PlainSafe t) safeN := by
  obtain ⟨f, h1, h2⟩ := safe_total t.opp
  refine ⟨fun p => f p.board, fun p hp => h1 _ hp.2.2.2, fun p q hp hq hpq => ?_⟩
  have := h2 _ _ hp.2.2.2 hq.2.2.2 hpq
  obtain ⟨b, tu, r, e⟩ := p
  obtain ⟨b', tu', r', e'⟩ := q
  obtain ⟨p1, p2, p3, _⟩ := hp
  obtain ⟨q1, q2, q3, _⟩ := hq
  simp only at p1 p2 p3 q1 q2 q3 this
  subst p1 p2 p3 q1 q2 q3 this
  rfl

/-- Positions with a castling right or an en passant target. -/
def specialN : Nat := 94228700563352983368898158268798106336476820

theorem special_sum : S (cases.filter fun k => decide (k.par ≠ plainPar)) (fun k => parN k.par) =
    specialN := by
  rw [S_filter]
  have e : (fun k : Case => if decide (k.par ≠ plainPar) = true then parN k.par else 0) =
      fun k => (fun x => if x = plainPar then 0 else parN x) k.par := by
    funext k; by_cases h : k.par = plainPar <;> simp [h]
  rw [e, S_cases' (fun x => if x = plainPar then 0 else parN x)]
  have h0 : ∀ l : List (Nat × Par), l.all (fun x => decide (x.2 ≠ plainPar)) = true →
      S l (fun x => x.1 * if x.2 = plainPar then 0 else parN x.2) = S l fun x => x.1 * parN x.2 := by
    intro l hl
    apply S_congr; intro x hx
    have := List.all_eq_true.1 hl x hx
    rw [ite_eq_right (of_decide_eq_true this)]
  simp only [classes, classesOf, S_append]
  rw [h0 _ (by decide +kernel : (rowOf (2, none) (2, 2)).all _ = true),
    h0 _ (by decide +kernel : (rowOf (2, none) (1, 3)).all _ = true),
    h0 _ (by decide +kernel : (rowOf (14, some .white) (1, 0)).all _ = true),
    h0 _ (by decide +kernel : (rowOf (14, some .white) (2, 2)).all _ = true),
    h0 _ (by decide +kernel : (rowOf (14, some .white) (1, 3)).all _ = true),
    h0 _ (by decide +kernel : (rowOf (14, some .black) (1, 0)).all _ = true),
    h0 _ (by decide +kernel : (rowOf (14, some .black) (2, 2)).all _ = true),
    h0 _ (by decide +kernel : (rowOf (14, some .black) (1, 3)).all _ = true),
    cas1, cas2, epW0, epW1, epW2, epB0, epB1, epB2,
    show rowOf (2, none) (1, 0) = (2, plainPar) :: (rowOf (2, none) (1, 0)).tail from rfl,
    S_cons, h0 _ (by decide +kernel : ((rowOf (2, none) (1, 0)).tail).all _ = true), cas0,
    ite_eq_left rfl]
  decide +kernel

/-- The second bound. -/
def N2 : Nat := 1460868971982229059776892288107090760808024762

theorem inv_card2 : CardLE Inv N2 := by
  have h1 := CardLE.exists_mem (cases.filter fun k => decide (k.par ≠ plainPar))
    (fun k => parN k.par) (fun k hk => case_card' k (List.mem_filter.1 hk).1)
  rw [special_sum] at h1
  refine ((h1.or (plain_card .white)).or (plain_card .black)).mono ?_ (by decide +kernel)
  intro p hp
  obtain ⟨k, hk, hh⟩ := inv_case hp
  by_cases h : k.par = plainPar
  · obtain ⟨h2, h3⟩ := plain_case k hk h
    have hP : PlainSafe p.turn p := by
      refine ⟨rfl, hh.2.1.trans h2, ?_, hp.board, hp.safe⟩
      rw [hh.2.2.1]; unfold Case.epSq; rw [h3]; rfl
    cases ht : p.turn with
    | white => left; right; rw [ht] at hP; exact hP
    | black => right; rw [ht] at hP; exact hP
  · left; left
    exact ⟨k, List.mem_filter.2 ⟨hk, decide_eq_true h⟩, hh⟩

end Chess.Count
