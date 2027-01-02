import ChessBound.WalEnd
import ChessBound.RegSum
import ChessBound.RegMono

/-!
# Sums over families with and without pawns
-/

namespace Chess.RegW
open Chess.Low Chess.Reg

/-- The squares of the pawns. -/
def pwL (b : Board) (c : Color) : List Sq := allSq.filter fun s => ccod (b s) s == pc c .pawn

/-- Kings, the number of white men other than king and pawns, and the pawns. -/
def Tag2 (wk bk : Sq) (n : Nat) (lw lb : List Sq) (b : Board) : Prop :=
  Tag wk bk n b ∧ pwL b .white = lw ∧ pwL b .black = lb

theorem pwL_of {A : Abs} {b : Board} (h : Mem A b) (hA : pch A = true) :
    pwL b .white = allSq.filter (fun s => A s == 2) ∧ pwL b .black = allSq.filter fun s => A s == 128 := by
  constructor <;> apply List.filter_congr <;> intro s _
  · have := (pawn_ccod h hA s).1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact this
  · have := (pawn_ccod h hA s).2
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact this

structure Ent2 where
  wk : Sq
  bk : Sq
  nw : Nat
  lw : List Sq
  lb : List Sq
  n : Nat

def Ent2.key (x : Ent2) : Nat × List Sq × List Sq := (x.wk.val + 64 * x.bk.val + 4096 * x.nw, x.lw, x.lb)

/-- What is proved about one family. -/
def Ent2.Ok (x : Ent2) : Prop := Mny (fun b => RP Reachable b ∧ Tag2 x.wk x.bk x.nw x.lw x.lb b) x.n

theorem pos2 {x : Ent2} (h : x.Ok) :
    Many (x.n + x.n) fun p => Reachable p ∧ Tag2 x.wk x.bk x.nw x.lw x.lb p.board := by
  obtain ⟨g, h1, h2⟩ := h
  have one : ∀ t : Color, Many x.n fun p => (Reachable p ∧ Tag2 x.wk x.bk x.nw x.lw x.lb p.board) ∧ p.turn = t := fun t =>
    ⟨fun i => ⟨g i, t, noC, none⟩, fun i j e => h1 i j (congrArg Position.board e),
      fun i => ⟨⟨(h2 i).1 t, (h2 i).2⟩, rfl⟩⟩
  exact Many.add (one .white) (one .black)
    (fun p h h' => by have := h.2.symm.trans h'.2; cases this) (fun _ h => h.1) (fun _ h => h.1)

/-- The sum over different families. -/
theorem sum_fam2 : ∀ (L : List Ent2), (L.map Ent2.key).Nodup → (∀ x, x ∈ L → x.Ok) →
    Many ((L.map fun x => x.n + x.n).sum) fun p => Reachable p ∧ ∃ x, x ∈ L ∧ Tag2 x.wk x.bk x.nw x.lw x.lb p.board
  | [], _, _ => Many.zero _
  | x :: L, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons]
    refine Many.add (pos2 (h x (by simp))) (sum_fam2 L hn.2 fun y hy => h y (by simp [hy])) ?_ ?_ ?_
    · rintro p ⟨-, h1⟩ ⟨-, y, hy, h2⟩
      apply hn.1
      refine List.mem_map.mpr ⟨y, hy, ?_⟩
      have a1 := (h1.1.1 _).mp ((h2.1.1 _).mpr rfl)
      have a2 := (h1.1.2.1 _).mp ((h2.1.2.1 _).mpr rfl)
      have a3 := h1.1.2.2.symm.trans h2.1.2.2
      rw [Ent2.key, Ent2.key, a1, a2, a3, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2]
    · rintro p ⟨h0, h1⟩; exact ⟨h0, x, by simp, h1⟩
    · rintro p ⟨h0, y, hy, h1⟩; exact ⟨h0, y, by simp [hy], h1⟩

theorem ent2_cons {x : Ent2} {L : List Ent2} (h : x.Ok) (h' : ∀ y, y ∈ L → y.Ok) : ∀ y, y ∈ x :: L → y.Ok := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact h' y hy

/-- A sum of parts: two lists of families. -/
theorem ent2_append {L L' : List Ent2} (h : ∀ y, y ∈ L → y.Ok) (h' : ∀ y, y ∈ L' → y.Ok) : ∀ y, y ∈ L ++ L' → y.Ok :=
  fun y hy => (List.mem_append.mp hy).elim (h y) (h' y)

variable {c m : Nat}

/-- A family without pawns. -/
theorem fin0 {C : Cls} {o1 o2 : Nat} (hF : C.Ok c m o1 o2) {t : Tabs} (S : Reg.Setting C.f.G c m)
    (hf : C.f.Ok t) {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opg Reachable C.f c ps codes T0 b0 N0 N9 i j) (hA : Asg C.pm ps codes)
    (hp : pch C.f.G.A0 = true) (hw : allSq.filter (fun s => C.f.G.A0 s == 2) = [])
    (hb : allSq.filter (fun s => C.f.G.A0 s == 128) = []) {n : Nat} (h : Mny C.In n) :
    Ent2.Ok ⟨C.f.wk, C.f.bk, C.pm.NW, [], [], n⟩ :=
  Mny.mono h (Nat.le_refl _) fun b hb' => ⟨C.reach hF S QC.reachable hf O hA hb', C.tag hF hf hb',
    by have := pwL_of hb'.1 hp; exact ⟨this.1.trans hw, this.2.trans hb⟩⟩

/-- A family with pawns. -/
theorem fin1 {C : Cls} {o1 o2 : Nat} (hF : COk C c m o1 o2) {t : Tabs} (S : Setting C.f.G c m)
    (hf : FOk C.f t) {ps : List Pro} {codes : List Nat} {T0 : Tm} {b0 : Board} {N0 N9 : Nat} {i j : Bool}
    (O : Opn Reachable C.f c ps codes T0 b0 N0 N9 i j) (hA : Asg C.pm ps codes) {lw lb : List Sq}
    (hw : allSq.filter (fun s => C.f.G.A0 s == 2) = lw)
    (hb : allSq.filter (fun s => C.f.G.A0 s == 128) = lb) {n : Nat} (h : Mny C.In n) :
    Ent2.Ok ⟨C.f.wk, C.f.bk, C.pm.NW, lw, lb, n⟩ :=
  Mny.mono h (Nat.le_refl _) fun b hb' => ⟨reach hF S QC.reachable hf O hA hb', tag hF hf hb',
    by have := pwL_of hb'.1 hF.pch; exact ⟨this.1.trans hw, this.2.trans hb⟩⟩

end Chess.RegW
