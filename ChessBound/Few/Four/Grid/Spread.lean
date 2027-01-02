import ChessBound.Few.Four.Grid.MaskSpec

/-! One king step, as eight shifts combined in two stages. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {w b : Sq} {m : Nat}

theorem edges : cA = liftBits false 0xfefefefefefefefe ∧ cH = liftBits false 0x7f7f7f7f7f7f7f7f ∧
    r1 = liftBits false 0xffffffffffffff00 ∧ r8 = liftBits false 0x00ffffffffffffff ∧
    rA = liftBits true 0xfefefefefefefefe ∧ rH = liftBits true 0x7f7f7f7f7f7f7f7f ∧
    q1 = liftBits true 0xffffffffffffff00 ∧ q8 = liftBits true 0x00ffffffffffffff := by
  decide +kernel

theorem edge_bits : ∀ s : Sq,
    ((0xfefefefefefefefe : Nat).testBit s.val = true ↔ 1 ≤ s.val % 8) ∧
    ((0x7f7f7f7f7f7f7f7f : Nat).testBit s.val = true ↔ s.val % 8 ≤ 6) ∧
    ((0xffffffffffffff00 : Nat).testBit s.val = true ↔ 8 ≤ s.val) ∧
    ((0x00ffffffffffffff : Nat).testBit s.val = true ↔ s.val < 56) := by decide +kernel

theorem step_cases : ∀ z s : Sq, step z s = true ↔
    (1 ≤ s.val % 8 ∧ z.val + 1 = s.val) ∨ (s.val % 8 ≤ 6 ∧ z.val = s.val + 1) ∨
    (8 ≤ s.val ∧ (z.val + 8 = s.val ∨ (1 ≤ s.val % 8 ∧ z.val + 9 = s.val) ∨
      (s.val % 8 ≤ 6 ∧ z.val + 7 = s.val))) ∨
    (s.val < 56 ∧ (z.val = s.val + 8 ∨ (1 ≤ s.val % 8 ∧ z.val = s.val + 7) ∨
      (s.val % 8 ≤ 6 ∧ z.val = s.val + 9))) := by decide +kernel

theorem has_edge {t : Bool} {e : Nat} :
    (liftBits t e).testBit (64*b.val+w.val) = e.testBit (at' t b w).val := by
  rw [Bool.eq_iff_iff]
  exact hit_lift (w := w) (b := b)

/-- The two halves of a step along one coordinate with stride d. -/
noncomputable def half (d m eA eH e1 e8 : Nat) : Nat :=
  force (Nat.lor (Nat.land (Nat.shiftLeft m d) eA) (Nat.land (Nat.shiftRight m d) eH)) fun s =>
  force (Nat.lor m s) fun y =>
  Nat.lor s (Nat.lor (Nat.land (Nat.shiftLeft y (8*d)) e1) (Nat.land (Nat.shiftRight y (8*d)) e8))

theorem half_bits {d m eA eH e1 e8 i : Nat} : (half d m eA eH e1 e8).testBit i = true ↔
    (let s := fun i => (d ≤ i ∧ m.testBit (i-d) = true ∧ eA.testBit i = true) ∨
        (m.testBit (d+i) = true ∧ eH.testBit i = true)
     s i ∨ (8*d ≤ i ∧ (m.testBit (i-8*d) = true ∨ s (i-8*d)) ∧ e1.testBit i = true) ∨
      ((m.testBit (8*d+i) = true ∨ s (8*d+i)) ∧ e8.testBit i = true)) := by
  rw [half,force_eq,force_eq]
  change ((m <<< d &&& eA ||| m >>> d &&& eH) ||| ((m ||| (m <<< d &&& eA ||| m >>> d &&& eH)) <<< (8*d) &&& e1 |||
    (m ||| (m <<< d &&& eA ||| m >>> d &&& eH)) >>> (8*d) &&& e8)).testBit i = true ↔ _
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le,and_assoc]

theorem half_step {d m eA eH e1 e8 a : Nat} (hd : d = 1 ∨ d = 64)
    (E : ∀ s : Sq, (eA.testBit (a+d*s.val) = true ↔ 1 ≤ s.val % 8) ∧
      (eH.testBit (a+d*s.val) = true ↔ s.val % 8 ≤ 6) ∧
      (e1.testBit (a+d*s.val) = true ↔ 8 ≤ s.val) ∧
      (e8.testBit (a+d*s.val) = true ↔ s.val < 56)) (v : Sq) :
    (half d m eA eH e1 e8).testBit (a+d*v.val) = true ↔
      ∃ z, step z v = true ∧ m.testBit (a+d*z.val) = true := by
  have hv := v.isLt
  have bit (i : Nat) (h : m.testBit i = true) (j : Nat) (e : i = j) : m.testBit j = true := e ▸ h
  have up (h : v.val < 56) := E ⟨v.val+8,by omega⟩
  have down (h : 8 ≤ v.val) := E ⟨v.val-8,by omega⟩
  have iu (h : v.val < 56) : 8*d+(a+d*v.val) = a+d*(v.val+8) := by rcases hd with rfl|rfl <;> omega
  have idn (h : 8 ≤ v.val) : a+d*v.val-8*d = a+d*(v.val-8) := by rcases hd with rfl|rfl <;> omega
  have i9 (h : 9 ≤ v.val) : a+d*v.val-8*d-d = a+d*(v.val-9) := by rcases hd with rfl|rfl <;> omega
  have i7 (h : 8 ≤ v.val) : d+(a+d*v.val-8*d) = a+d*(v.val-7) := by rcases hd with rfl|rfl <;> omega
  have j7 : 8*d+(a+d*v.val)-d = a+d*(v.val+7) := by rcases hd with rfl|rfl <;> omega
  have j9 : d+(8*d+(a+d*v.val)) = a+d*(v.val+9) := by rcases hd with rfl|rfl <;> omega
  rw [half_bits]
  simp only []
  rw [(E v).1,(E v).2.1,(E v).2.2.1,(E v).2.2.2]
  constructor
  · have go (n : Nat) (hn : n < 64) (st : step ⟨n,hn⟩ v = true) {i : Nat} (h : m.testBit i = true)
        (e : i = a+d*n) : ∃ z, step z v = true ∧ m.testBit (a+d*z.val) = true :=
      ⟨⟨n,hn⟩,st,e ▸ h⟩
    intro h
    rcases h with (⟨_,h,g⟩|⟨h,g⟩)|⟨_,h|⟨_,h,g⟩|⟨h,g⟩,g1⟩|⟨h|⟨_,h,g⟩|⟨h,g⟩,g1⟩
    · exact go (v.val-1) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h (by rcases hd with rfl|rfl <;> omega)
    · exact go (v.val+1) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h (by rcases hd with rfl|rfl <;> omega)
    · exact go (v.val-8) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h (by rcases hd with rfl|rfl <;> omega)
    · rw [idn g1] at g; have g := (down g1).1.mp g; simp only at g
      exact go (v.val-9) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h (i9 (by omega))
    · rw [idn g1] at g; have g := (down g1).2.1.mp g; simp only at g
      exact go (v.val-7) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h (i7 g1)
    · exact go (v.val+8) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h (by rcases hd with rfl|rfl <;> omega)
    · rw [iu g1] at g; have g := (up g1).1.mp g; simp only at g
      exact go (v.val+7) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h j7
    · rw [iu g1] at g; have g := (up g1).2.1.mp g; simp only at g
      exact go (v.val+9) (by omega) ((step_cases _ _).mpr (by dsimp only; omega)) h j9
  · rintro ⟨z,st,h⟩
    have a1 (g : 8 ≤ v.val) (x : 1 ≤ v.val % 8) : eA.testBit (a+d*v.val-8*d) = true := by
      rw [idn g]; exact (down g).1.mpr (by simp only; omega)
    have a2 (g : 8 ≤ v.val) (x : v.val % 8 ≤ 6) : eH.testBit (a+d*v.val-8*d) = true := by
      rw [idn g]; exact (down g).2.1.mpr (by simp only; omega)
    have a3 (g : v.val < 56) (x : 1 ≤ v.val % 8) : eA.testBit (8*d+(a+d*v.val)) = true := by
      rw [iu g]; exact (up g).1.mpr (by simp only; omega)
    have a4 (g : v.val < 56) (x : v.val % 8 ≤ 6) : eH.testBit (8*d+(a+d*v.val)) = true := by
      rw [iu g]; exact (up g).2.1.mpr (by simp only; omega)
    have B (i : Nat) (e : a+d*z.val = i) : m.testBit i = true := bit _ h _ e
    rcases (step_cases z v).mp st with ⟨x,e⟩|⟨x,e⟩|⟨x,e|⟨y,e⟩|⟨y,e⟩⟩|⟨x,e|⟨y,e⟩|⟨y,e⟩⟩
    · exact .inl (.inl ⟨by rcases hd with rfl|rfl <;> omega,B _ (by rcases hd with rfl|rfl <;> omega),x⟩)
    · exact .inl (.inr ⟨B _ (by rcases hd with rfl|rfl <;> omega),x⟩)
    · exact .inr (.inl ⟨by rcases hd with rfl|rfl <;> omega,.inl (B _ (by rcases hd with rfl|rfl <;> omega)),x⟩)
    · exact .inr (.inl ⟨by rcases hd with rfl|rfl <;> omega,.inr (.inl ⟨by rcases hd with rfl|rfl <;> omega,
        B _ (by rcases hd with rfl|rfl <;> omega),a1 x y⟩),x⟩)
    · exact .inr (.inl ⟨by rcases hd with rfl|rfl <;> omega,.inr (.inr
        ⟨B _ (by rcases hd with rfl|rfl <;> omega),a2 x y⟩),x⟩)
    · exact .inr (.inr ⟨.inl (B _ (by rcases hd with rfl|rfl <;> omega)),x⟩)
    · exact .inr (.inr ⟨.inr (.inl ⟨by rcases hd with rfl|rfl <;> omega,
        B _ (by rcases hd with rfl|rfl <;> omega),a3 x y⟩),x⟩)
    · exact .inr (.inr ⟨.inr (.inr ⟨B _ (by rcases hd with rfl|rfl <;> omega),a4 x y⟩),x⟩)

theorem has_spreadW : Has (spreadW m) w b ↔ ∃ z, step z w = true ∧ Has m z b := by
  have e : spreadW m = half 1 m cA cH r1 r8 := rfl
  obtain ⟨eA,eH,e1,e8,-⟩ := edges
  have i (s : Sq) : ix s b = 64*b.val+1*s.val := by simp [ix]
  simp only [Has,e,i]
  apply half_step (.inl rfl)
  intro s
  rw [Nat.one_mul,eA,eH,e1,e8]; simp only [has_edge]; exact edge_bits s

theorem has_spreadB : Has (spreadB m) w b ↔ ∃ z, step z b = true ∧ Has m w z := by
  have e : spreadB m = half 64 m rA rH q1 q8 := rfl
  obtain ⟨-,-,-,-,eA,eH,e1,e8⟩ := edges
  have i (s : Sq) : ix w s = w.val+64*s.val := by simp [ix,Nat.add_comm]
  simp only [Has,e,i]
  apply half_step (.inr rfl)
  intro s
  rw [Nat.add_comm w.val,eA,eH,e1,e8]; simp only [has_edge]; exact edge_bits s

/-- A step of the king with the given colour. -/
noncomputable def spread' (t : Bool) (m : Nat) : Nat := cond t (spreadW m) (spreadB m)

theorem has_spread {t : Bool} : Has (spread' t m) w b ↔ ∃ z, step z (at' t w b) = true ∧
    Has m (if t then z else w) (if t then b else z) := by
  cases t
  · exact has_spreadB
  · exact has_spreadW

end Chess.Few.Four.Grid
