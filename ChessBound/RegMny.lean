import ChessBound.RegTidy

/-!
# Counting boards

`Mny Q n`: there are at least `n` different boards with the property `Q`. A family is described
by the sets of possible contents of the squares; these sets are split step by step until only
one board is left.
-/

namespace Chess.Reg
open Chess.Low

def Mny (Q : Board → Prop) (n : Nat) : Prop :=
  ∃ g : Fin n → Board, (∀ i j, g i = g j → i = j) ∧ ∀ i, Q (g i)

theorem Mny.zero (Q : Board → Prop) : Mny Q 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem Mny.one {Q : Board → Prop} {b : Board} (h : Q b) : Mny Q 1 :=
  ⟨fun _ => b, fun i j _ => Subsingleton.elim i j, fun _ => h⟩

theorem Mny.mono {n k : Nat} {Q S : Board → Prop} (h : Mny Q n) (hk : k ≤ n)
    (hQ : ∀ b, Q b → S b) : Mny S k := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨fun i => g ⟨i, by omega⟩, fun i j e => ?_, fun i => hQ _ (h2 _)⟩
  have := h1 _ _ e
  simp only [Fin.mk.injEq] at this
  exact Fin.ext this

theorem Mny.add {n k : Nat} {Q R S : Board → Prop} (h : Mny Q n) (h' : Mny R k)
    (hd : ∀ b, Q b → R b → False) (hQ : ∀ b, Q b → S b) (hR : ∀ b, R b → S b) : Mny S (n + k) := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h1', h2'⟩ := h'
  refine ⟨fun i => if hi : i.val < n then g ⟨i, hi⟩ else g' ⟨i - n, by omega⟩, ?_, ?_⟩
  · intro i j e
    simp only at e
    split at e <;> split at e
    · have := h1 _ _ e; simp only [Fin.mk.injEq] at this; exact Fin.ext this
    · exact (hd _ (h2 _) (e ▸ h2' _)).elim
    · exact (hd _ (h2 _) (e ▸ h2' _)).elim
    · have := h1' _ _ e; simp only [Fin.mk.injEq] at this; exact Fin.ext (by omega)
  · intro i
    simp only; split
    · exact hQ _ (h2 _)
    · exact hR _ (h2' _)

/-- Families that belong to different values of a function. -/
theorem Mny.sum {ι : Type} (key : Board → ι) (n : ι → Nat) (Q : ι → Board → Prop) :
    ∀ l : List ι, l.Nodup → (∀ i, i ∈ l → Mny (Q i) (n i)) → (∀ i, i ∈ l → ∀ b, Q i b → key b = i) →
      Mny (fun b => ∃ i, i ∈ l ∧ Q i b) (l.map n).sum
  | [], _, _, _ => Mny.zero _
  | i :: l, hl, h, hk => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    refine Mny.add (h i (by simp)) (Mny.sum key n Q l hl.2 (fun j hj => h j (by simp [hj]))
      fun j hj => hk j (by simp [hj])) ?_ ?_ ?_
    · rintro b h1 ⟨j, hj, h2⟩
      have e1 := hk i (by simp) b h1
      have e2 := hk j (by simp [hj]) b h2
      rw [e1] at e2; subst e2; exact hl.1 hj
    · exact fun b hb => ⟨i, by simp, hb⟩
    · rintro b ⟨j, hj, hb⟩; exact ⟨j, by simp [hj], hb⟩

/-- `n` summands with the index from `0`. -/
def sumR (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k s => Nat.add s (f k)) n

theorem sumR_succ (n : Nat) (f : Nat → Nat) : sumR (n + 1) f = sumR n f + f n := rfl

theorem Mny.sumR (key : Board → Nat) (f : Nat → Nat) (Q : Nat → Board → Prop) :
    ∀ n, (∀ i, i < n → Mny (Q i) (f i)) → (∀ i, i < n → ∀ b, Q i b → key b = i) →
      Mny (fun b => ∃ i, i < n ∧ Q i b) (Reg.sumR n f)
  | 0, _, _ => Mny.zero _
  | n + 1, h, hk => by
    rw [sumR_succ]
    refine Mny.add (Mny.sumR key f Q n (fun i hi => h i (by omega)) fun i hi => hk i (by omega))
      (h n (by omega)) ?_ ?_ ?_
    · rintro b ⟨j, hj, h2⟩ h1
      have e1 := hk n (by omega) b h1
      have e2 := hk j (by omega) b h2
      omega
    · rintro b ⟨j, hj, hb⟩; exact ⟨j, by omega, hb⟩
    · exact fun b hb => ⟨n, by omega, hb⟩

/-- Binomial coefficients. -/
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

/-- The squares of `L` get the set `m`. -/
def pset (c : Abs) (L : List Sq) (m : Nat) : Abs := fun s => if L.contains s then m else c s

theorem pset_nil (c : Abs) (m : Nat) : pset c [] m = c := by funext s; simp [pset]

theorem pset_in {c : Abs} {L : List Sq} {m : Nat} {s : Sq} (h : s ∈ L) : pset c L m s = m := by
  simp [pset, h]
theorem pset_out {c : Abs} {L : List Sq} {m : Nat} {s : Sq} (h : s ∉ L) : pset c L m s = c s := by
  simp [pset, h]

/-- Smaller sets give a smaller family. -/
theorem Mem.le {c c' : Abs} {b : Board} (h : Mem c' b) (hs : ∀ s j, (c' s).testBit j = true →
    (c s).testBit j = true) : Mem c b := fun s => hs s _ (h s)

def SubM (m m' : Nat) : Prop := ∀ j, m.testBit j = true → m'.testBit j = true

theorem SubM.of {m m' : Nat} (h : m &&& m' = m) : SubM m m' := by
  intro j hj
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hj; exact hj.2

/-- `k` squares of the list get the set `m1`, the others the set `m2`. -/
theorem choose {m1 m2 : Nat} (hd : m1 &&& m2 = 0) (n : Nat) (Q : Board → Prop) : ∀ (L : List Sq) (k : Nat) (c : Abs),
    L.Nodup → (∀ s, s ∈ L → SubM m1 (c s) ∧ SubM m2 (c s)) →
    (∀ L1 L2, (L1 ++ L2).Perm L → L1.length = k →
      Mny (fun b => Mem (pset (pset c L1 m1) L2 m2) b ∧ Q b) n) →
    Mny (fun b => (Mem c b ∧ Q b) ∧ L.countP (fun s => m1.testBit (cod (b s))) = k ∧
      ∀ s, s ∈ L → (m1.testBit (cod (b s)) || m2.testBit (cod (b s))) = true) (ch L.length k * n)
  | [], 0, c, _, _, h => by
    have := h [] [] (by simp) rfl
    rw [pset_nil, pset_nil] at this
    exact this.mono (by simp [ch]) fun b hb => ⟨hb, rfl, by simp⟩
  | [], k + 1, c, _, _, _ => by
    have : ch ([] : List Sq).length (k + 1) * n = 0 := by simp [ch]
    rw [this]; exact Mny.zero _
  | a :: L, k, c, hl, hs, h => by
    rw [List.nodup_cons] at hl
    have ha := hs a (by simp)
    -- the first square gets `m2`
    have h2 : Mny (fun b => ((Mem c b ∧ Q b) ∧ L.countP (fun s => m1.testBit (cod (b s))) = k ∧
        ∀ s, s ∈ L → (m1.testBit (cod (b s)) || m2.testBit (cod (b s))) = true) ∧
        m2.testBit (cod (b a)) = true) (ch L.length k * n) := by
      refine (choose hd n Q L k (aset c a m2) hl.2 ?_ ?_).mono (Nat.le_refl _) ?_
      · intro s hsL
        have : s ≠ a := by rintro rfl; exact hl.1 hsL
        simp only [aset, this, ite_false]; exact hs s (by simp [hsL])
      · intro L1 L2 hp hk
        have h3 := h L1 (a :: L2) (List.perm_middle.trans (hp.cons a)) hk
        have e : pset (pset (aset c a m2) L1 m1) L2 m2 = pset (pset c L1 m1) (a :: L2) m2 := by
          funext s
          simp only [pset, aset, List.contains_cons]
          have hn : a ∉ L1 := fun h => hl.1 (hp.subset (by simp [h]))
          by_cases h4 : s = a
          · subst h4; simp [hn]
          · simp [h4]
        rw [e]; exact h3
      · rintro b ⟨⟨h4, hQ⟩, h5, h6⟩
        have hba : m2.testBit (cod (b a)) = true := by have := h4 a; simpa [aset] using this
        refine ⟨⟨⟨h4.le fun s j hj => ?_, hQ⟩, h5, h6⟩, hba⟩
        simp only [aset] at hj; split at hj
        · subst_vars; exact ha.2 j hj
        · exact hj
    have dis : ∀ j, m1.testBit j = true → m2.testBit j = true → False := by
      intro j h1 h2
      have := congrArg (fun n => n.testBit j) hd
      simp [Nat.testBit_and, h1, h2] at this
    cases k with
    | zero =>
      refine h2.mono (by simp [ch]) ?_
      rintro b ⟨⟨h3, h4, h5⟩, h6⟩
      have h7 : m1.testBit (cod (b a)) = false := by
        cases e : m1.testBit (cod (b a)) with
        | false => rfl
        | true => exact (dis _ e h6).elim
      refine ⟨h3, by simp [List.countP_cons, h4, h7], fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [h6]
      · exact h5 s hs
    | succ k =>
      have h1 : Mny (fun b => ((Mem c b ∧ Q b) ∧ L.countP (fun s => m1.testBit (cod (b s))) = k ∧
          ∀ s, s ∈ L → (m1.testBit (cod (b s)) || m2.testBit (cod (b s))) = true) ∧
          m1.testBit (cod (b a)) = true) (ch L.length k * n) := by
        refine (choose hd n Q L k (aset c a m1) hl.2 ?_ ?_).mono (Nat.le_refl _) ?_
        · intro s hsL
          have : s ≠ a := by rintro rfl; exact hl.1 hsL
          simp only [aset, this, ite_false]; exact hs s (by simp [hsL])
        · intro L1 L2 hp hk
          have h3 := h (a :: L1) L2 (hp.cons a) (by simp [hk])
          have e : pset (pset (aset c a m1) L1 m1) L2 m2 = pset (pset c (a :: L1) m1) L2 m2 := by
            funext s
            simp only [pset, aset, List.contains_cons]
            by_cases h4 : s = a
            · subst h4; simp
            · simp [h4]
          rw [e]; exact h3
        · rintro b ⟨⟨h4, hQ⟩, h5, h6⟩
          have hba : m1.testBit (cod (b a)) = true := by have := h4 a; simpa [aset] using this
          refine ⟨⟨⟨h4.le fun s j hj => ?_, hQ⟩, h5, h6⟩, hba⟩
          simp only [aset] at hj; split at hj
          · subst_vars; exact ha.1 j hj
          · exact hj
      have e : ch (a :: L).length (k + 1) * n = ch L.length k * n + ch L.length (k + 1) * n := by
        rw [List.length_cons, ch, Nat.add_mul]
      rw [e]
      refine Mny.add h1 h2 (fun b hb hb' => dis _ hb.2 hb'.2) ?_ ?_
      · rintro b ⟨⟨h3, h4, h5⟩, h6⟩
        refine ⟨h3, by simp [List.countP_cons, h4, h6], fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · simp [h6]
        · exact h5 s hs
      · rintro b ⟨⟨h3, h4, h5⟩, h6⟩
        have h7 : m1.testBit (cod (b a)) = false := by
          cases e : m1.testBit (cod (b a)) with
          | false => rfl
          | true => exact (dis _ e h6).elim
        refine ⟨h3, by simp [List.countP_cons, h4, h7], fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · simp [h6]
        · exact h5 s hs

/-- One board is left. -/
theorem Mny.single {c : Abs} (h : ∀ s, ∃ p : Option Piece, c s = 2 ^ cod p) : Mny (Mem c) 1 := by
  refine Mny.one (b := fun s => (h s).choose) fun s => ?_
  have := (h s).choose_spec
  rw [this]; simp [Nat.testBit_two_pow_self]

/-- Strings of queens, rooks and knights on `o` squares without and `x` squares with knights,
with at least `q` queens, `r` rooks, `n` knights and `t` queens and rooks together. -/
def fk (o x : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat)
    (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat)
      (fun q r n t => if q = 0 ∧ r = 0 ∧ n = 0 ∧ t = 0 then 1 else 0)
      (fun _ ih q r n t => ih (q - 1) r n (t - 1) + (ih q (r - 1) n (t - 1) + ih q r (n - 1) t)) x)
    (fun _ ih q r n t => ih (q - 1) r n (t - 1) + ih q (r - 1) n (t - 1)) o

theorem fk_zero (q r n t : Nat) : fk 0 0 q r n t = if q = 0 ∧ r = 0 ∧ n = 0 ∧ t = 0 then 1 else 0 := rfl
theorem fk_x (x q r n t : Nat) : fk 0 (x + 1) q r n t =
    fk 0 x (q - 1) r n (t - 1) + (fk 0 x q (r - 1) n (t - 1) + fk 0 x q r (n - 1) t) := rfl
theorem fk_o (o x q r n t : Nat) :
    fk (o + 1) x q r n t = fk o x (q - 1) r n (t - 1) + fk o x q (r - 1) n (t - 1) := rfl

/-- The set of a queen or rook, and of a queen, rook or knight. -/
def mO (c : Color) : Nat := 2 ^ pc c .queen + 2 ^ pc c .rook
def mX (c : Color) : Nat := 2 ^ pc c .queen + 2 ^ pc c .rook + 2 ^ pc c .knight

def cntK (b : Board) (p : Piece) (L : List Sq) : Nat := L.countP fun s => b s == some p

/-- The kinds of the men on the squares of a list are chosen. -/
theorem kinds (co : Color) (n0 : Nat) (Q : Board → Prop) : ∀ (Lo Lx : List Sq) (q r n t : Nat) (c : Abs),
    (Lo ++ Lx).Nodup → (∀ s, s ∈ Lo → c s = mO co) → (∀ s, s ∈ Lx → c s = mX co) →
    (∀ c' : Abs, (∀ s, s ∉ Lo ++ Lx → c' s = c s) → (∀ s, s ∈ Lo ++ Lx → ∃ p : Piece,
      c' s = 2 ^ cod (some p)) → Mny (fun b => Mem c' b ∧ Q b) n0) →
    Mny (fun b => (Mem c b ∧ Q b) ∧ q ≤ cntK b ⟨co, .queen⟩ (Lo ++ Lx) ∧ r ≤ cntK b ⟨co, .rook⟩ (Lo ++ Lx) ∧
      n ≤ cntK b ⟨co, .knight⟩ (Lo ++ Lx) ∧
      t ≤ cntK b ⟨co, .queen⟩ (Lo ++ Lx) + cntK b ⟨co, .rook⟩ (Lo ++ Lx)) (fk Lo.length Lx.length q r n t * n0) := by
  -- one square gets a kind
  have one : ∀ (k : Kind) (a : Sq) (L : List Sq) (c : Abs) (N : Nat) (q r n t : Nat),
      SubM (2 ^ pc co k) (c a) →
      Mny (fun b => (Mem (aset c a (2 ^ pc co k)) b ∧ Q b) ∧ q ≤ cntK b ⟨co, .queen⟩ L ∧
        r ≤ cntK b ⟨co, .rook⟩ L ∧ n ≤ cntK b ⟨co, .knight⟩ L ∧
        t ≤ cntK b ⟨co, .queen⟩ L + cntK b ⟨co, .rook⟩ L) N →
      Mny (fun b => ((Mem c b ∧ Q b) ∧ b a = some ⟨co, k⟩) ∧ q ≤ cntK b ⟨co, .queen⟩ L ∧
        r ≤ cntK b ⟨co, .rook⟩ L ∧ n ≤ cntK b ⟨co, .knight⟩ L ∧
        t ≤ cntK b ⟨co, .queen⟩ L + cntK b ⟨co, .rook⟩ L) N := by
    intro k a L c N q r n t hs h
    refine h.mono (Nat.le_refl _) ?_
    rintro b ⟨⟨h1, hQ⟩, h2⟩
    refine ⟨⟨⟨h1.le fun s j hj => ?_, hQ⟩, ?_⟩, h2⟩
    · simp only [aset] at hj; split at hj
      · subst_vars; exact hs j hj
      · exact hj
    · have h3 := h1 a
      simp only [aset, ite_true, Nat.testBit_two_pow, decide_eq_true_eq] at h3
      exact (cod_inj h3).symm
  intro Lo
  induction Lo with
  | nil =>
    intro Lx
    induction Lx with
    | nil =>
      intro q r n t c _ _ _ h
      simp only [List.length_nil, fk_zero]
      split
      · rename_i h1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
        rw [Nat.one_mul]
        exact (h c (fun _ _ => rfl) (by simp)).mono (Nat.le_refl _) fun b hb => ⟨hb, by simp, by simp, by simp, by simp⟩
      · rw [Nat.zero_mul]; exact Mny.zero _
    | cons a L ih =>
      intro q r n t c hl _ hX h
      simp only [List.nil_append, List.nodup_cons] at hl
      have ha := hX a (by simp)
      have step : ∀ (k : Kind), SubM (2 ^ pc co k) (mX co) → ∀ q r n t,
          Mny (fun b => ((Mem c b ∧ Q b) ∧ b a = some ⟨co, k⟩) ∧ q ≤ cntK b ⟨co, .queen⟩ L ∧
            r ≤ cntK b ⟨co, .rook⟩ L ∧ n ≤ cntK b ⟨co, .knight⟩ L ∧
        t ≤ cntK b ⟨co, .queen⟩ L + cntK b ⟨co, .rook⟩ L) (fk 0 L.length q r n t * n0) := by
        intro k hk q r n t
        refine one k a L c _ q r n t (by rw [ha]; exact hk) ?_
        refine ih q r n t (aset c a (2 ^ pc co k)) hl.2 (by simp) (fun s hs => ?_) fun c' h1 h2 => ?_
        · have : s ≠ a := by rintro rfl; exact hl.1 hs
          simp only [aset, this, ite_false]; exact hX s (by simp [hs])
        · refine h c' (fun s hs => ?_) fun s hs => ?_
          · simp only [List.nil_append, List.mem_cons, not_or] at hs
            rw [h1 s (by simpa using hs.2)]; simp [aset, hs.1]
          · rcases List.mem_cons.mp hs with rfl | hs
            · exact ⟨⟨co, k⟩, by rw [h1 s (by simpa using hl.1)]; simp [aset, pc]⟩
            · exact h2 s hs
      have sq := step .queen (by cases co <;> exact SubM.of (by decide)) (q - 1) r n (t - 1)
      have sr := step .rook (by cases co <;> exact SubM.of (by decide)) q (r - 1) n (t - 1)
      have sn := step .knight (by cases co <;> exact SubM.of (by decide)) q r (n - 1) t
      simp only [List.length_nil, List.length_cons, fk_x, Nat.add_mul, List.nil_append]
      refine Mny.add sq (Mny.add sr sn (S := fun b => (Mem c b ∧ Q b) ∧ (b a = some ⟨co, .rook⟩ ∨
        b a = some ⟨co, .knight⟩) ∧ q ≤ cntK b ⟨co, .queen⟩ (a :: L) ∧
        r ≤ cntK b ⟨co, .rook⟩ (a :: L) ∧ n ≤ cntK b ⟨co, .knight⟩ (a :: L) ∧
        t ≤ cntK b ⟨co, .queen⟩ (a :: L) + cntK b ⟨co, .rook⟩ (a :: L)) ?_ ?_ ?_) ?_ ?_ ?_
      · rintro b ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩; rw [h1] at h2; simp at h2
      · rintro b ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩
        refine ⟨h0, .inl h1, ?_, ?_, ?_, ?_⟩ <;> simp only [cntK, List.countP_cons, h1] at * <;> simp <;> omega
      · rintro b ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩
        refine ⟨h0, .inr h1, ?_, ?_, ?_, ?_⟩ <;> simp only [cntK, List.countP_cons, h1] at * <;> simp <;> omega
      · rintro b ⟨⟨-, h1⟩, -⟩ ⟨-, h2 | h2, -⟩ <;> rw [h1] at h2 <;> simp at h2
      · rintro b ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩
        refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> simp only [cntK, List.countP_cons, h1] at * <;> simp <;> omega
      · rintro b ⟨h0, -, h2⟩; exact ⟨h0, h2⟩
  | cons a L ih =>
    intro Lx q r n t c hl hO hX h
    simp only [List.cons_append, List.nodup_cons] at hl
    have ha := hO a (by simp)
    have step : ∀ (k : Kind), SubM (2 ^ pc co k) (mO co) → ∀ q r n t,
        Mny (fun b => ((Mem c b ∧ Q b) ∧ b a = some ⟨co, k⟩) ∧ q ≤ cntK b ⟨co, .queen⟩ (L ++ Lx) ∧
          r ≤ cntK b ⟨co, .rook⟩ (L ++ Lx) ∧ n ≤ cntK b ⟨co, .knight⟩ (L ++ Lx) ∧
          t ≤ cntK b ⟨co, .queen⟩ (L ++ Lx) + cntK b ⟨co, .rook⟩ (L ++ Lx))
          (fk L.length Lx.length q r n t * n0) := by
      intro k hk q r n t
      refine one k a (L ++ Lx) c _ q r n t (by rw [ha]; exact hk) ?_
      have hne : ∀ s, s ∈ L ++ Lx → s ≠ a := by rintro s hs rfl; exact hl.1 hs
      refine ih Lx q r n t (aset c a (2 ^ pc co k)) hl.2 (fun s hs => ?_) (fun s hs => ?_) fun c' h1 h2 => ?_
      · simp only [aset, hne s (by simp [hs]), ite_false]; exact hO s (by simp [hs])
      · simp only [aset, hne s (by simp [hs]), ite_false]; exact hX s hs
      · refine h c' (fun s hs => ?_) fun s hs => ?_
        · simp only [List.cons_append, List.mem_cons, not_or] at hs
          rw [h1 s hs.2]; simp [aset, hs.1]
        · rcases List.mem_cons.mp (by simpa using hs : s ∈ a :: (L ++ Lx)) with rfl | hs
          · exact ⟨⟨co, k⟩, by rw [h1 s hl.1]; simp [aset, pc]⟩
          · exact h2 s hs
    have sq := step .queen (by cases co <;> exact SubM.of (by decide)) (q - 1) r n (t - 1)
    have sr := step .rook (by cases co <;> exact SubM.of (by decide)) q (r - 1) n (t - 1)
    simp only [List.length_cons, fk_o, Nat.add_mul]
    refine Mny.add sq sr ?_ ?_ ?_
    · rintro b ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩; rw [h1] at h2; simp at h2
    · rintro b ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩
      refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> simp only [cntK, List.cons_append, List.countP_cons, List.countP_append, h1] at * <;> simp <;> omega
    · rintro b ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩
      refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> simp only [cntK, List.cons_append, List.countP_cons, List.countP_append, h1] at * <;> simp <;> omega

end Chess.Reg
