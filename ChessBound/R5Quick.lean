import ChessBound.R5Eval
/-!
# The entry of a pawn state in a form that the kernel unfolds quickly
-/

namespace Chess.R5

open Count

noncomputable section

@[reducible] def getQ (n : Nat) : P Nat n → Nat → Nat :=
  @Nat.rec (fun n => P Nat n → Nat → Nat) (fun a _ => a)
    (fun _ ih p i => @Bool.rec (fun _ => Nat) (ih p.2 (Nat.div i 2)) (ih p.1 (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0)) n

theorem getQ_eq {n : Nat} (V : P Nat n) (i : Nat) : getQ n V i = V.get i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show @Bool.rec (fun _ => Nat) (getQ n V.2 (Nat.div i 2)) (getQ n V.1 (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0) = _
    rw [ih, ih]
    show _ = match Nat.beq (Nat.mod i 2) 0 with
      | true => P.get V.1 (Nat.div i 2)
      | false => P.get V.2 (Nat.div i 2)
    cases Nat.beq (Nat.mod i 2) 0 <;> rfl

@[reducible] def tmQ (n : Nat) (V : P Nat n) (y : Nat × Nat) : Nat :=
  @Prod.rec Nat Nat (fun _ => Nat) (fun m t =>
    @Bool.rec (fun _ => Nat) (Nat.mul m (getQ n V t)) (getQ n V t) (Nat.beq m 1)) y

theorem tmQ_eq {n : Nat} (V : P Nat n) (y : Nat × Nat) : tmQ n V y = tm V y := by
  obtain ⟨m, t⟩ := y
  show @Bool.rec (fun _ => Nat) (Nat.mul m (getQ n V t)) (getQ n V t) (Nat.beq m 1) = _
  unfold tm
  rw [getQ_eq]
  by_cases h : m = 1
  · subst h; rfl
  · rw [ite_eq_right h, show Nat.beq m 1 = false from Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)]

@[reducible] def foQ (n : Nat) (V : P Nat n) (l : List (Nat × Nat)) : Nat → Nat :=
  @List.rec (Nat × Nat) (fun _ => Nat → Nat) (fun a => a) (fun y _ ih a => ih (Nat.add a (tmQ n V y))) l

@[reducible] def smQ (n : Nat) (V : P Nat n) (l : List (Nat × Nat)) : Nat :=
  @List.rec (Nat × Nat) (fun _ => Nat) 0 (fun y l _ => foQ n V l (tmQ n V y)) l

theorem foQ_eq {n : Nat} (V : P Nat n) (l : List (Nat × Nat)) (a : Nat) :
    foQ n V l a = l.foldl (fun s y => Nat.add s (tm V y)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons y l ih => rw [List.foldl_cons, ← ih, ← tmQ_eq]

theorem smQ_eq {n : Nat} (V : P Nat n) (l : List (Nat × Nat)) : smQ n V l = sm V l := by
  cases l with
  | nil => rfl
  | cons y l =>
    show foQ n V l (tmQ n V y) = l.foldl (fun s y => Nat.add s (tm V y)) (tm V y)
    rw [foQ_eq, tmQ_eq]

/-- Entry `k` of a list of lists. -/
@[reducible] def ntQ (α : Type) (l : List (List α)) : Nat → List α :=
  @List.rec (List α) (fun _ => Nat → List α) (fun _ => [])
    (fun x _ ih k => @Nat.rec (fun _ => List α) x (fun k _ => ih k) k) l

theorem ntQ_eq {α : Type} (l : List (List α)) (k : Nat) : ntQ α l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => cases k with
    | zero => rfl
    | succ k => rw [List.getD_cons_succ, ← ih]

/-- The arguments for one row, as a list. -/
def argsQ (sp : Bool) (J u n : Nat) (V : P Nat n) (R : Row) : List Nat :=
  smQ n V (ntQ _ R.N 0) :: smQ n V (ntQ _ R.N 1) :: smQ n V (ntQ _ R.N 2) :: smQ n V (ntQ _ R.N 3) ::
  smQ n V (ntQ _ R.N 4) :: smQ n V (ntQ _ R.N 5) :: smQ n V (ntQ _ R.N 6) ::
    if sp then (List.range (J + 1)).flatMap fun j => (List.range (u + 1)).map fun t =>
      smQ n V (ntQ _ (ntQ _ R.X j) t) else []

theorem argsQ_eq (sp : Bool) (J u : Nat) {n : Nat} (V : P Nat n) (R : Row) : argsQ sp J u n V R = args sp J u V R := by
  unfold argsQ args
  have h : ∀ l k, smQ n V (ntQ _ l k) = sm V (l.getD k []) := fun l k => by rw [ntQ_eq, smQ_eq]
  have h' : ∀ l j t, smQ n V (ntQ _ (ntQ _ l j) t) = sm V ((l.getD j []).getD t []) := fun l j t => by
    rw [ntQ_eq, ntQ_eq, smQ_eq]
  rw [h, h, h, h, h, h, h]
  simp only [h']
  rfl

def leafQ (a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u n : Nat) (V : P Nat n) (R : Row) : Nat :=
  rnd s (repT R.r) (app a F (argsQ sp J u n V R))

theorem leafQ_eq (a : Nat) (F : Cur a) (s : Nat) (sp : Bool) (J u n : Nat) (V : P Nat n) :
    leafQ a F s sp J u n V = leafF a F s sp J u V := by
  funext R; unfold leafQ leafF; rw [argsQ_eq]

theorem P.map_Q {a : Nat} {F : Cur a} {s : Nat} {sp : Bool} {J u n k : Nat} {V : P Nat n} {R : P Row k} {x : P Nat k}
    (h : x = P.map (leafQ a F s sp J u n V) R) : x = P.map (leafF a F s sp J u V) R := by
  rw [h, leafQ_eq]

/-! ## The check of the targets -/

@[reducible] def anQ (x y : Bool) : Bool := @Bool.rec (fun _ => Bool) false y x
theorem anQ_eq (x y : Bool) : anQ x y = (x && y) := by cases x <;> rfl

@[reducible] def lkQ (T : Tab) (π : PS) : Nat :=
  Nat.mod (Nat.shiftRight (getQ 6 T π.q) (Nat.mul 13 (Nat.add π.a (Nat.mul 9 (Nat.add π.b (Nat.mul 9 π.f)))))) 8192
theorem lkQ_eq (T : Tab) (π : PS) : lkQ T π = look T π := by unfold lkQ look; rw [getQ_eq]

@[reducible] def chkLQ (d : Nat) (T : Tab) (π : PS) (gs : List (Nat × Gp)) : List (Nat × Nat) → Bool :=
  @List.rec (Nat × Gp) (fun _ => List (Nat × Nat) → Bool)
    (fun N => @List.rec (Nat × Nat) (fun _ => Bool) true (fun _ _ _ => false) N)
    (fun y _ ih N => @Bool.rec (fun _ => Bool) (ih N)
      (@List.rec (Nat × Nat) (fun _ => Bool) false (fun z N' _ => anQ (Nat.ble (Nat.add π.f y.2.m) 8)
        (anQ (Nat.beq y.1 z.1) (anQ (Nat.beq (lkQ T (actG d π y.2)) (Nat.succ z.2)) (ih N')))) N)
      (anQ (Nat.ble (Nat.add π.a y.2.w) 8) (Nat.ble (Nat.add π.b y.2.b) 8))) gs

theorem chkLQ_eq (d : Nat) (T : Tab) (π : PS) (gs : List (Nat × Gp)) (N : List (Nat × Nat)) :
    chkLQ d T π gs N = chkL d T π gs N := by
  induction gs generalizing N with
  | nil => cases N <;> rfl
  | cons y gs ih =>
    obtain ⟨m, g⟩ := y
    have h1 : chkL d T π ((m, g) :: gs) N =
      match Nat.ble (actG d π g).a 8 && Nat.ble (actG d π g).b 8 with
      | false => chkL d T π gs N
      | true => match N with
        | [] => false
        | (m', t) :: N' => Nat.ble (actG d π g).f 8 &&
          (Nat.beq m m' && (Nat.beq (look T (actG d π g)) (Nat.succ t) && chkL d T π gs N')) := rfl
    rw [h1, ← anQ_eq]
    show @Bool.rec (fun _ => Bool) (chkLQ d T π gs N) _ (anQ (Nat.ble (actG d π g).a 8) (Nat.ble (actG d π g).b 8)) = _
    cases anQ (Nat.ble (actG d π g).a 8) (Nat.ble (actG d π g).b 8) with
    | false => exact ih N
    | true =>
      cases N with
      | nil => rfl
      | cons z N' =>
        show anQ _ (anQ _ (anQ (Nat.beq (lkQ T (actG d π g)) (Nat.succ z.2)) (chkLQ d T π gs N'))) = _
        rw [anQ_eq, anQ_eq, anQ_eq, lkQ_eq, ih]
        rfl

/-- All numbers below `n`. -/
@[reducible] def alQ (n : Nat) (p : Nat → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun k ih => anQ (p k) ih) n
theorem alQ_eq (n : Nat) (p : Nat → Bool) (h : alQ n p = true) : (List.range n).all p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : anQ (p n) (alQ n p) = true := h
    rw [anQ_eq, Bool.and_eq_true] at h
    rw [List.range_succ, List.all_append, ih h.2]
    simp [h.1]

/-- Two lists of lists in parallel. -/
@[reducible] def paQ (d : Nat) (T : Tab) (π : PS) (gs : List (List (Nat × Gp))) : List (List (Nat × Nat)) → Bool :=
  @List.rec (List (Nat × Gp)) (fun _ => List (List (Nat × Nat)) → Bool) (fun _ => true)
    (fun g _ ih N => @List.rec (List (Nat × Nat)) (fun _ => Bool) (anQ (chkLQ d T π g []) (ih []))
      (fun x N' _ => anQ (chkLQ d T π g x) (ih N')) N) gs

theorem paQ_ok {d : Nat} {T : Tab} {π : PS} {gs : List (List (Nat × Gp))} {N : List (List (Nat × Nat))}
    (h : paQ d T π gs N = true) (k : Nat) (hk : k < gs.length) : chkL d T π (gs.getD k []) (N.getD k []) = true := by
  induction gs generalizing N k with
  | nil => simp at hk
  | cons g gs ih =>
    cases N with
    | nil =>
      have h : anQ (chkLQ d T π g []) (paQ d T π gs []) = true := h
      rw [anQ_eq, Bool.and_eq_true, chkLQ_eq] at h
      cases k with
      | zero => exact h.1
      | succ k => simpa using ih h.2 k (by simpa using hk)
    | cons x N =>
      have h : anQ (chkLQ d T π g x) (paQ d T π gs N) = true := h
      rw [anQ_eq, Bool.and_eq_true, chkLQ_eq] at h
      cases k with
      | zero => exact h.1
      | succ k => simpa using ih h.2 k (by simpa using hk)

@[reducible] def paaQ (d : Nat) (T : Tab) (π : PS) (gs : List (List (List (Nat × Gp)))) :
    List (List (List (Nat × Nat))) → Bool :=
  @List.rec (List (List (Nat × Gp))) (fun _ => List (List (List (Nat × Nat))) → Bool) (fun _ => true)
    (fun g _ ih N => @List.rec (List (List (Nat × Nat))) (fun _ => Bool) (anQ (paQ d T π g []) (ih []))
      (fun x N' _ => anQ (paQ d T π g x) (ih N')) N) gs

theorem paaQ_ok {d : Nat} {T : Tab} {π : PS} {gs : List (List (List (Nat × Gp)))} {N : List (List (List (Nat × Nat)))}
    (h : paaQ d T π gs N = true) (k : Nat) (hk : k < gs.length) : paQ d T π (gs.getD k []) (N.getD k []) = true := by
  induction gs generalizing N k with
  | nil => simp at hk
  | cons g gs ih =>
    cases N with
    | nil =>
      have h : anQ (paQ d T π g []) (paaQ d T π gs []) = true := h
      rw [anQ_eq, Bool.and_eq_true] at h
      cases k with
      | zero => exact h.1
      | succ k => simpa using ih h.2 k (by simpa using hk)
    | cons x N =>
      have h : anQ (paQ d T π g x) (paaQ d T π gs N) = true := h
      rw [anQ_eq, Bool.and_eq_true] at h
      cases k with
      | zero => exact h.1
      | succ k => simpa using ih h.2 k (by simpa using hk)

@[reducible] def chkRQ (d : Nat) (T : Tab) (π : PS) (R : Row) : Bool :=
  anQ (paQ d T π GN R.N) (paaQ d T π GX R.X)

theorem chkRQ_ok {d : Nat} {T : Tab} {π : PS} {R : Row} (h : chkRQ d T π R = true) : chkR d T π R = true := by
  have h : anQ (paQ d T π GN R.N) (paaQ d T π GX R.X) = true := h
  rw [anQ_eq, Bool.and_eq_true] at h
  unfold chkR
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk => paQ_ok h.1 k (by simpa [GN] using hk), fun j hj t ht => ?_⟩
  refine paQ_ok (paaQ_ok h.2 j (by simpa [GX] using hj)) t ?_
  have : ∀ j < 6, (GX.getD j []).length = 6 - j := by decide
  rw [this j hj]; exact ht

/-- Row `i` of a table. -/
@[reducible] def gtQ (α : Type) (n : Nat) : P α n → Nat → α :=
  @Nat.rec (fun n => P α n → Nat → α) (fun a _ => a)
    (fun _ ih p i => @Bool.rec (fun _ => α) (ih p.2 (Nat.div i 2)) (ih p.1 (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0)) n

theorem gtQ_eq {α : Type} {n : Nat} (V : P α n) (i : Nat) : gtQ α n V i = V.get i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    show @Bool.rec (fun _ => α) (gtQ α n V.2 (Nat.div i 2)) (gtQ α n V.1 (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0) = _
    rw [ih, ih]
    show _ = match Nat.beq (Nat.mod i 2) 0 with
      | true => P.get V.1 (Nat.div i 2)
      | false => P.get V.2 (Nat.div i 2)
    cases Nat.beq (Nat.mod i 2) 0 <;> rfl

/-- `chkQ` for one value of `f`. -/
def chkQQ (n d m : Nat) (T T' : Tab) (rows : P Row n) (q f : Nat) : Bool :=
  alQ 81 fun x => @Nat.rec (fun _ => Bool) true
    (fun t _ => anQ (Nat.blt t m) (chkRQ d T' ⟨Nat.mod x 9, Nat.div x 9, f, q⟩ (gtQ Row n rows t)))
    (lkQ T ⟨Nat.mod x 9, Nat.div x 9, f, q⟩)

theorem chkQQ_ok {n d m : Nat} {T T' : Tab} {rows : P Row n} {q f : Nat} (h : chkQQ n d m T T' rows q f = true) :
    chkQ d m T T' rows q f = true := by
  unfold chkQQ at h
  have h := alQ_eq _ _ h
  unfold chkQ
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have h := h x hx
  rw [lkQ_eq] at h
  have h : @Nat.rec (fun _ => Bool) true
    (fun t _ => anQ (Nat.blt t m) (chkRQ d T' ⟨x % 9, x / 9, f, q⟩ (gtQ Row n rows t))) (look T ⟨x % 9, x / 9, f, q⟩) = true := h
  cases hl : look T ⟨x % 9, x / 9, f, q⟩ with
  | zero => rfl
  | succ t =>
    rw [hl] at h
    have h : anQ (Nat.blt t m) (chkRQ d T' ⟨x % 9, x / 9, f, q⟩ (gtQ Row n rows t)) = true := h
    rw [anQ_eq, Bool.and_eq_true, gtQ_eq] at h
    show (Nat.blt t m && chkR d T' ⟨x % 9, x / 9, f, q⟩ (rows.get t)) = true
    rw [Bool.and_eq_true]
    exact ⟨h.1, chkRQ_ok h.2⟩

/-! ## The check of the sizes -/

@[reducible] def szLQ (n : Nat) (rr : P Nat n) (r c : Nat) (N : List (Nat × Nat)) : Nat → Bool :=
  @List.rec (Nat × Nat) (fun _ => Nat → Bool) (fun s => Nat.ble s (min c 64))
    (fun z _ ih s => anQ (Nat.ble (getQ n rr z.2) r) (ih (Nat.add s z.1))) N

theorem szLQ_ok {n : Nat} {rr : P Nat n} {r c : Nat} {N : List (Nat × Nat)} {s : Nat} (h : szLQ n rr r c N s = true) :
    s + S N (fun y => y.1) ≤ min c 64 ∧ ∀ z ∈ N, Nat.ble (rr.get z.2) r = true := by
  induction N generalizing s with
  | nil => exact ⟨Nat.le_of_ble_eq_true h, fun _ h => nomatch h⟩
  | cons z N ih =>
    have h : anQ (Nat.ble (getQ n rr z.2) r) (szLQ n rr r c N (s + z.1)) = true := h
    rw [anQ_eq, Bool.and_eq_true, getQ_eq] at h
    obtain ⟨h1, h2⟩ := ih h.2
    rw [S_cons]
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact h2 y hy

theorem szLQ_szL {n : Nat} {rr : P Nat n} {r c : Nat} {N : List (Nat × Nat)} (h : szLQ n rr r c N 0 = true) :
    szL rr r c N = true := by
  obtain ⟨h1, h2⟩ := szLQ_ok h
  unfold szL
  rw [Bool.and_eq_true, List.all_eq_true]
  exact ⟨Nat.ble_eq_true_of_le (by simpa using h1), h2⟩

def szRQ (n : Nat) (rr : P Nat n) (r : Nat) (R : Row) : Bool :=
  anQ (Nat.beq R.r r) <| anQ (Nat.ble r 39) <| anQ (Nat.ble R.N.length 7) <| anQ (Nat.ble R.X.length 6) <|
  anQ (alQ 7 fun k => szLQ n rr r (Nat.pow 2 k) (ntQ _ R.N k) 0) <|
  alQ 6 fun j => anQ (Nat.ble (ntQ _ R.X j).length (Nat.sub 6 j)) <|
    alQ (Nat.sub 6 j) fun t => szLQ n rr r (Nat.pow 2 (Nat.add j t)) (ntQ _ (ntQ _ R.X j) t) 0

theorem szRQ_ok {n : Nat} {rr : P Nat n} {r : Nat} {R : Row} (h : szRQ n rr r R = true) : szR rr r R = true := by
  unfold szRQ at h
  simp only [anQ_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h5 := alQ_eq _ _ h5
  have h6 := alQ_eq _ _ h6
  rw [List.all_eq_true] at h5 h6
  unfold szR
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun k hk => ?_⟩, fun j hj => ?_⟩
  · have := h5 k hk
    rw [ntQ_eq] at this
    exact szLQ_szL this
  · have := h6 j hj
    simp only [Bool.and_eq_true] at this
    refine ⟨by rw [← ntQ_eq]; exact this.1, fun t ht => ?_⟩
    have := List.all_eq_true.1 (alQ_eq _ _ this.2) t ht
    rw [ntQ_eq, ntQ_eq] at this
    exact szLQ_szL this

theorem TabOK.ofQ {n n' d m : Nat} {T T' : Tab} {rows : P Row n} {rr : P Nat n} {rr' : P Nat n'}
    (h1 : ∀ q < 64, alQ 9 (fun f => chkQQ n d m T T' rows q f) = true)
    (h2 : ∀ t < m, szRQ n' rr' (getQ n rr t) (gtQ Row n rows t) = true) : TabOK d m T T' rows rr rr' :=
  ⟨fun q hq f hf => chkQQ_ok (List.all_eq_true.1 (alQ_eq _ _ (h1 q hq)) f (List.mem_range.2 hf)),
    fun t ht => by have := szRQ_ok (h2 t ht); rwa [getQ_eq, gtQ_eq] at this⟩

end

end Chess.R5
