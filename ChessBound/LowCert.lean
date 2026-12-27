import ChessBound.LowStep
import ChessBound.LowVec

/-!
# The family and its count

The squares are decided one after the other in a fixed order. For each square we choose
that it stays as it is, or that a man still in stock is brought there on a path of quiet
moves. The state is the number of men already used in each chain of the stock. The number
of positions is the number of paths in this decision graph, because the final board shows
all the choices. A certificate gives the paths; the count is a vector recursion.
-/

namespace Chess.Low

/-! ## Families with an injective numbering -/

def Many (n : Nat) (P : Position → Prop) : Prop :=
  ∃ g : Fin n → Position, (∀ i j, g i = g j → i = j) ∧ ∀ i, P (g i)

theorem Many.zero (P : Position → Prop) : Many 0 P := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem Many.mono {n m : Nat} {P Q : Position → Prop} (h : Many n P) (hm : m ≤ n)
    (hP : ∀ p, P p → Q p) : Many m Q := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨fun i => g ⟨i, by omega⟩, fun i j e => ?_, fun i => hP _ (h2 _)⟩
  have := h1 _ _ e
  simp only [Fin.mk.injEq] at this
  exact Fin.ext this

theorem Many.add {n m : Nat} {P Q S : Position → Prop} (h : Many n P) (h' : Many m Q)
    (hd : ∀ p, P p → Q p → False) (hP : ∀ p, P p → S p) (hQ : ∀ p, Q p → S p) :
    Many (n + m) S := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h1', h2'⟩ := h'
  refine ⟨fun i => if hi : i.val < n then g ⟨i, hi⟩ else g' ⟨i - n, by omega⟩, ?_, ?_⟩
  · intro i j e
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, dite_true, dite_false] at e
    · have := h1 _ _ e; simp only [Fin.mk.injEq] at this; exact Fin.ext this
    · exact (hd _ (h2 _) (e ▸ h2' _)).elim
    · exact (hd _ (h2 _) (e ▸ h2' _)).elim
    · have := h1' _ _ e; simp only [Fin.mk.injEq] at this; apply Fin.ext; omega
  · intro i
    by_cases hi : i.val < n <;> simp only [hi, dite_true, dite_false]
    · exact hP _ (h2 _)
    · exact hQ _ (h2' _)

/-! ## The stock -/

/-- A man of the stock. Chains are the digits of the state `q` in a mixed radix system:
the chain has weight `w` and radix `r`, and this man is number `m` of its chain. -/
structure Src where
  pos : Sq
  col : Color
  kind : Kind
  w : Nat
  r : Nat
  m : Nat
  deriving DecidableEq

def used (s : Src) (q : Nat) : Bool := decide (s.m < q / s.w % s.r)
def avail (s : Src) (q : Nat) : Bool := q / s.w % s.r == s.m && decide (s.m + 1 < s.r)

def boxSq (z : Sq) : Bool :=
  z == 6 || z == 7 || z == 14 || z == 15 || z == 48 || z == 49 || z == 56 || z == 57

def compat (s s' : Src) : Bool :=
  s == s' || (s.pos != s'.pos &&
    ((s.w == s'.w && s.r == s'.r && s.m != s'.m) ||
      s'.w % (s.w * s.r) == 0 || s.w % (s'.w * s'.r) == 0))

def stockOK (T : Tmp) (S : List Src) : Bool :=
  S.all fun s => decide (0 < s.w) && !boxSq s.pos && !T.sq s.pos && nk s.col s.kind s.pos &&
    S.all fun s' => compat s s'

theorem used_step {s : Src} {q : Nat} (hw : 0 < s.w) (h : avail s q = true) :
    used s (q + s.w) = true := by
  simp only [avail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [used, decide_eq_true_eq]
  rw [Nat.add_div_right _ hw, ← Nat.add_mod_mod, Nat.add_mod, h.1]
  have : (s.m + 1 % s.r % s.r) = s.m + 1 := by
    rw [Nat.mod_mod, Nat.mod_eq_of_lt (show 1 < s.r by omega)]
  rw [this, Nat.mod_eq_of_lt h.2]; omega

theorem used_other {s s' : Src} {q : Nat} (hw : 0 < s.w) (hw' : 0 < s'.w)
    (h : avail s q = true) (hc : compat s s' = true) (hne : s' ≠ s) :
    used s' (q + s.w) = used s' q := by
  simp only [avail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [compat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with e | ⟨-, (⟨⟨e1, e2⟩, e3⟩ | e) | e⟩
  · exact (hne e.symm).elim
  · have : (q + s.w) / s'.w % s'.r = s.m + 1 := by
      rw [← e1, ← e2, Nat.add_div_right _ hw]
      rw [Nat.add_mod, h.1, Nat.mod_eq_of_lt (show 1 < s.r by omega),
        Nat.mod_eq_of_lt h.2]
    simp only [used, this]
    rw [← e1, ← e2, h.1]
    congr 1; apply propext; omega
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero e
    have : (q + s.w) / s'.w = q / s'.w := by
      rw [ht, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hw]
      congr 1
      have := Nat.div_add_mod (q / s.w) s.r
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm]; omega
      · rw [Nat.mul_comm, Nat.mul_add]; omega
    simp only [used, this]
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero e
    have : (q + s.w) / s'.w % s'.r = q / s'.w % s'.r := by
      rw [ht, Nat.mul_assoc, Nat.add_mul_div_left _ _ hw', Nat.add_mul_mod_self_left]
    simp only [used, this]

/-- What stands on a square that is not yet decided. -/
def cont (S : List Src) (q : Nat) (z : Sq) : Option Piece :=
  match S.find? fun s => s.pos == z with
  | some s => if used s q then none else some ⟨s.col, s.kind⟩
  | none => none

theorem find_src {S : List Src} {T : Tmp} (hS : stockOK T S = true) {s : Src} (hs : s ∈ S) :
    S.find? (fun s' => s'.pos == s.pos) = some s := by
  cases h : S.find? fun s' => s'.pos == s.pos with
  | none => have := List.find?_eq_none.mp h s hs; simp at this
  | some s' =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    simp only [beq_iff_eq] at h2
    simp only [stockOK, List.all_eq_true, Bool.and_eq_true] at hS
    have := (hS s hs).2 s' h1
    simp only [compat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
    rcases this with e | ⟨e, -⟩
    · rw [e]
    · exact (e h2.symm).elim

/-! ## Paths -/

/-- `e` tells which squares are empty. The man starts as `k` on `x` and ends as `K` on `t`. -/
def walk (e : Sq → Bool) (c : Color) (K : Kind) (t : Sq) : Kind → Sq → List Sq → Bool
  | k, x, [] => k == K && x == t
  | k, x, y :: l =>
    let pr := if k == .pawn && rank y == lastRank c then some K else none
    e y && x != y && nk c (pr.getD k) y &&
    geo (fun s => if e s && s != x then none else some ⟨.white, .pawn⟩) c k x y pr &&
    walk e c K t (pr.getD k) y l

theorem walk_R {T : Tmp} (hT : T.ok = true) {b : Board} (hb : Safe b) (hf : Free T b)
    {e : Sq → Bool} (he : ∀ s, e s = true → b s = none ∧ T.sq s = false) {c : Color} {K : Kind}
    {t : Sq} : ∀ (l : List Sq) (k : Kind) (x : Sq), b x = none → T.sq x = false →
      nk c k x = true → walk e c K t k x l = true → R T (setSq b x (some ⟨c, k⟩)) →
      R T (setSq b t (some ⟨c, K⟩)) ∧ nk c K t = true
  | [], k, x, _, _, hn, hw, hr => by
    simp only [walk, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨hr, hn⟩
  | y :: l, k, x, hx, tx, hn, hw, hr => by
    simp only [walk, Bool.and_eq_true, bne_iff_ne] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
    obtain ⟨hy, ty⟩ := he y h1
    refine walk_R hT hb hf he l _ y hy ty h3 h5 ?_
    refine R.move hT hb hf hx hy tx ty h2 hn h3 ?_ h4 hr
    intro s hs
    have g : e s = true ∧ s ≠ x := by simpa using hs
    exact ⟨(he s g.1).1, g.2, (he s g.1).2⟩

/-! ## Certificates -/

/-- The decision for square `t`. `own` is the man of the stock that starts there.
Each group has a content and the chains that can supply it, in the order in which they are
tried: the weight of the chain and its men (index in the stock, with a path). -/
structure Ent where
  t : Sq
  own : Option Src
  gs : List (Piece × List (Nat × List (Nat × List Sq)))

def rem : List Ent → Nat
  | [] => 0
  | e :: l => rem l ||| 2 ^ e.t.val

/-- Squares of the stock that may be occupied when `s` is taken. -/
def bad (s : Src) : List Src → Nat
  | [] => 0
  | s' :: l => if s'.w == s.w && decide (s'.m < s.m) && s'.r == s.r then bad s l
      else bad s l ||| 2 ^ s'.pos.val

def emp (t : Sq) (r b : Nat) (z : Sq) : Bool := z == t || (r.testBit z.val && !b.testBit z.val)

def altOK (S : List Src) (t : Sq) (r : Nat) (a : Piece) (w : Nat) (p : Nat × List Sq) : Bool :=
  match S[p.1]? with
  | none => false
  | some s => s.w == w && s.col == a.color && r.testBit s.pos.val &&
      walk (emp t r (bad s S)) a.color a.kind t s.kind s.pos p.2

def entOK (T : Tmp) (S : List Src) (r : Nat) (e : Ent) : Bool :=
  !T.sq e.t && !r.testBit e.t.val && decide (S.find? (fun s => s.pos == e.t) = e.own) &&
  decide (e.gs.map (·.1)).Nodup && 
  e.gs.all fun g => g.2.all fun h => h.2.all (altOK S e.t r g.1 h.1)

def certOK (T : Tmp) (S : List Src) : List Ent → Bool
  | [] => true
  | e :: l => entOK T S (rem l) e && certOK T S l

/-! ## The count -/

def top (Q : Nat) : Nat := rep (2 ^ 95) 1 25 Q

/-- The states in which `s` is the next man of its chain. -/
def mA (Q : Nat) (s : Src) : Nat := digits s.w s.r (Q / (s.w * s.r)) s.m 1

/-- The states in which the square of the entry is free. -/
def mU (Q : Nat) : Option Src → Nat
  | none => ones Q
  | some s => digits s.w s.r (Q / (s.w * s.r)) (s.m + 1) (s.r - (s.m + 1))

/-- The states in which one of the men is the next man of its chain. -/
def cA (Q : Nat) (S : List Src) : List (Nat × List Sq) → Nat
  | [] => 0
  | (i, _) :: l =>
    match S[i]? with
    | none => 0
    | some s => mA Q s ||| cA Q S l

/-- The contribution of one content; `U` marks the states that are not served yet. -/
def grp (Q : Nat) (S : List Src) (V : Nat) : List (Nat × List (Nat × List Sq)) → Nat → Nat
  | [], _ => 0
  | (w, ps) :: l, U => force (U &&& cA Q S ps) fun M =>
    vadd (top Q) ((V >>> (bt * w)) &&& M) (grp Q S V l (U ^^^ M))

def sumG (Q : Nat) (S : List Src) (V U : Nat) :
    List (Piece × List (Nat × List (Nat × List Sq))) → Nat
  | [] => V
  | g :: l => vadd (top Q) (grp Q S V g.2 U) (sumG Q S V U l)

def count (Q : Nat) (S : List Src) : List Ent → Nat
  | [] => rep 4 1 25 Q
  | e :: l => force (count Q S l) fun V => force (mU Q e.own) fun U => sumG Q S V U e.gs

/-- The numbering of the states fits the stock. -/
def stateOK (Q : Nat) (S : List Src) : Bool :=
  decide (Q ≤ 2 ^ 24) && S.all fun s => decide (0 < s.w) && decide (s.m + 1 < s.r) &&
    s.w * s.r * (Q / (s.w * s.r)) == Q

theorem stateOK_mem {Q : Nat} {S : List Src} (h : stateOK Q S = true) {s : Src} (hs : s ∈ S) :
    0 < s.w ∧ s.m + 1 < s.r ∧ s.w * s.r * (Q / (s.w * s.r)) = Q := by
  simp only [stateOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have := h.2 s hs
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem stateOK_le {Q : Nat} {S : List Src} (h : stateOK Q S = true) : Q ≤ 2 ^ 24 := by
  simp only [stateOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem rd_top {Q : Nat} (hQ : Q ≤ 2 ^ 24) {q : Nat} (hq : q < Q) : rd (top Q) q = 2 ^ 95 := by
  unfold top
  rw [rd_rep (by decide) (by decide) 24 Q q hQ (by omega), Nat.mod_one]; decide

theorem rd_mA {Q : Nat} {S : List Src} (h : stateOK Q S = true) {s : Src} (hs : s ∈ S) {q : Nat}
    (hq : q < Q) : rd (mA Q s) q = if avail s q then BB - 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := stateOK_mem h hs
  have hQ := stateOK_le h
  rw [mA, rd_digits h1 (by omega) (by omega) (by omega) (by omega)]
  have : (s.m ≤ q / s.w % s.r ∧ q / s.w % s.r < s.m + 1) ↔ avail s q = true := by
    simp only [avail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  simp only [this]

theorem rd_mU {Q : Nat} {S : List Src} (h : stateOK Q S = true) {s : Src} (hs : s ∈ S) {q : Nat}
    (hq : q < Q) (hu : used s q = false) : rd (mU Q (some s)) q = 0 := by
  obtain ⟨h1, h2, h3⟩ := stateOK_mem h hs
  have hQ := stateOK_le h
  simp only [used, decide_eq_false_iff_not] at hu
  rw [mU, rd_digits h1 (by omega) (by omega) (by omega) (by omega), ite_eq_right (by omega)]

/-- The next state is again below `Q`. -/
theorem next_lt {Q : Nat} {S : List Src} (h : stateOK Q S = true) {s : Src} (hs : s ∈ S) {q : Nat}
    (hq : q < Q) (ha : avail s q = true) : q + s.w < Q := by
  obtain ⟨h1, h2, h3⟩ := stateOK_mem h hs
  simp only [avail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  generalize Q / (s.w * s.r) = k at h3
  have h4 : q / s.w / s.r < k := by
    rw [Nat.div_div_eq_div_mul]; apply Nat.div_lt_of_lt_mul; omega
  have h5 := Nat.div_add_mod (q / s.w) s.r
  have h6 : q / s.w + 1 < s.r * k := by
    have := Nat.mul_le_mul_left s.r (Nat.succ_le_of_lt h4)
    rw [Nat.mul_succ] at this; omega
  have h7 := Nat.div_add_mod q s.w
  have h8 := Nat.mod_lt q h1
  have h9 := Nat.mul_le_mul_left s.w (Nat.succ_le_of_lt h6)
  rw [← Nat.mul_assoc, h3] at h9
  rw [Nat.mul_succ, Nat.mul_add] at h9
  omega

theorem rd_cA {Q : Nat} {S : List Src} (h : stateOK Q S = true) {q : Nat} (hq : q < Q) :
    ∀ ps, rd (cA Q S ps) q = 0 ∨
      (rd (cA Q S ps) q = BB - 1 ∧ ∃ p ∈ ps, ∃ s, S[p.1]? = some s ∧ avail s q = true)
  | [] => .inl (by simp [cA, rd])
  | (i, p) :: l => by
    simp only [cA]
    split
    · exact .inl (by simp [rd])
    · rename_i s hi
      rw [rd_or, rd_mA h (List.mem_of_getElem? hi) hq]
      by_cases ha : avail s q = true
      · refine .inr ⟨?_, (i, p), List.mem_cons_self, s, hi, ha⟩
        rcases rd_cA h hq l with e | ⟨e, -⟩ <;> rw [ite_eq_left ha, e] <;> decide
      · rw [ite_eq_right ha, Nat.zero_or]
        rcases rd_cA h hq l with e | ⟨e, p', hp', g⟩
        · exact .inl e
        · exact .inr ⟨e, p', List.mem_cons_of_mem _ hp', g⟩

theorem rd_land_le (X Y q : Nat) : rd (X &&& Y) q ≤ rd X q := by
  rw [rd_land]; exact Nat.and_le_left

theorem rd_land_zero {X Y q : Nat} (h : rd X q = 0 ∨ rd Y q = 0) : rd (X &&& Y) q = 0 := by
  rw [rd_land]; rcases h with h | h <;> simp [h]

theorem grp_zero {Q : Nat} (hQ : Q ≤ 2 ^ 24) {S : List Src} {V q : Nat} (hq : q < Q) :
    ∀ l U, rd U q = 0 → rd (grp Q S V l U) q = 0
  | [], _, _ => by simp [grp, rd]
  | (w, ps) :: l, U, h => by
    simp only [grp, force_eq]
    have h0 : rd (U &&& cA Q S ps) q = 0 := rd_land_zero (.inl h)
    have h1 := rd_vadd (X := (V >>> (bt * w)) &&& (U &&& cA Q S ps))
      (Y := grp Q S V l (U ^^^ (U &&& cA Q S ps))) (fun i hi => rd_top hQ hi) hq
    rw [rd_land_zero (.inr h0), grp_zero hQ hq l _ (by rw [rd_xor, h, h0]; rfl)] at h1
    exact Nat.le_zero.mp h1

/-! ## The induction -/

structure Inv (T : Tmp) (S : List Src) (l : List Ent) (q : Nat) (b : Board) : Prop where
  safe : Safe b
  free : Free T b
  rest : ∀ e ∈ l, b e.t = cont S q e.t
  reach : R T b

/-- Reachable, and equal to `b` on the squares already decided. -/
def Good (T : Tmp) (l : List Ent) (b : Board) (p : Position) : Prop :=
  Reachable p ∧ ∀ z, T.sq z = false → (∀ e ∈ l, z ≠ e.t) → p.board z = b z

theorem rem_mem : ∀ {l : List Ent} {z : Sq}, (rem l).testBit z.val = true ↔ ∃ e ∈ l, z = e.t
  | [], z => by simp [rem]
  | e :: l, z => by
    simp only [rem, Nat.testBit_or, Bool.or_eq_true, rem_mem, List.mem_cons, Nat.testBit_two_pow,
      decide_eq_true_eq, exists_eq_or_imp]
    constructor
    · rintro (h | h)
      · exact .inr h
      · exact .inl (Fin.ext h.symm)
    · rintro (h | h)
      · exact .inr (by rw [h])
      · exact .inl h

theorem bad_mem {s : Src} : ∀ {S : List Src} {z : Sq}, (bad s S).testBit z.val = false →
    ∀ s' ∈ S, s'.pos = z → s'.w = s.w ∧ s'.m < s.m ∧ s'.r = s.r
  | [], _, _, _, h, _ => by cases h
  | s0 :: S, z, h, s', hs, hz => by
    simp only [bad] at h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨g.1.1, g.1.2, g.2⟩
      · exact bad_mem h s' hs hz
    · simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at h
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [hz] at h
      · exact bad_mem h.1 s' hs hz

theorem Safe.remove {b : Board} (h : Safe b) {x : Sq} (hx : boxSq x = false) :
    Safe (setSq b x none) := by
  simp only [boxSq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
  have g : ∀ t q, t ≠ x → b t = some q → setSq b x none t = some q := by
    intro t q ht h; simp [setSq, ht, h]
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hx
  refine ⟨g _ _ a2.symm h.wk, ?_, ?_, ?_, g _ _ a7.symm h.bk, ?_, ?_, ?_, ?_⟩
  · exact h.w1.imp fun _ => g _ _ a1.symm
  · exact h.w2.imp fun _ => g _ _ a3.symm
  · exact h.w3.imp fun _ => g _ _ a4.symm
  · exact h.b1.imp fun _ => g _ _ a8.symm
  · exact h.b2.imp fun _ => g _ _ a5.symm
  · exact h.b3.imp fun _ => g _ _ a6.symm
  · intro s c k hs h7 h8
    by_cases e : s = x
    · subst e; simp [setSq] at hs
    · simp only [setSq, e, ite_false] at hs; exact h.ok s _ _ hs h7 h8

/-- Bringing a man of the stock to `t`. -/
theorem deliver {T : Tmp} (hT : T.ok = true) {S : List Src} (hS : stockOK T S = true)
    {e : Ent} {l : List Ent} (hc : certOK T S (e :: l) = true) (hl : ∀ e' ∈ l, T.sq e'.t = false)
    {q : Nat} {b : Board} (hI : Inv T S (e :: l) q b) (ht : b e.t = none) {a : Piece}
    {i : Nat} {p : List Sq} {s : Src} (hi : S[i]? = some s) (ha : avail s q = true)
    {w : Nat} (hw : altOK S e.t (rem l) a w (i, p) = true) :
    ∃ b', Inv T S l (q + w) b' ∧ b' e.t = some a ∧
      ∀ z, z ≠ e.t → (∀ e' ∈ l, z ≠ e'.t) → b' z = b z := by
  simp only [certOK, entOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨tt, tr⟩, -⟩, -⟩, -⟩, -⟩ := hc
  simp only [altOK, hi, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨rfl, hcol⟩, hrem⟩, hwalk⟩ := hw
  have hs : s ∈ S := List.mem_of_getElem? hi
  have hS' := hS
  simp only [stockOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hS'
  obtain ⟨⟨⟨⟨sw, sb⟩, st⟩, sn⟩, sc⟩ := hS' s hs
  have hav := ha
  simp only [avail, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hav
  obtain ⟨e1, he1, hz1⟩ := rem_mem.mp hrem
  have hbs : b s.pos = some ⟨a.color, s.kind⟩ := by
    rw [hz1, hI.rest e1 (List.mem_cons_of_mem _ he1), ← hz1]
    simp [cont, find_src hS hs, used, hav.1, hcol]
  have hne : e.t ≠ s.pos := by intro h; rw [h, hbs] at ht; cases ht
  have hlt : ∀ e' ∈ l, e'.t ≠ e.t := by
    intro e' he' h
    have := rem_mem.mpr ⟨e', he', rfl⟩
    rw [h, tr] at this; cases this
  have hb0 : Safe (setSq b s.pos none) := hI.safe.remove sb
  have hf0 : Free T (setSq b s.pos none) := by
    intro z hz
    by_cases h : z = s.pos <;> simp [setSq, h, hI.free z hz]
  have heq : setSq (setSq b s.pos none) s.pos (some ⟨a.color, s.kind⟩) = b := by
    funext z
    by_cases h : z = s.pos <;> simp [setSq, h, hbs]
  have hemp : ∀ z, emp e.t (rem l) (bad s S) z = true →
      setSq b s.pos none z = none ∧ T.sq z = false := by
    intro z hz
    simp only [emp, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hz
    rcases hz with rfl | ⟨h1, h2⟩
    · exact ⟨by simp [setSq, hne, ht], tt⟩
    · obtain ⟨e2, he2, hz2⟩ := rem_mem.mp h1
      refine ⟨?_, hz2 ▸ hl e2 he2⟩
      by_cases h : z = s.pos
      · simp [setSq, h]
      · simp only [setSq, h, ite_false]
        rw [hz2, hI.rest e2 (List.mem_cons_of_mem _ he2), ← hz2]
        simp only [cont]
        split
        · rename_i s' hs'
          have g1 := List.mem_of_find?_eq_some hs'
          have g2 := List.find?_some hs'
          simp only [beq_iff_eq] at g2
          obtain ⟨u1, u2, u3⟩ := bad_mem h2 s' g1 g2
          have : used s' q = true := by
            simp only [used, u1, u3, hav.1, decide_eq_true_eq]; exact u2
          simp [this]
        · rfl
  have hsk : nk a.color s.kind s.pos = true := by rw [← hcol]; exact sn
  obtain ⟨hr, hn⟩ := walk_R hT hb0 hf0 hemp p s.kind s.pos (by simp [setSq]) st hsk hwalk
    (by rw [heq]; exact hI.reach)
  refine ⟨setSq (setSq b s.pos none) e.t (some ⟨a.color, a.kind⟩), ⟨?_, ?_, ?_, hr⟩, ?_, ?_⟩
  · exact hb0.set (by simp [setSq, hne, ht]) hn
  · intro z hz
    have : z ≠ e.t := by rintro rfl; rw [tt] at hz; cases hz
    simp only [setSq, this, ite_false]
    exact hf0 z hz
  · intro e' he'
    simp only [setSq, hlt e' he', ite_false]
    by_cases h : e'.t = s.pos
    · simp [h, cont, find_src hS hs, used_step sw ha]
    · simp only [h, ite_false]
      rw [hI.rest e' (List.mem_cons_of_mem _ he')]
      simp only [cont]
      split
      · rename_i s' hs'
        have g1 := List.mem_of_find?_eq_some hs'
        have g2 := List.find?_some hs'
        simp only [beq_iff_eq] at g2
        have : s' ≠ s := by rintro rfl; exact h g2.symm
        rw [used_other sw (hS' s' g1).1.1.1.1 ha (sc s' g1) this]
      · rfl
  · simp [setSq]
  · intro z hz hz'
    have : z ≠ s.pos := by rw [hz1]; exact hz' e1 he1
    simp [setSq, hz, this]

/-- When all squares are decided, the tempo rooks still give four positions. -/
theorem base {T : Tmp} (hT : T.ok = true) {S : List Src} {q : Nat} {b : Board}
    (hI : Inv T S [] q b) : Many 4 (Good T [] b) := by
  obtain ⟨⟨n1, n2, n3, n4, n5, n6⟩, s1, s2, s3, s4⟩ := T.facts hT
  obtain ⟨f1, f2, f3, f4⟩ := hI.free.all
  obtain ⟨x, y, hx, hy, hr⟩ := hI.reach.turn hT hI.safe hI.free .white
  have main : ∀ x x' y y', x ≠ x' → y ≠ y' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' →
      T.sq x = true → T.sq x' = true → T.sq y = true → T.sq y' = true →
      slideOk full rookDirs x x' = true → slideOk full rookDirs x' x = true →
      slideOk full rookDirs y y' = true → slideOk full rookDirs y' y = true →
      Reachable ⟨put b x y, .white, noC, none⟩ → Many 4 (Good T [] b) := by
    intro x x' y y' n1 n2 n3 n4 n5 n6 q1 q2 q3 q4 s1 s2 s3 s4 r1
    have f1 := hI.free _ q1
    have f2 := hI.free _ q2
    have f3 := hI.free _ q3
    have f4 := hI.free _ q4
    have r2 := toggle_w hI.safe f1 f2 f3 n1 n3 n5 s1 r1
    have r3 := toggle_b hI.safe f2 f3 f4 n2 n5 n6 s3 r2
    have r4 := toggle_w hI.safe f2 f1 f4 n1.symm n6 n4 s2 r3
    have good : ∀ u v c, T.sq u = true → T.sq v = true →
        Reachable ⟨put b u v, c, noC, none⟩ → Good T [] b ⟨put b u v, c, noC, none⟩ := by
      intro u v c hu hv hr
      refine ⟨hr, fun z hz _ => ?_⟩
      have h1 : z ≠ u := by rintro rfl; rw [hz] at hu; cases hu
      have h2 : z ≠ v := by rintro rfl; rw [hz] at hv; cases hv
      simp [put, setSq, h1, h2]
    have one : ∀ p, Good T [] b p → Many 1 (fun p' => p' = p) := fun p _ =>
      ⟨fun _ => p, fun i j _ => by omega, fun _ => rfl⟩
    have g1 := good _ _ _ q1 q3 r1
    have g2 := good _ _ _ q2 q3 r2
    have g3 := good _ _ _ q2 q4 r3
    have g4 := good _ _ _ q1 q4 r4
    have wr : ∀ u v, u ≠ v → put b u v u = some ⟨.white, .rook⟩ := by
      intro u v h; simp [put, setSq, h]
    have nw : ∀ u u' v, u ≠ u' → u' ≠ v → b u' = none → put b u v u' = none := by
      intro u u' v h h' h''; simp [put, setSq, h.symm, h', h'']
    have m2 := (one _ g1).add (S := fun p => (p = _ ∨ p = _)) (one _ g3)
      (by
        rintro p rfl h
        have := congrArg (fun p => p.board x) h
        simp only [wr _ _ n3, nw _ _ _ n1.symm n4 f1] at this
        cases this) (fun _ => .inl) (fun _ => .inr)
    have m2' := (one _ g2).add (S := fun p => (p = _ ∨ p = _)) (one _ g4)
      (by
        rintro p rfl h
        have := congrArg (fun p => p.board x') h
        simp only [wr _ _ n5, nw _ _ _ n1 n6 f2] at this
        cases this) (fun _ => .inl) (fun _ => .inr)
    refine m2.add m2' ?_ ?_ ?_
    · rintro p (rfl | rfl) (h | h) <;> · have := congrArg Position.turn h; cases this
    · rintro p (rfl | rfl)
      · exact g1
      · exact g3
    · rintro p (rfl | rfl)
      · exact g2
      · exact g4
  have t1 : T.sq T.a = true := by simp [Tmp.sq]
  have t2 : T.sq T.a' = true := by simp [Tmp.sq]
  have t3 : T.sq T.c = true := by simp [Tmp.sq]
  have t4 : T.sq T.c' = true := by simp [Tmp.sq]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact main _ _ _ _ n1 n2 n3 n4 n5 n6 t1 t2 t3 t4 s1 s2 s3 s4 hr
  · exact main _ _ _ _ n1 n2.symm n4 n3 n6 n5 t1 t2 t4 t3 s1 s2 s4 s3 hr
  · exact main _ _ _ _ n1.symm n2 n5 n6 n3 n4 t2 t1 t3 t4 s2 s1 s3 s4 hr
  · exact main _ _ _ _ n1.symm n2.symm n6 n5 n4 n3 t2 t1 t4 t3 s2 s1 s4 s3 hr

theorem main_count {T : Tmp} (hT : T.ok = true) {S : List Src} (hS : stockOK T S = true)
    {Q : Nat} (hSt : stateOK Q S = true) : ∀ (l : List Ent), certOK T S l = true → ∀ q b, q < Q →
      Inv T S l q b → Many (rd (count Q S l) q) (Good T l b)
  | [], _, q, b, hq, hI => by
    refine (base hT hI).mono ?_ fun _ h => h
    simp only [count]
    rw [rd_rep (by decide) (by decide) 24 Q q (stateOK_le hSt) (by omega), Nat.mod_one]; decide
  | e :: l, hc, q, b, hq, hI => by
    have hQ := stateOK_le hSt
    have hc0 := hc
    simp only [certOK, Bool.and_eq_true] at hc
    obtain ⟨he, hc⟩ := hc
    have ih := main_count hT hS hSt l hc
    simp only [entOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      List.all_eq_true] at he
    obtain ⟨⟨⟨⟨tt, tr⟩, hown⟩, hnd⟩, halt⟩ := he
    have hl : ∀ l : List Ent, certOK T S l = true → ∀ e' ∈ l, T.sq e'.t = false := by
      intro l
      induction l with
      | nil => intro _ e' h; cases h
      | cons e0 l0 ih0 =>
        intro h e' h'
        simp only [certOK, entOK, Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases List.mem_cons.mp h' with rfl | h'
        · exact h.1.1.1.1.1
        · exact ih0 h.2 e' h'
    have hlt : ∀ e' ∈ l, e.t ≠ e'.t := by
      intro e' he' h
      have := rem_mem.mpr ⟨e', he', h⟩
      rw [tr] at this; cases this
    -- the square stays as it is
    have stay : Many (rd (count Q S l) q) (fun p => Good T (e :: l) b p ∧ p.board e.t = b e.t) := by
      refine (ih q b hq ⟨hI.safe, hI.free, fun e' h => hI.rest e' (List.mem_cons_of_mem _ h),
        hI.reach⟩).mono (Nat.le_refl _) ?_
      rintro p ⟨h1, h2⟩
      exact ⟨⟨h1, fun z hz h => h2 z hz fun e' he' => h e' (List.mem_cons_of_mem _ he')⟩,
        h2 _ tt hlt⟩
    -- a man of the stock comes
    have come : b e.t = none → ∀ (a : Piece) (gs : List (Nat × List (Nat × List Sq))),
        (∀ h ∈ gs, ∀ p ∈ h.2, altOK S e.t (rem l) a h.1 p = true) → ∀ U,
        Many (rd (grp Q S (count Q S l) gs U) q)
          (fun p => Good T (e :: l) b p ∧ p.board e.t = some a) := by
      intro hbt a gs
      induction gs with
      | nil => intro _ U; simpa [grp, rd] using Many.zero _
      | cons g gs ihp =>
        intro hall U
        obtain ⟨w, ps⟩ := g
        simp only [grp, force_eq]
        have h1 := rd_vadd (X := (count Q S l >>> (bt * w)) &&& (U &&& cA Q S ps))
          (Y := grp Q S (count Q S l) gs (U ^^^ (U &&& cA Q S ps))) (fun i hi => rd_top hQ hi) hq
        rcases rd_cA hSt hq ps with h0 | ⟨h0, ⟨i, path⟩, hp, s, hi, ha⟩
        · have h3 : rd ((count Q S l >>> (bt * w)) &&& (U &&& cA Q S ps)) q = 0 :=
            rd_land_zero (.inr (rd_land_zero (.inr h0)))
          exact (ihp (fun h hh => hall h (List.mem_cons_of_mem _ hh)) _).mono
            (Nat.le_trans h1 (by rw [h3, Nat.zero_add]; exact Nat.le_refl _)) fun _ h => h
        · have h2 : rd (grp Q S (count Q S l) gs (U ^^^ (U &&& cA Q S ps))) q = 0 := by
            apply grp_zero hQ hq
            have : rd U q &&& (BB - 1) = rd U q := by
              rw [show BB - 1 = 2 ^ 96 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_eq_of_lt (rd_lt U q)
            rw [rd_xor, rd_land, h0, this, Nat.xor_self]
          have h3 : rd ((count Q S l >>> (bt * w)) &&& (U &&& cA Q S ps)) q ≤
              rd (count Q S l) (q + w) := by
            rw [← rd_shift]; exact rd_land_le _ _ _
          have halt := hall _ List.mem_cons_self _ hp
          have hw : s.w = w := by
            simp only [altOK, hi, Bool.and_eq_true, beq_iff_eq] at halt; exact halt.1.1.1
          have hq' := next_lt hSt (List.mem_of_getElem? hi) hq ha
          rw [hw] at hq'
          obtain ⟨b', hI', hb1, hb2⟩ := deliver hT hS hc0 (hl l hc) hI hbt hi ha halt
          refine (ih _ b' hq' hI').mono (by omega) ?_
          rintro p ⟨g1, g2⟩
          refine ⟨⟨g1, fun z hz h => ?_⟩, ?_⟩
          · have h' : ∀ e' ∈ l, z ≠ e'.t := fun e' he' => h e' (List.mem_cons_of_mem _ he')
            rw [g2 z hz h', hb2 z (h e List.mem_cons_self) h']
          · rw [g2 _ tt hlt, hb1]
    simp only [count, force_eq]
    by_cases hbt : b e.t = none
    · have sum : ∀ gs : List (Piece × List (Nat × List (Nat × List Sq))), (gs.map (·.1)).Nodup →
          (∀ g ∈ gs, ∀ h ∈ g.2, ∀ p ∈ h.2, altOK S e.t (rem l) g.1 h.1 p = true) → ∀ U,
          Many (rd (sumG Q S (count Q S l) U gs) q) (fun p => Good T (e :: l) b p ∧
            (p.board e.t = none ∨ ∃ a ∈ gs.map (·.1), p.board e.t = some a)) := by
        intro gs
        induction gs with
        | nil =>
          intro _ _ U
          refine stay.mono (Nat.le_refl _) ?_
          rintro p ⟨h1, h2⟩
          exact ⟨h1, .inl (h2.trans hbt)⟩
        | cons g gs ihg =>
          intro hnd hall U
          rw [List.map_cons, List.nodup_cons] at hnd
          have h1 := rd_vadd (X := grp Q S (count Q S l) g.2 U)
            (Y := sumG Q S (count Q S l) U gs) (fun i hi => rd_top hQ hi) hq
          have m1 := come hbt g.1 g.2 (hall g List.mem_cons_self) U
          have m2 := ihg hnd.2 (fun g' hg' => hall g' (List.mem_cons_of_mem _ hg')) U
          refine (m1.add (S := fun p => Good T (e :: l) b p ∧ (p.board e.t = none ∨
            ∃ a ∈ (g :: gs).map (·.1), p.board e.t = some a)) m2 ?_ ?_ ?_).mono h1 fun _ h => h
          · rintro p ⟨-, h⟩ ⟨-, h' | ⟨a, ha, h'⟩⟩
            · rw [h] at h'; cases h'
            · rw [h] at h'; cases h'; exact hnd.1 ha
          · rintro p ⟨h, h'⟩
            exact ⟨h, .inr ⟨g.1, by simp, h'⟩⟩
          · rintro p ⟨h, h' | ⟨a, ha, h'⟩⟩
            · exact ⟨h, .inl h'⟩
            · exact ⟨h, .inr ⟨a, by rw [List.map_cons]; exact List.mem_cons_of_mem _ ha, h'⟩⟩
      exact (sum e.gs hnd halt _).mono (Nat.le_refl _) fun _ h => h.1
    · -- the man of the stock that starts here has not been used
      have hU : rd (mU Q e.own) q = 0 := by
        have hr := hI.rest e List.mem_cons_self
        rw [cont, hown] at hr
        cases ho : e.own with
        | none => rw [ho] at hr; exact (hbt hr).elim
        | some s =>
          rw [ho] at hr
          have hs : s ∈ S := List.mem_of_find?_eq_some (hown.trans ho)
          cases hu : used s q with
          | true => simp only [hu, ite_true] at hr; exact (hbt hr).elim
          | false => exact rd_mU hSt hs hq hu
      have sum : ∀ gs : List (Piece × List (Nat × List (Nat × List Sq))),
          rd (sumG Q S (count Q S l) (mU Q e.own) gs) q ≤ rd (count Q S l) q := by
        intro gs
        induction gs with
        | nil => exact Nat.le_refl _
        | cons g gs ihg =>
          have h1 := rd_vadd (X := grp Q S (count Q S l) g.2 (mU Q e.own))
            (Y := sumG Q S (count Q S l) (mU Q e.own) gs) (fun i hi => rd_top hQ hi) hq
          rw [grp_zero hQ hq _ _ hU] at h1
          simp only [sumG]; omega
      exact stay.mono (sum _) fun _ h => h.1

end Chess.Low
