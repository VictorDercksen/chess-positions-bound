import ChessBound.LowTempo

/-!
# The decision graph

The squares are decided one after the other. A node is a level (the list of squares not yet
decided) and the set of waiting men that are still on their waiting squares, coded as a
number `U`. An edge leaves the next square as it is or brings a waiting man there.
A certificate gives for each level a table of nodes with a number of positions for each
node, and for each node its edges; the kernel checks that no number is larger than the sum
over the edges.
-/

namespace Chess.Low

/-! ## Families with an injective numbering -/

def Many (n : Nat) (P : Position → Prop) : Prop :=
  ∃ g : Fin n → Position, (∀ i j, g i = g j → i = j) ∧ ∀ i, P (g i)

theorem Many.zero (P : Position → Prop) : Many 0 P :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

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
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp only [hi, hj, dite_true, dite_false] at e
    · have := h1 _ _ e; simp only [Fin.mk.injEq] at this; exact Fin.ext this
    · exact (hd _ (h2 _) (e ▸ h2' _)).elim
    · exact (hd _ (h2 _) (e ▸ h2' _)).elim
    · have := h1' _ _ e; simp only [Fin.mk.injEq] at this; apply Fin.ext; omega
  · intro i
    by_cases hi : i.val < n <;> simp only [hi, dite_true, dite_false]
    · exact hP _ (h2 _)
    · exact hQ _ (h2' _)

/-! ## Numbers as tables -/

/-- `f n`, but the kernel first computes the numeral `n`. -/
noncomputable def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

theorem raw_mod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem raw_div (a b : Nat) : Nat.div a b = a / b := rfl
theorem raw_mul (a b : Nat) : Nat.mul a b = a * b := rfl
theorem raw_sub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem raw_add (a b : Nat) : Nat.add a b = a + b := rfl
theorem raw_pow (a b : Nat) : Nat.pow a b = a ^ b := rfl
theorem raw_shr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem raw_land (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem raw_xor (a b : Nat) : Nat.xor a b = a ^^^ b := rfl

theorem bif_beq {α : Type} (a b : Nat) (x y : α) :
    (bif Nat.beq a b then x else y) = if a = b then x else y := by
  cases h : Nat.beq a b with
  | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]; rfl
  | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]; rfl

/-- Entry `p` of a table whose entries have `w` bits. -/
def fld (w V p : Nat) : Nat := (V >>> (w * p)) % 2 ^ w

theorem fld_app {w x : Nat} (hx : x < 2 ^ w) (y p : Nat) :
    fld w (x + y <<< w) p = if p = 0 then x else fld w y (p - 1) := by
  split
  · subst_vars
    simp only [fld, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [fld, Nat.add_sub_cancel]
    rw [Nat.mul_succ, Nat.add_comm (w * p), Nat.shiftRight_add]
    congr 2
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- `f` holds for the `n` entries of `V`, each with some entry of `E` (width `we`). This
function and the next ones are written with recursors and plain operations on `Nat`, because
the kernel needs fewer steps for them; the equations below give the usual form. -/
noncomputable def chk (f : Nat → Nat → Bool) (w we : Nat) (d : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false)
    (fun _ ih n V E => bif Nat.beq n 1 then f V E
      else force (Nat.div n 2) fun m => force (Nat.mul w m) fun a => force (Nat.mul we m) fun b =>
        (force (Nat.mod V (Nat.pow 2 a)) fun V0 => force (Nat.mod E (Nat.pow 2 b)) fun E0 =>
          ih m V0 E0) &&
        force (Nat.shiftRight V a) fun V1 => force (Nat.shiftRight E b) fun E1 =>
          ih (Nat.sub n m) V1 E1) d

theorem chk_succ (f : Nat → Nat → Bool) (w we d n V E : Nat) : chk f w we (d + 1) n V E =
    if n = 1 then f V E
    else chk f w we d (n / 2) (V % 2 ^ (w * (n / 2))) (E % 2 ^ (we * (n / 2))) &&
      chk f w we d (n - n / 2) (V >>> (w * (n / 2))) (E >>> (we * (n / 2))) := by
  unfold chk
  simp only [force_eq, bif_beq, raw_mod, raw_div, raw_mul, raw_sub, raw_pow, raw_shr]

theorem chk_sound {f : Nat → Nat → Bool} {w we : Nat} : ∀ {d n V E : Nat}, V < 2 ^ (w * n) →
    chk f w we d n V E = true → ∀ p, p < n → ∃ e, f (fld w V p) e = true
  | 0, _, _, _, _, h, _, _ => by cases h
  | d + 1, n, V, E, hV, h, p, hp => by
    rw [chk_succ] at h
    split at h
    · subst_vars
      obtain rfl : p = 0 := by omega
      refine ⟨E, ?_⟩
      simp only [fld, Nat.mul_zero, Nat.shiftRight_zero]
      rw [Nat.mul_one] at hV
      rwa [Nat.mod_eq_of_lt hV]
    · rw [Bool.and_eq_true] at h
      by_cases hm : p < n / 2
      · obtain ⟨e, he⟩ := chk_sound (Nat.mod_lt _ (Nat.two_pow_pos _)) h.1 p hm
        refine ⟨e, ?_⟩
        rw [← he]; congr 1
        simp only [fld]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        by_cases hi : i < w
        · have : w * p + i < w * (n / 2) := by
            have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hm)
            rw [Nat.mul_succ] at this; omega
          simp [this]
        · simp [hi]
      · have h1 : V >>> (w * (n / 2)) < 2 ^ (w * (n - n / 2)) := by
          rw [Nat.shiftRight_eq_div_pow]
          apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, ← Nat.mul_add]
          rwa [show n / 2 + (n - n / 2) = n by omega]
        obtain ⟨e, he⟩ := chk_sound h1 h.2 (p - n / 2) (by omega)
        refine ⟨e, ?_⟩
        rw [← he]; congr 1
        simp only [fld]
        rw [← Nat.shiftRight_add, ← Nat.mul_add]
        rw [show n / 2 + (p - n / 2) = p by omega]

theorem fld_big {w V n p : Nat} (hV : V < 2 ^ (w * n)) (hp : n ≤ p) : fld w V p = 0 := by
  have : V >>> (w * p) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hV
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hp)))
  simp [fld, this]

/-! ## Waiting men -/

/-- A waiting man: its number, its square and what it is. -/
structure Tok where
  id : Nat
  pos : Sq
  man : Piece
  deriving DecidableEq

/-- Different men have different numbers. (Two men may have the same waiting square, if they
are never there together.) -/
def toksOK (T : Tmp) (K : List Tok) : Bool :=
  K.all fun k => !T.sq k.pos && nk k.man.color k.man.kind k.pos &&
    (!T.av k.pos || k.man != ⟨.black, .rook⟩) &&
    K.all fun k' => k == k' || k.id != k'.id

/-- What stands on a square that is not yet decided. -/
def cont (K : List Tok) (U : Nat) (z : Sq) : Option Piece :=
  (K.find? fun k => U.testBit k.id && k.pos == z).map (·.man)

theorem toks_mem {T : Tmp} {K : List Tok} (h : toksOK T K = true) {k : Tok} (hk : k ∈ K) :
    T.sq k.pos = false ∧ nk k.man.color k.man.kind k.pos = true ∧
      (∀ k' ∈ K, k = k' ∨ k.id ≠ k'.id) ∧ (T.av k.pos = true → k.man ≠ ⟨.black, .rook⟩) := by
  simp only [toksOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  have := h k hk
  exact ⟨this.1.1.1, this.1.1.2, this.2, fun e => this.1.2.resolve_left (by simp [e])⟩

theorem cont_none {K : List Tok} {U : Nat} {z : Sq}
    (h : ∀ k ∈ K, k.pos = z → U.testBit k.id = false) : cont K U z = none := by
  simp only [cont, Option.map_eq_none_iff, List.find?_eq_none, Bool.and_eq_true, beq_iff_eq,
    not_and]
  intro k hk h1 h2
  rw [h k hk h2] at h1; cases h1

theorem cont_some {T : Tmp} {K : List Tok} (hK : toksOK T K = true) {U : Nat} {k : Tok} (hk : k ∈ K)
    (hU : U.testBit k.id = true) (h : ∀ k' ∈ K, k'.pos = k.pos → k'.id ≠ k.id → U.testBit k'.id = false) :
    cont K U k.pos = some k.man := by
  simp only [cont]
  cases hf : K.find? fun k' => U.testBit k'.id && k'.pos == k.pos with
  | none => have := List.find?_eq_none.mp hf k hk; simp [hU] at this
  | some k' =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rcases (toks_mem hK hk).2.2.1 k' h1 with rfl | e
    · rfl
    · rw [h k' h1 h2.2 (Ne.symm e)] at h2; cases h2.1

theorem cont_mem {K : List Tok} {U : Nat} {z : Sq} {p : Piece} (h : cont K U z = some p) :
    ∃ k ∈ K, k.pos = z ∧ k.man = p := by
  simp only [cont, Option.map_eq_some_iff] at h
  obtain ⟨k, h1, h2⟩ := h
  have h3 := List.find?_some h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨k, List.mem_of_find?_eq_some h1, h3.2, h2⟩

theorem cont_congr {K : List Tok} {U U' : Nat} {z : Sq}
    (h : ∀ k ∈ K, k.pos = z → U.testBit k.id = U'.testBit k.id) : cont K U z = cont K U' z := by
  simp only [cont]
  induction K with
  | nil => rfl
  | cons k K ih =>
    have ih := ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    simp only [List.find?_cons]
    by_cases hz : k.pos = z
    · rw [h k List.mem_cons_self hz]
      split
      · rfl
      · exact ih
    · simp only [Bool.and_false, (by simpa using hz : (k.pos == z) = false)]
      exact ih

/-- The man number `r` gets the waiting square `y`. -/
def move (K : List Tok) (r : Nat) (y : Sq) : List Tok :=
  K.map fun k => if k.id == r then { k with pos := y } else k

theorem cont_move {K : List Tok} {r : Nat} {y : Sq} {U : Nat} {z : Sq}
    (h : U.testBit r = false ∨ (z ≠ y ∧ ∀ k ∈ K, k.id = r → k.pos ≠ z)) :
    cont (move K r y) U z = cont K U z := by
  simp only [cont, move]
  induction K with
  | nil => rfl
  | cons k K ih =>
    have ih := ih (h.imp_right fun h => ⟨h.1, fun k' hk' => h.2 k' (List.mem_cons_of_mem _ hk')⟩)
    simp only [List.map_cons, List.find?_cons]
    by_cases hr : k.id = r
    · have e1 : (k.id == r) = true := by simp [hr]
      simp only [e1, ite_true]
      have e2 : (U.testBit k.id && y == z) = false := by
        rcases h with h | h
        · simp [hr, h]
        · simp [Ne.symm h.1]
      have e3 : (U.testBit k.id && k.pos == z) = false := by
        rcases h with h | h
        · simp [hr, h]
        · simp [h.2 k List.mem_cons_self hr]
      rw [e2, e3]; exact ih
    · have e1 : (k.id == r) = false := by simp [hr]
      simp only [e1, Bool.false_eq_true, ite_false]
      split
      · rfl
      · exact ih

/-! ## Invariant -/

/-- `l` is the list of squares not yet decided; `SB` is a condition for the safety of the kings. -/
structure Inv (SB : Board → Prop) (T : Tmp) (K : List Tok) (l : List Sq) (U : Nat) (b : Board) :
    Prop where
  safe : SB b
  free : Free T b
  rest : ∀ z ∈ l, b z = cont K U z
  reach : R T b
  av : ∀ z, T.av z = true → T.sq z = false → z ∉ l → b z ≠ some ⟨.black, .rook⟩

/-- The four images are reachable, no black rook stands on the special squares, the white
tempo rook is on one of its squares, and the kings are at home. -/
def Fine (T : Tmp) (p : Position) : Prop :=
  Rch p ∧ p.ep = none ∧ (∀ z, T.av z = true → T.sq z = false → p.board z ≠ some ⟨.black, .rook⟩) ∧
    (∃ u, p.board (T.w u) = some ⟨.white, .rook⟩) ∧
    p.board 7 = some ⟨.white, .king⟩ ∧ (∀ z, p.board z = some ⟨.white, .king⟩ → z = 7) ∧
    (∀ z, p.board z = some ⟨.black, .king⟩ → z = 56) ∧ p.board 56 = some ⟨.black, .king⟩

/-- Equal to `b` on the squares already decided. -/
def Good (T : Tmp) (l : List Sq) (b : Board) (p : Position) : Prop :=
  Fine T p ∧ ∀ z, T.sq z = false → z ∉ l → p.board z = b z

/-- The numbers in the table `V` are right: entry = node (32 bits) and number (112 bits). -/
def Right (SB : Board → Prop) (T : Tmp) (K : List Tok) (l : List Sq) (V : Nat) : Prop :=
  ∀ p b, Inv SB T K l (fld 144 V p % 2 ^ 32) b → Many (fld 144 V p >>> 32) (Good T l b)

/-! ## The check of one level -/

/-- A way to bring a man to the next square: the place of the man in the list, the men that
must be gone, other men that must be there, and the squares on which he stops. -/
structure Hop where
  i : Nat
  gone : Nat
  here : Nat
  path : List Nat

/-- What the kernel needs from a hop: the bits to test, their values plus one, the man. -/
def ent (K : List Tok) (h : Hop) : Nat :=
  match K[h.i]? with
  | none => 0
  | some k => (h.gone ||| h.here ||| 2 ^ k.id) + (((h.here ||| 2 ^ k.id) + 1) +
      (2 ^ k.id) <<< 36) <<< 36

def shl (x w : Nat) : Nat := x <<< w

def tab (K : List Tok) : List Hop → Nat
  | [] => 0
  | h :: l => ent K h + shl (tab K l) 108

/-- Reading through a block of 64 entries. The kernel remembers the blocks, so that it does
not copy the long number for each entry. -/
theorem fld_block (V p : Nat) : fld 144 (fld 9216 V (p / 64)) (p % 64) = fld 144 V p := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [fld, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 144
  · have h1 : 144 * (p % 64) + i < 9216 := by have := Nat.mod_lt p (show 0 < 64 by decide); omega
    have h2 : 9216 * (p / 64) + (144 * (p % 64) + i) = 144 * p + i := by
      have := Nat.div_add_mod p 64; omega
    simp [hi, h1, h2]
  · simp [hi]

/-- The number of node `N` in the next table, if entry `p` is this node. -/
noncomputable def look (V p N : Nat) : Nat :=
  force (Nat.div p 64) fun i =>
    force (Nat.mod (Nat.shiftRight V (Nat.mul 9216 i)) (Nat.pow 2 9216)) fun B =>
      force (Nat.mod (Nat.shiftRight B (Nat.mul 144 (Nat.mod p 64))) (Nat.pow 2 144)) fun x =>
        bif Nat.beq (Nat.mod x (Nat.pow 2 32)) N then Nat.shiftRight x 32 else 0

theorem look_eq (V p N : Nat) :
    look V p N = if fld 144 V p % 2 ^ 32 = N then fld 144 V p >>> 32 else 0 := by
  rw [← fld_block]
  simp only [look, force_eq, bif_beq, raw_mod, raw_mul, raw_pow, raw_shr, raw_div, fld]
  rfl

/-- Adds the numbers of the edges; each edge has 18 bits: 6 for the hop, 12 for the next node. -/
noncomputable def sumE (V M U v : Nat) (tabs : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ acc => Nat.ble v acc)
    (fun tb _ ih E acc =>
      force (Nat.mod E (Nat.pow 2 18)) fun c => force (Nat.shiftRight E 18) fun E' =>
        bif Nat.beq c 0 then ih E' acc
        else force (Nat.mod (Nat.shiftRight tb (Nat.mul 108 (Nat.sub (Nat.mod c 64) 1)))
            (Nat.pow 2 108)) fun r => force (Nat.shiftRight r 36) fun r' =>
          bif Nat.beq (Nat.succ (Nat.land U (Nat.mod r (Nat.pow 2 36)))) (Nat.mod r' (Nat.pow 2 36))
          then force (Nat.add acc (look V (Nat.div c 64)
            (Nat.land (Nat.xor U (Nat.shiftRight r' 36)) M))) fun acc' => ih E' acc'
          else ih E' acc) tabs

theorem sumE_cons (V M U v tb : Nat) (l : List Nat) (E acc : Nat) : sumE V M U v (tb :: l) E acc =
    if E % 2 ^ 18 = 0 then sumE V M U v l (E >>> 18) acc
    else if (U &&& (fld 108 tb (E % 2 ^ 18 % 64 - 1) % 2 ^ 36)) + 1 =
        (fld 108 tb (E % 2 ^ 18 % 64 - 1) >>> 36) % 2 ^ 36 then
      sumE V M U v l (E >>> 18) (acc + look V (E % 2 ^ 18 / 64)
        ((U ^^^ (fld 108 tb (E % 2 ^ 18 % 64 - 1) >>> 36) >>> 36) &&& M))
    else sumE V M U v l (E >>> 18) acc := by
  unfold sumE
  simp only [force_eq, bif_beq, raw_mod, raw_div, raw_mul, raw_sub, raw_add, raw_pow, raw_shr,
    raw_land, raw_xor, fld, Nat.succ_eq_add_one]

/-- One of the ways to clear the square is free: the men in the mask are gone, except the one
with bit `rb`. -/
def clear (U rb : Nat) : List Nat → Bool
  | [] => false
  | m :: l => Nat.beq (Nat.land U m) rb || clear U rb l

/-- `ow` has the bits of the men that wait on the square of this level. If one of them is there
and cannot move away, he stays for ever. `st` allows to leave the square as it is. -/
noncomputable def nodeOK (V M ow rb : Nat) (rl : List Nat) (st : Bool) (tabs : List Nat)
    (e E : Nat) : Bool :=
  force (Nat.mod e (Nat.pow 2 32)) fun U => force (Nat.shiftRight e 32) fun v =>
    bif Nat.beq (Nat.land U ow) 0 || clear U rb rl then
      force (bif st then look V (Nat.mod E 4096) (Nat.land U M) else 0) fun s =>
        force (Nat.shiftRight E 12) fun E1 => sumE V M U v tabs E1 s
    else Nat.ble v (bif st then look V (Nat.mod E 4096) (Nat.land (Nat.xor U (Nat.land U ow)) M) else 0)

/-- Meaning of a hop: from every board of the node the man can be brought to `t`. -/
def Works (SB SB' : Board → Prop) (T : Tmp) (K : List Tok) (t : Sq) (l : List Sq) (a : Piece)
    (h : Hop) : Prop :=
  ∀ k, K[h.i]? = some k → ∀ U b, Inv SB T K (t :: l) U b → b t = none →
    U &&& (h.gone ||| h.here ||| 2 ^ k.id) = h.here ||| 2 ^ k.id →
    ∃ b', Inv SB' T K l (U ^^^ 2 ^ k.id) b' ∧ b' t = some a ∧
      ∀ z, z ≠ t → z ∉ l → b' z = b z

def entsOK (K : List Tok) (h : Hop) : Bool :=
  match K[h.i]? with
  | none => false
  | some k => decide (k.id < 32) && decide (h.gone < 2 ^ 32) && decide (h.here < 2 ^ 32)

theorem ent_parts {K : List Tok} {h : Hop} (ho : entsOK K h = true) :
    ∃ k, K[h.i]? = some k ∧ ent K h < 2 ^ 108 ∧
      ent K h % 2 ^ 36 = h.gone ||| h.here ||| 2 ^ k.id ∧
      (ent K h >>> 36) % 2 ^ 36 = (h.here ||| 2 ^ k.id) + 1 ∧ (ent K h >>> 36) >>> 36 = 2 ^ k.id := by
  simp only [entsOK] at ho
  split at ho
  · cases ho
  · rename_i k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨h1, h2⟩, h3⟩ := ho
    have h4 : 2 ^ k.id < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h1
    have h5 : h.here ||| 2 ^ k.id < 2 ^ 32 := Nat.or_lt_two_pow h3 h4
    have h6 : h.gone ||| h.here ||| 2 ^ k.id < 2 ^ 32 := Nat.or_lt_two_pow (Nat.or_lt_two_pow h2 h3) h4
    refine ⟨k, hk, ?_⟩
    simp only [ent, hk, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    generalize h.gone ||| h.here ||| 2 ^ k.id = x at *
    generalize h.here ||| 2 ^ k.id = y at *
    generalize 2 ^ k.id = z at *
    simp only [Nat.reducePow] at *
    omega

theorem fld_tab {K : List Tok} {hs : List Hop} (ho : ∀ h ∈ hs, entsOK K h = true) (n : Nat) :
    fld 108 (tab K hs) n = 0 ∨ ∃ h ∈ hs, fld 108 (tab K hs) n = ent K h := by
  induction hs generalizing n with
  | nil => exact .inl (by simp only [tab, fld, Nat.zero_shiftRight, Nat.zero_mod])
  | cons h hs ih =>
    obtain ⟨k, -, h1, -⟩ := ent_parts (ho h List.mem_cons_self)
    simp only [tab, shl]
    rw [fld_app h1]
    split
    · exact .inr ⟨h, List.mem_cons_self, rfl⟩
    · rcases ih (fun h' hh => ho h' (List.mem_cons_of_mem _ hh)) (n - 1) with e | ⟨h', hh, e⟩
      · exact .inl e
      · exact .inr ⟨h', List.mem_cons_of_mem _ hh, e⟩

/-- The bits in `M` are enough for the squares in `l`. -/
def maskOK (K : List Tok) (l : List Sq) (M : Nat) : Bool :=
  K.all fun k => !l.contains k.pos || M.testBit k.id

theorem Inv.mask {SB : Board → Prop} {T : Tmp} {K : List Tok} {l : List Sq} {U M : Nat} {b : Board}
    (hM : maskOK K l M = true) (h : Inv SB T K l U b) : Inv SB T K l (U &&& M) b := by
  refine ⟨h.safe, h.free, fun z hz => ?_, h.reach, h.av⟩
  rw [h.rest z hz]
  apply cont_congr
  intro k hk hkz
  simp only [maskOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hM
  have := hM k hk
  rw [hkz] at this
  have h' : l.contains z = true := by simpa using hz
  simp only [h', Bool.true_eq_false, false_or] at this
  simp [Nat.testBit_and, this]

theorem look_many {SB : Board → Prop} {T : Tmp} {K : List Tok} {l : List Sq} {V p N : Nat}
    {b : Board} (hV : Right SB T K l V) (hI : Inv SB T K l N b) :
    Many (look V p N) (Good T l b) := by
  rw [look_eq]
  split
  · rename_i h
    subst h
    exact hV p b hI
  · exact Many.zero _

theorem sumE_sound {SB SB' : Board → Prop} {T : Tmp} {K : List Tok} {t : Sq} {l : List Sq}
    {V M U v : Nat} {b : Board} (tt : T.sq t = false) (tl : t ∉ l) (hV : Right SB' T K l V)
    (hM : maskOK K l M = true) (hI : Inv SB T K (t :: l) U b) (hbt : b t = none) :
    ∀ (gs : List (Piece × List Hop)) (E acc : Nat) (done : List Piece),
      (∀ g ∈ gs, g.1 ∉ done) → (gs.map (·.1)).Nodup →
      (∀ g ∈ gs, ∀ h ∈ g.2, entsOK K h = true ∧ Works SB SB' T K t l g.1 h) →
      Many acc (fun p => Good T (t :: l) b p ∧
        (p.board t = none ∨ ∃ a ∈ done, p.board t = some a)) →
      sumE V M U v (gs.map fun g => tab K g.2) E acc = true → Many v (Good T (t :: l) b)
  | [], E, acc, done, _, _, _, hacc, h => by
    rw [List.map_nil] at h
    exact hacc.mono (Nat.le_of_ble_eq_true h) fun _ h => h.1
  | g :: gs, E, acc, done, hd, hn, hw, hacc, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hd' : ∀ g' ∈ gs, g'.1 ∉ g.1 :: done := by
      intro g' hg' hm
      rcases List.mem_cons.mp hm with e | hm
      · exact hn.1 (e ▸ List.mem_map_of_mem hg')
      · exact hd g' (List.mem_cons_of_mem _ hg') hm
    have hw' := fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')
    have hacc' : Many acc (fun p => Good T (t :: l) b p ∧
        (p.board t = none ∨ ∃ a ∈ g.1 :: done, p.board t = some a)) := by
      refine hacc.mono (Nat.le_refl _) ?_
      rintro p ⟨h1, h2 | ⟨a, ha, h2⟩⟩
      · exact ⟨h1, .inl h2⟩
      · exact ⟨h1, .inr ⟨a, List.mem_cons_of_mem _ ha, h2⟩⟩
    rw [List.map_cons, sumE_cons] at h
    split at h
    · exact sumE_sound tt tl hV hM hI hbt gs _ _ _ hd' hn.2 hw' hacc' h
    · split at h
      · rename_i h1
        refine sumE_sound tt tl hV hM hI hbt gs _ _ _ hd' hn.2 hw' ?_ h
        rcases fld_tab (fun h' hh => (hw g List.mem_cons_self h' hh).1)
          (E % 2 ^ 18 % 64 - 1) with e | ⟨h', hh, e⟩
        · rw [e] at h1; simp at h1
        · obtain ⟨ho, hW⟩ := hw g List.mem_cons_self h' hh
          obtain ⟨k, hk, -, e1, e2, e3⟩ := ent_parts ho
          rw [e] at h1 ⊢
          rw [e1, e2] at h1
          rw [e3]
          obtain ⟨b', hI', hb1, hb2⟩ := hW k hk U b hI hbt (Nat.succ.inj h1)
          have m1 := look_many (p := E % 2 ^ 18 / 64) hV (hI'.mask hM)
          refine hacc.add (m1.mono (Nat.le_refl _)
            (Q := fun p => Good T (t :: l) b p ∧ p.board t = some g.1) ?_) ?_ ?_ ?_
          · rintro p ⟨g1, g2⟩
            refine ⟨⟨g1, fun z hz h => ?_⟩, ?_⟩
            · have hz1 : z ≠ t := fun e => h (e ▸ List.mem_cons_self)
              have hz2 : z ∉ l := fun e => h (List.mem_cons_of_mem _ e)
              rw [g2 z hz hz2, hb2 z hz1 hz2]
            · rw [g2 t tt tl, hb1]
          · rintro p ⟨-, h | ⟨a, ha, h⟩⟩ ⟨-, h'⟩
            · rw [h] at h'; cases h'
            · rw [h] at h'; cases h'; exact hd g List.mem_cons_self ha
          · rintro p ⟨h1, h2 | ⟨a, ha, h2⟩⟩
            · exact ⟨h1, .inl h2⟩
            · exact ⟨h1, .inr ⟨a, List.mem_cons_of_mem _ ha, h2⟩⟩
          · rintro p ⟨h1, h2⟩
            exact ⟨h1, .inr ⟨g.1, List.mem_cons_self, h2⟩⟩
      · exact sumE_sound tt tl hV hM hI hbt gs _ _ _ hd' hn.2 hw' hacc' h

/-- Computes the tables once. -/
noncomputable def withTabs (K : List Tok) : List (Piece × List Hop) → (List Nat → Bool) → Bool
  | [], f => f []
  | g :: gs, f => force (tab K g.2) fun n => withTabs K gs fun l => f (n :: l)

theorem withTabs_eq (K : List Tok) : ∀ (gs : List (Piece × List Hop)) (f : List Nat → Bool),
    withTabs K gs f = f (gs.map fun g => tab K g.2)
  | [], _ => rfl
  | g :: gs, f => by simp only [withTabs, force_eq, withTabs_eq K gs, List.map_cons]

/-- The check of a table `V` with `n` entries and edges `E` against the next table `V'`. -/
noncomputable def tableOK (K : List Tok) (gs : List (Piece × List Hop)) (M ow rb : Nat) (rl : List Nat) (st : Bool)
    (n V E V' : Nat) : Bool :=
  withTabs K gs fun tabs =>
    Nat.beq (V >>> (144 * n)) 0 &&
    chk (nodeOK V' M ow rb rl st tabs) 144 (12 + 18 * gs.length) 13 n V E

/-- The conditions on the masks of a level; `K'` are the men after the level. -/
def lineOK (T : Tmp) (K K' : List Tok) (t : Sq) (l : List Sq) (gs : List (Piece × List Hop))
    (M ow : Nat) : Bool :=
  !T.sq t && !l.contains t && decide (gs.map (·.1)).Nodup && maskOK K' l M &&
  (K.all fun k => k.pos != t || ow.testBit k.id) &&
  (gs.all fun g => g.2.all (entsOK K')) && gs.all fun g => !T.av t || g.1 != ⟨.black, .rook⟩

theorem line_av {T : Tmp} {K K' : List Tok} {t : Sq} {l : List Sq} {gs : List (Piece × List Hop)}
    {M ow : Nat} (h1 : lineOK T K K' t l gs M ow = true) :
    ∀ g ∈ gs, T.av t = true → g.1 ≠ ⟨.black, .rook⟩ := by
  simp only [lineOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    Bool.not_eq_true'] at h1
  exact fun g hg e => (h1.2 g hg).resolve_left (by simp [e])

/-- Only men that wait on `t` have a bit in `ow`. -/
def owOK (K : List Tok) (t : Sq) (ow : Nat) : Bool :=
  K.all fun k => !ow.testBit k.id || k.pos == t

/-- The square can be cleared: the man on it moves to another square. -/
def Clears (SB : Board → Prop) (T : Tmp) (K K' : List Tok) (t : Sq) (l : List Sq) (rb m : Nat) : Prop :=
  ∀ U b, Inv SB T K (t :: l) U b → U &&& m = rb →
    ∃ b', Inv SB T K' (t :: l) U b' ∧ b' t = none ∧ ∀ z, z ∉ t :: l → b' z = b z

theorem clear_mem {U rb : Nat} : ∀ {l : List Nat}, clear U rb l = true → ∃ m ∈ l, U &&& m = rb
  | [], h => by cases h
  | m :: l, h => by
    simp only [clear, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨m, List.mem_cons_self, Nat.eq_of_beq_eq_true h⟩
    · obtain ⟨m', h1, h2⟩ := clear_mem h
      exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩

/-- The content of the next square, if it stays, is allowed. -/
theorem Inv.av_tail {SB : Board → Prop} {T : Tmp} {K : List Tok} (hK : toksOK T K = true) {t : Sq}
    {l : List Sq} {U : Nat} {b : Board} (hI : Inv SB T K (t :: l) U b) :
    ∀ z, T.av z = true → T.sq z = false → z ∉ l → b z ≠ some ⟨.black, .rook⟩ := by
  intro z h1 h2 h3 h4
  by_cases hz : z = t
  · subst hz
    rw [hI.rest z List.mem_cons_self] at h4
    obtain ⟨k, hk, e1, e2⟩ := cont_mem h4
    exact (toks_mem hK hk).2.2.2 (e1 ▸ h1) e2
  · exact hI.av z h1 h2 (by simp [hz, h3]) h4

theorem level {SB SB' : Board → Prop} {T : Tmp} {K K' : List Tok} {t : Sq} {l : List Sq}
    {gs : List (Piece × List Hop)} {M ow rb n V E V' : Nat} {rl : List Nat} {st : Bool}
    (hKK : toksOK T K = true)
    (h1 : lineOK T K K' t l gs M ow = true) (h2 : tableOK K' gs M ow rb rl st n V E V' = true)
    (hw : ∀ g ∈ gs, ∀ h ∈ g.2, Works SB SB' T K' t l g.1 h)
    (hK : ∀ U z, U &&& ow = 0 → cont K' U z = cont K U z)
    (hr : ∀ m ∈ rl, Clears SB T K K' t l rb m)
    (hs : st = true → ∀ U b, Inv SB T K' (t :: l) U b → Inv SB' T K' l U b)
    (hs' : ∀ b, SB b → SB' b ∨ st = false)
    (hfro : ∀ U z, z ≠ t → cont K U z = cont K (U ^^^ (U &&& ow)) z)
    (hV : Right SB' T K' l V') : Right SB T K (t :: l) V := by
  simp only [lineOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h1
  obtain ⟨⟨⟨⟨⟨⟨tt, tl⟩, hn⟩, hM⟩, how⟩, he⟩, -⟩ := h1
  have tl : t ∉ l := by simpa using tl
  simp only [tableOK, withTabs_eq, Bool.and_eq_true] at h2
  obtain ⟨h3, h4⟩ := h2
  have h3 : V < 2 ^ (144 * n) := by
    have := Nat.eq_of_beq_eq_true h3
    rw [Nat.shiftRight_eq_div_pow] at this
    exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) this
  intro p b hI
  by_cases hp : n ≤ p
  · rw [fld_big h3 hp]; simpa using Many.zero _
  obtain ⟨x, hx⟩ := chk_sound h3 h4 p (by omega)
  generalize fld 144 V p = e at *
  simp only [nodeOK, force_eq, raw_mod, raw_pow, raw_shr, raw_land, raw_xor] at hx
  generalize e % 2 ^ 32 = U at *
  have stay : ∀ N b, Inv SB' T K' l N b → Many (look V' (x % 4096) (N &&& M))
      (fun p => Good T (t :: l) b p ∧ p.board t = b t) := by
    intro N b hI'
    refine (look_many hV (hI'.mask hM)).mono (Nat.le_refl _) ?_
    rintro p ⟨g1, g2⟩
    exact ⟨⟨g1, fun z hz h => g2 z hz fun h' => h (List.mem_cons_of_mem _ h')⟩, g2 t tt tl⟩
  have key : ∀ b', Inv SB T K' (t :: l) U b' → b' t = none →
      sumE V' M U (e >>> 32) (gs.map fun g => tab K' g.2) (x >>> 12)
        (bif st then look V' (x % 4096) (U &&& M) else 0) = true →
      Many (e >>> 32) (Good T (t :: l) b') := by
    intro b' hI' hbt hx
    refine sumE_sound tt tl hV hM hI' hbt gs _ _ [] (by simp) hn
      (fun g hg h hh => ⟨he g hg h hh, hw g hg h hh⟩) ?_ hx
    cases hst : st with
    | false => exact Many.zero _
    | true =>
      refine (stay U b' (hs hst _ _ hI')).mono (Nat.le_refl _) ?_
      rintro p ⟨g1, g2⟩
      exact ⟨g1, .inl (g2.trans hbt)⟩
  cases hc : (Nat.beq (U &&& ow) 0 || clear U rb rl) with
  | true =>
    rw [hc, Bool.cond_true] at hx
    rw [Bool.or_eq_true] at hc
    rcases hc with h5 | h5
    · have h5 := Nat.eq_of_beq_eq_true h5
      have hbt : b t = none := by
        rw [hI.rest t List.mem_cons_self]
        apply cont_none
        intro k hk hkt
        have h6 : ow.testBit k.id = true := (how k hk).resolve_left fun h => h hkt
        have := congrArg (fun y => Nat.testBit y k.id) h5
        simpa [Nat.testBit_and, h6] using this
      exact key b ⟨hI.safe, hI.free, fun z hz => (hI.rest z hz).trans (hK U z h5).symm, hI.reach, hI.av⟩
        hbt hx
    · obtain ⟨m, hm, h6⟩ := clear_mem h5
      obtain ⟨b', hI', hbt, hbb⟩ := hr m hm U b hI h6
      refine (key b' hI' hbt hx).mono (Nat.le_refl _) ?_
      rintro p ⟨g1, g2⟩
      exact ⟨g1, fun z hz h => (g2 z hz h).trans (hbb z h)⟩
  | false =>
    rw [hc, Bool.cond_false] at hx
    cases hst : st with
    | false =>
      rw [hst] at hx
      exact (Many.zero _).mono (Nat.le_of_ble_eq_true hx) fun _ h => h
    | true =>
      rw [hst] at hx
      have hz0 : (U ^^^ (U &&& ow)) &&& ow = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
        cases U.testBit i <;> cases ow.testBit i <;> rfl
      have hI' : Inv SB' T K' l (U ^^^ (U &&& ow)) b := by
        refine ⟨(hs' b hI.safe).resolve_right (by simp [hst]), hI.free, fun z hz => ?_, hI.reach,
          hI.av_tail hKK⟩
        rw [hI.rest z (List.mem_cons_of_mem _ hz), hK _ _ hz0]
        apply hfro
        exact fun e => tl (e ▸ hz)
      exact (stay _ b hI').mono (Nat.le_of_ble_eq_true hx) fun _ h => h.1

/-! ## The end of the graph -/

/-- When all squares are decided, the places of the tempo rooks and the side to move give
eight positions. -/
theorem base {T : Tmp} (hT : T.ok = true) {K : List Tok} {U : Nat} {b : Board}
    (hI : Inv Safe T K [] U b) : Many 8 (Good T [] b) := by
  obtain ⟨⟨n1, n2, -⟩, -⟩ := T.facts hT
  have hw : ∀ u v, put b (T.w u) (T.b v) (T.w u) = some ⟨.white, .rook⟩ := by
    intro u v; simp [put, setSq, T.w_ne hT]
  have hw' : ∀ u v, put b (T.w u) (T.b v) (T.w (!u)) = none := by
    intro u v
    have : T.w (!u) ≠ T.w u := by
      cases u
      · exact n1.symm
      · exact n1
    simp [put, setSq, T.w_ne hT, this, hI.free _ (T.w_sq _)]
  have hv : ∀ u v, put b (T.w u) (T.b v) (T.b v) = some ⟨.black, .rook⟩ := by
    intro u v; simp [put, setSq]
  have hv' : ∀ u v, put b (T.w u) (T.b v) (T.b (!v)) = none := by
    intro u v
    have : T.b (!v) ≠ T.b v := by
      cases v
      · exact n2.symm
      · exact n2
    simp [put, setSq, (T.w_ne hT _ _).symm, this, hI.free _ (T.b_sq _)]
  have two : ∀ v t, Many 2 (fun p => (∃ u, p = ⟨put b (T.w u) (T.b v), t, noC, none⟩)) := by
    intro v t
    refine ⟨fun i => ⟨put b (T.w (i.val == 1)) (T.b v), t, noC, none⟩, fun i j e => ?_,
      fun i => ⟨_, rfl⟩⟩
    have e1 := congrFun (congrArg Position.board e) (T.w (i.val == 1))
    by_cases h : (i.val == 1) = (j.val == 1)
    · apply Fin.ext
      have := i.isLt; have := j.isLt
      have h3 : i.val = 1 ↔ j.val = 1 := by
        rw [← beq_iff_eq (a := i.val), ← beq_iff_eq (a := j.val), h]
      omega
    · have h' : (i.val == 1) = !(j.val == 1) := by
        cases h1 : (i.val == 1) <;> cases h2 : (j.val == 1) <;> simp_all
      simp only [hw] at e1
      rw [h', hw'] at e1; cases e1
  have four : ∀ t, Many 4 (fun p => (∃ u v, p = ⟨put b (T.w u) (T.b v), t, noC, none⟩)) := by
    intro t
    refine (two false t).add (two true t) ?_ ?_ ?_
    · rintro p ⟨u, rfl⟩ ⟨u', h⟩
      have := congrFun (congrArg Position.board h) (T.b false)
      simp only [hv] at this
      rw [show T.b false = T.b (!true) from rfl, hv'] at this; cases this
    · rintro p ⟨u, rfl⟩; exact ⟨_, _, rfl⟩
    · rintro p ⟨u, rfl⟩; exact ⟨_, _, rfl⟩
  have good : ∀ u v t, Good T [] b ⟨put b (T.w u) (T.b v), t, noC, none⟩ := by
    intro u v t
    refine ⟨⟨hI.reach u v t, rfl, fun z h1 h2 => ?_, ⟨u, hw u v⟩, ?_⟩, fun z hz _ => ?_⟩
    · simpa [put, setSq, sq_ne (T.w_sq u) h2, sq_ne (T.b_sq v) h2] using hI.av z h1 h2 (by simp)
    · have hS := safe_put hI.safe (hI.free _ (T.w_sq u)) (hI.free _ (T.b_sq v)) (T.w_ne hT u v)
      exact ⟨hS.wk, fun z h => hS.home h, fun z h => hS.home h, hS.bk⟩
    · simp [put, setSq, sq_ne (T.w_sq u) hz, sq_ne (T.b_sq v) hz]
  refine (four .white).add (four .black) ?_ ?_ ?_
  · rintro p ⟨u, v, rfl⟩ ⟨u', v', h⟩
    have := congrArg Position.turn h; cases this
  · rintro p ⟨u, v, rfl⟩; exact good _ _ _
  · rintro p ⟨u, v, rfl⟩; exact good _ _ _

/-- The last table: one node with the number 8. -/
theorem right_end {T : Tmp} (hT : T.ok = true) {K : List Tok} :
    Right Safe T K [] (8 <<< 32) := by
  intro p b hI
  refine (base hT hI).mono ?_ fun _ h => h
  by_cases h : p = 0
  · subst h; decide
  · rw [fld_big (n := 1) (by decide) (by omega)]; decide

end Chess.Low
