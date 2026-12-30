import ChessBound.Few.Man

/-! A 4096-bit natural stores the pairs (w,b) of one layer, in 64 rows. -/
namespace Chess.Few.Three

def ix (w b : Sq) := 64 * b.val + w.val
def Has (m : Nat) (w b : Sq) := m.testBit (ix w b) = true

def diff (x y : Nat) := x ^^^ (x &&& y)

theorem hit_diff {x y : Nat} {w b : Sq} :
    Has (diff x y) w b ↔ Has x w b ∧ ¬Has y w b := by
  simp only [Has, diff, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit (ix w b) <;> cases y.testBit (ix w b) <;> decide

theorem hit_or {x y : Nat} {w b : Sq} :
    Has (x ||| y) w b ↔ Has x w b ∨ Has y w b := by simp [Has]

theorem hit_and {x y : Nat} {w b : Sq} :
    Has (x &&& y) w b ↔ Has x w b ∧ Has y w b := by simp [Has]

theorem single {x y w b : Sq} : Has (2 ^ ix x y) w b ↔ w = x ∧ b = y := by
  simp [Has, ix, Nat.testBit_two_pow, Fin.ext_iff]
  omega

def union {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun s m => f s ||| m) 0

theorem in_union {α : Type} {xs : List α} {f : α → Nat} {i : Nat} :
    (union xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih =>
    change (f x ||| union xs f).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    grind

def pack (r : Sq → Nat) : Nat :=
  union allSq fun b => (r b % 2^64) <<< (64*b.val)

theorem hit_pack {r : Sq → Nat} {w b : Sq} :
    Has (pack r) w b ↔ (r b).testBit w.val = true := by
  simp only [Has, pack, in_union, Nat.testBit_shiftLeft, Bool.and_eq_true,
    Nat.testBit_mod_two_pow, decide_eq_true_eq, ix, mem_allSq, true_and]
  constructor
  · rintro ⟨a,ha,hb,h⟩
    have e : a = b := by apply Fin.ext; omega
    subst a
    simpa using h
  · exact fun h => ⟨b, by omega, by omega, by simpa using h⟩

def ones : Nat := 2^64-1

/-- Replicate a 64-square set on either coordinate. -/
def liftBits (second : Bool) (m : Nat) :=
  pack fun b => if second then if m.testBit b.val then ones else 0 else m

theorem hit_lift {second : Bool} {m : Nat} {w b : Sq} :
    Has (liftBits second m) w b ↔ m.testBit (if second then b else w).val = true := by
  rw [liftBits, hit_pack]
  cases second <;> cases h : m.testBit b.val <;>
    simp [h]
  exact (Nat.testBit_two_pow_sub_one 64 w.val).trans (decide_eq_true w.isLt)

def excluded (p : Sq) := liftBits false (2^p.val) ||| liftBits true (2^p.val)

theorem excl {p w b : Sq} : Has (excluded p) w b ↔ w = p ∨ b = p := by
  simp [excluded,hit_or,hit_lift,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

def separated : Nat := 0x3f3fffffffffffff1f1fffffffffffff8f8fffffffffffffc7c7ffffffffffffe3e3fffffffffffff1f1fffffffffffff8f8fffffffffffffcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3f3fffffffffff1f1f1fffffffffff8f8f8fffffffffffc7c7c7ffffffffffe3e3e3fffffffffff1f1f1fffffffffff8f8f8fffffffffffcfcfcffffffffffff3f3fffffffffffff1f1fffffffffffff8f8fffffffffffffc7c7ffffffffffffe3e3fffffffffffff1f1fffffffffffff8f8fffffffffffffcfc

set_option maxHeartbeats 4000000 in
theorem sep_bits : ∀ w b : Sq, separated.testBit (ix w b) = far w b := by decide +kernel

def base (p : Sq) : Nat := diff separated (excluded p)

theorem base_iff {l : Layer} {w b : Sq} (hk : l.k ≠ .king) :
    Has (base l.p) w b ↔ Fits l w b := by
  rw [base,hit_diff,excl]
  simp only [Has, sep_bits, not_or]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2,hk⟩,fun h => ⟨h.sep,h.wp,h.bp⟩⟩

/-- An offset and its allowed destinations. -/
structure Offset where
  plus : Nat
  minus : Nat
  dest : Nat

def offsets : List Offset := [
  ⟨9, 0, 0x7f7f7f7f7f7f7f⟩,
  ⟨8, 0, 0xffffffffffffff⟩,
  ⟨7, 0, 0xfefefefefefefe⟩,
  ⟨1, 0, 0x7f7f7f7f7f7f7f7f⟩,
  ⟨0, 1, 0xfefefefefefefefe⟩,
  ⟨0, 7, 0x7f7f7f7f7f7f7f00⟩,
  ⟨0, 8, 0xffffffffffffff00⟩,
  ⟨0, 9, 0xfefefefefefefe00⟩]

def origin (d : Offset) (s : Sq) : Sq := Fin.ofNat 64 (s.val+d.plus-d.minus)

theorem offsets_ok : ∀ d ∈ offsets, ∀ s : Sq, d.dest.testBit s.val = true →
    (origin d s).val + d.minus = s.val + d.plus ∧ step (origin d s) s = true := by
  decide +kernel

def spread (t : Bool) (m : Nat) : Nat :=
  let stride := if t then 64 else 1
  union offsets fun d =>
    liftBits t d.dest &&& ((m <<< (stride*d.minus)) >>> (stride*d.plus))

theorem spread_hit {t : Bool} {m : Nat} {w b : Sq} (h : Has (spread t m) w b) :
    ∃ z, step z (if t then b else w) = true ∧
      Has m (if t then w else z) (if t then z else b) := by
  obtain ⟨d,hd,hh⟩ := in_union.mp h
  obtain ⟨dest,src⟩ := (hit_and (w := w) (b := b)).mp hh
  obtain ⟨eq,st⟩ := offsets_ok d hd _ (hit_lift.mp dest)
  refine ⟨_,st,?_⟩
  simp only [Has, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.and_eq_true, ix] at src ⊢
  cases t <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.one_mul] at eq src ⊢
  · apply Eq.trans _ src.2; apply congrArg m.testBit; omega
  · apply Eq.trans _ src.2; apply congrArg m.testBit; omega

end Chess.Few.Three
