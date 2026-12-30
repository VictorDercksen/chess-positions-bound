import ChessBound.HomePawns.Encoding

/-! The flat index used by the distance experiment. A raw index may
have overlaps. Only indices reached from the root enter the bijection. -/
namespace Chess.HomePawns

abbrev Index := Fin 49280400

def index (z : Key) : Index :=
  ⟨(z.r.val * 780 + z.w.val) * 780 + z.b.val, by omega⟩

def unpack (n : Index) : Key :=
  ⟨⟨n.val / 780 / 780, by omega⟩, ⟨n.val / 780 % 780, by omega⟩, ⟨n.val % 780, by omega⟩⟩

theorem unpack_index (z : Key) : unpack (index z) = z := by
  cases z
  unfold index unpack
  congr 1 <;> apply Fin.ext <;> simp only <;> omega

theorem index_unpack (i : Index) : index (unpack i) = i := by
  apply Fin.ext
  simp only [index, unpack]
  omega

def readIndex (p : Position) := index (encode p)
def position (i : Index) := decode (unpack i)

theorem position_read {p : Position} (hp : Reachable p) (h : Dense p) :
    position (readIndex p) = p := by
  rw [position, readIndex, unpack_index, decode_encode hp h]

theorem read_position {i : Index} (h : Clear (unpack i)) :
    readIndex (position i) = i := by
  rw [readIndex, position, encode_decode h, index_unpack]

def root := readIndex initial
def arc (i : Index) (m : Move) := edge (position i) m
def child (i : Index) (m : Move) := readIndex (play (position i) m)

inductive Seen : Index → Prop
  | start : Seen root
  | step {i m} : Seen i → arc i m = true → Seen (child i m)

theorem visit_index {p : Position} (h : Visit p) : Seen (readIndex p) := by
  induction h with
  | start => exact .start
  | @step p m v e ih =>
    obtain ⟨hp, hd⟩ := (visit_iff p).mp v
    have eq := position_read hp hd
    have a : arc (readIndex p) m := by rw [arc, eq]; exact e
    have t := Seen.step ih a
    rw [child, eq] at t
    exact t

theorem seen_iff (i : Index) :
    Seen i ↔ Clear (unpack i) ∧ Reachable (position i) ∧ Dense (position i) := by
  have enter {p : Position} (h : Visit p) :
      Clear (unpack (readIndex p)) ∧ Reachable (position (readIndex p)) ∧
        Dense (position (readIndex p)) := by
    obtain ⟨hp, hd⟩ := (visit_iff p).mp h
    rw [position_read hp hd, readIndex, unpack_index]
    exact ⟨clear_encode hp hd, hp, hd⟩
  constructor
  · intro seen
    induction seen with
    | start => exact enter .start
    | step _ e ih => exact enter (.step ((visit_iff _).mpr ih.2) e)
  · rintro ⟨clear, h⟩
    have v := visit_index ((visit_iff _).mpr h)
    rwa [read_position clear] at v

abbrev Target := {p : Position // Reachable p ∧ Dense p}

def fromIndex (i : {i // Seen i}) : Target :=
  ⟨position i.val, ((seen_iff _).mp i.property).2⟩

/-- Exact correspondence, without assuming the cardinality of the visited set. -/
theorem indexed_bijection : Function.Injective fromIndex ∧ Function.Surjective fromIndex := by
  constructor
  · intro x y eq
    have e : position x.val = position y.val := congrArg Subtype.val eq
    have same := congrArg readIndex e
    rw [read_position ((seen_iff _).mp x.property).1,
        read_position ((seen_iff _).mp y.property).1] at same
    exact Subtype.ext same
  · rintro ⟨p,hp,hd⟩
    exact ⟨⟨readIndex p, visit_index ((visit_iff _).mpr ⟨hp,hd⟩)⟩,
      Subtype.ext (position_read hp hd)⟩

/-- A finite certificate must cover the root and every successor. For the
reverse inclusion, every non-root entry must have a strictly earlier parent. -/
structure Ranked (selected : Index → Prop) (distance : Index → Nat) : Prop where
  start : selected root
  closed : ∀ i m, selected i → arc i m → selected (child i m)
  earlier : ∀ i, selected i → i ≠ root →
    ∃ j m, selected j ∧ arc j m = true ∧ child j m = i ∧ distance j < distance i

/-- Descending to the root proves membership independently of closure. -/
theorem seen_of_parents {selected : Index → Prop} {distance : Index → Nat}
    (earlier : ∀ i, selected i → i ≠ root →
      ∃ j m, selected j ∧ arc j m = true ∧ child j m = i ∧ distance j < distance i)
    (i : Index) (h : selected i) : Seen i := by
  suffices enough : ∀ n j, distance j < n → selected j → Seen j from
    enough (distance i+1) i (by omega) h
  intro n
  induction n with
  | zero => intro j lt; omega
  | succ n ih =>
    intro j lt hj
    by_cases eq : j = root
    · rw [eq]; exact .start
    obtain ⟨k,m,hk,a,rfl,less⟩ := earlier j hj eq
    exact .step (ih k (by omega) hk) a

theorem Ranked.exact {selected distance} (cert : Ranked selected distance) (i : Index) :
    selected i ↔ Seen i := by
  constructor
  · exact seen_of_parents cert.earlier i
  · intro v
    induction v with
    | start => exact cert.start
    | step _ e ih => exact cert.closed _ _ ih e

end Chess.HomePawns
