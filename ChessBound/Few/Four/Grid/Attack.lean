import ChessBound.Few.Four.Grid.Hits
import ChessBound.Few.Four.Grid.Between
import ChessBound.Few.Four.Grid.Beyond

/-! The attack masks agree with the attack rule on every board whose occupied
squares between the two men are the listed blockers and the attacker's king. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {w b z s : Sq} {c : Color} {k : Kind} {f : Board}

theorem slide_iff {ds : List (Int × Int)} (sub : ∀ d ∈ ds, d ∈ kingDirs) :
    slideOk f ds z s = true ↔ slideOk (fun _ => none) ds z s = true ∧
      ∀ i : Sq, i.val ∈ btw z.val s.val → f i = none := by
  simp only [slideOk,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true,beq_iff_eq]
  have mem {d : Int × Int} (hd : d ∈ ds) (hs : s ∈ ray z d) (i : Sq) :
      i ∈ (ray z d).takeWhile (· != s) ↔ i.val ∈ btw z.val s.val := by
    rw [← btw_ok z d (sub d hd) s hs]
    simp only [List.mem_map]
    exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨a,h,e⟩ => Fin.ext e ▸ h⟩
  constructor
  · rintro ⟨d,hd,hs,h⟩
    exact ⟨⟨d,hd,hs,fun _ _ => trivial⟩,fun i hi => h i ((mem hd hs i).mpr hi)⟩
  · rintro ⟨⟨d,hd,hs,_⟩,h⟩
    exact ⟨d,hd,hs,fun i hi => h i ((mem hd hs i).mp hi)⟩

theorem check_iff (nk : k ≠ .king) : check f c k z s = true ↔
    check (fun _ => none) c k z s = true ∧ ∀ i : Sq, i.val ∈ btw z.val s.val → f i = none := by
  have leap (h : (check (fun _ => none) c .knight z s || check (fun _ => none) c .pawn z s) = true) :
      btw z.val s.val = [] := btw_leap c (by cases c <;> decide) z s h
  cases k with
  | king => exact (nk rfl).elim
  | knight =>
    constructor
    · intro h; refine ⟨h,?_⟩; rw [leap (by rw [Bool.or_eq_true]; exact .inl h)]; simp
    · exact fun h => h.1
  | pawn =>
    constructor
    · intro h; refine ⟨h,?_⟩; rw [leap (by rw [Bool.or_eq_true]; exact .inr h)]; simp
    · exact fun h => h.1
  | bishop => exact slide_iff (fun _ h => List.mem_append.mpr (.inr h))
  | rook => exact slide_iff (fun _ h => List.mem_append.mpr (.inl h))
  | queen => exact slide_iff (fun _ h => h)

theorem nat_lt {l : List Nat} (h : l.all (fun z => Nat.ble (z+1) 64) = true) {n : Nat}
    (hn : n ∈ l) : n < 64 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h n hn)

theorem has_lines {t : Bool} {l : List Nat} (h : ∀ n ∈ l, n < 64) :
    Has (cup (line t) l) w b ↔ (at' t w b).val ∈ l := by
  rw [has_cup]
  constructor
  · rintro ⟨n,hn,g⟩
    have := (has_line (z := ⟨n,h n hn⟩)).mp g
    change at' t w b = _ at this
    rw [this]; exact hn
  · intro hn
    exact ⟨_,hn,has_line.mpr rfl⟩

theorem has_solo (nk : k ≠ .king) : Has (solo c k s.val) w b ↔
    check (fun _ => none) c k (at' (!isW c) w b) s = true ∧
      (at' (isW c) w b).val ∉ btw (at' (!isW c) w b).val s.val := by
  have lt : ∀ n ∈ hits c k s.val, n < 64 := fun n hn =>
    nat_lt (hits_lt c (by cases c <;> decide) k (by cases k <;> simp_all) s) hn
  rw [solo,has_cup,← hits_ok c k nk]
  constructor
  · rintro ⟨n,hn,g⟩
    obtain ⟨g,h⟩ := has_less.mp g
    have e := (has_line (z := ⟨n,lt n hn⟩)).mp g
    change at' _ w b = _ at e
    rw [e]
    refine ⟨hn,?_⟩
    intro q
    exact h ((has_lines (fun m hm => nat_lt (btw_lt ⟨n,lt n hn⟩ s) hm)).mpr q)
  · rintro ⟨h,g⟩
    refine ⟨_,h,has_less.mpr ⟨has_line.mpr rfl,?_⟩⟩
    intro q
    exact g ((has_lines (fun m hm => nat_lt (btw_lt _ s) hm)).mp q)

theorem has_pow {m q z : Nat} (hm : m < 64) (hq : q < 64) {a : Nat} :
    (Nat.pow 2 (Nat.add (Nat.mul 64 a) m)).testBit (64*z+q) = true ↔ a = z ∧ m = q := by
  change (2^(64*a+m)).testBit (64*z+q) = true ↔ _
  rw [Nat.testBit_two_pow,decide_eq_true_eq]
  omega

theorem hidden_iff {s z q : Sq} :
    Has (hidden s.val) q z ↔ q.val ∈ btw z.val s.val := by
  rw [hidden,has_cup]
  constructor
  · rintro ⟨a,ha,h⟩
    rw [force_eq,has_cup] at h
    obtain ⟨m,hm,h⟩ := h
    have a64 := List.mem_range.mp ha
    obtain ⟨rfl,rfl⟩ := (has_pow (nat_lt (btw_lt ⟨a,a64⟩ s) hm) q.isLt).mp h
    exact hm
  · intro h
    refine ⟨z.val,List.mem_range.mpr z.isLt,?_⟩
    rw [force_eq,has_cup]
    exact ⟨_,h,(has_pow q.isLt q.isLt).mpr ⟨rfl,rfl⟩⟩

theorem hidden_iff' {s z q : Sq} :
    Has (hidden' s.val) q z ↔ z.val ∈ beyond s.val q.val := by
  rw [hidden',has_cup]
  constructor
  · rintro ⟨a,ha,h⟩
    rw [force_eq,has_cup] at h
    obtain ⟨m,hm,h⟩ := h
    have a64 := List.mem_range.mp ha
    obtain ⟨rfl,rfl⟩ := (has_pow a64 q.isLt).mp h
    exact hm
  · intro h
    refine ⟨q.val,List.mem_range.mpr q.isLt,?_⟩
    rw [force_eq,has_cup]
    exact ⟨_,h,(has_pow q.isLt q.isLt).mpr ⟨rfl,rfl⟩⟩

theorem beyond_iff {s z q : Sq} : z.val ∈ beyond s.val q.val ↔ q.val ∈ btw z.val s.val := by
  rw [← hidden_iff',← hidden_eq,hidden_iff]

theorem has_hide {q : Sq} : Has (hide c s.val q.val) w b ↔
    q.val ∈ btw (at' (!isW c) w b).val s.val := by
  rw [hide,has_lines (fun n hn => nat_lt (beyond_lt s q) hn),beyond_iff]

theorem att_cons {q : Nat} {L : List Nat} {n : Nat} :
    att c k n (q :: L) = less (att c k n L) (hide c n q) := by
  change (force (att c k n L) fun m => force (hide c n q) fun h => less m h) = _
  rw [force_eq,force_eq]

theorem has_att (nk : k ≠ .king) {L : List Nat} (hl : ∀ n ∈ L, n < 64) :
    Has (att c k s.val L) w b ↔
    check (fun _ => none) c k (at' (!isW c) w b) s = true ∧
      (at' (isW c) w b).val ∉ btw (at' (!isW c) w b).val s.val ∧
      ∀ q ∈ L, q ∉ btw (at' (!isW c) w b).val s.val := by
  induction L with
  | nil => rw [show att c k s.val [] = solo c k s.val from rfl,has_solo nk]; simp
  | cons q L ih =>
    have h := has_hide (c := c) (s := s) (q := ⟨q,hl q (by simp)⟩) (w := w) (b := b)
    rw [att_cons,has_less,ih (fun n hn => hl n (by simp [hn])),h]
    simp only [List.mem_cons,forall_eq_or_imp]
    grind

/-- The mask is the rule, once the blockers describe the board between the two men. -/
theorem check_att (nk : k ≠ .king) {L : List Nat} (hl : ∀ n ∈ L, n < 64)
    (hf : ∀ i : Sq, i.val ∈ btw (at' (!isW c) w b).val s.val →
      (f i = none ↔ i ≠ at' (isW c) w b ∧ i.val ∉ L)) :
    Has (att c k s.val L) w b ↔ check f c k (at' (!isW c) w b) s = true := by
  rw [has_att nk hl]
  apply Iff.trans _ (check_iff nk).symm
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,g⟩ i hi
    exact (hf i hi).mpr ⟨fun e => h (e ▸ hi),fun e => g _ e hi⟩
  · intro h
    refine ⟨fun e => ((hf _ e).mp (h _ e)).1 rfl,fun q hq e => ?_⟩
    exact ((hf ⟨q,hl q hq⟩ e).mp (h _ e)).2 hq

end Chess.Few.Four.Grid
