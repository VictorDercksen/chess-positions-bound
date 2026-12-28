import ChessBound.R7Total
import ChessBound.R7Link
import ChessBound.R7CardC
import ChessBound.R7CardN
import ChessBound.R6IfaceE
/-!
# Forms of the final statements for the generated modules
-/

namespace Chess.R7
open Count R5 R6

/-- Factors: group of `M`'s king, type of `D`'s king, number of officers. -/
def facL (L : List (List (List Nat))) (g td n : Nat) : Nat := ((L.getD g []).getD td []).getD n 0

theorem facL_big {L : List (List (List Nat))} (h : (L.all fun x => x.all fun y => Nat.ble y.length 28) = true) (g td : Nat) :
    ∀ n, 28 ≤ n → facL L g td n = 0 := by
  intro n hn
  have h1 : ∀ x ∈ L, ∀ y ∈ x, y.length ≤ 28 := fun x hx y hy =>
    Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h x hx) y hy)
  unfold facL
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]; · rfl
  refine Nat.le_trans ?_ hn
  rw [List.getD_eq_getElem?_getD]
  cases h2 : (L.getD g [])[td]? with
  | none => exact Nat.zero_le _
  | some y =>
    refine h1 (L.getD g []) ?_ y (List.mem_of_getElem? h2)
    rw [List.getD_eq_getElem?_getD] at h2 ⊢
    cases h3 : L[g]? with
    | none => rw [h3] at h2; cases h2
    | some x => exact List.mem_of_getElem? h3

/-- The surplus of the factors. -/
def surL (L LB : List (List (List Nat))) (g td n : Nat) : Nat := facL LB g td n - facL L g td n

/-- Comparison of the digits `off`, `off + st`, ... of `v`, times `m`, with `t`. -/
noncomputable def chk5 (w lam v : Nat) : (n : Nat) → P Nat n → P Nat n → Nat → Nat → Bool
  | 0, m, t, off, _ => Nat.ble (Nat.mul m (Nat.mod (Nat.div v (Nat.pow (Nat.pow 2 w) off)) (Nat.pow 2 w))) (Nat.mul (Nat.pow 2 lam) t)
  | n + 1, m, t, off, st => match chk5 w lam v n m.1 t.1 off (Nat.add st st) with
    | true => chk5 w lam v n m.2 t.2 (Nat.add off st) (Nat.add st st)
    | false => false
noncomputable def chU (v : Nat) (m t : P Nat 5) : Bool :=
    (and (and (and (and (and (Nat.ble (Nat.mul m.1.1.1.1.1 (Nat.mod (Nat.div v (Nat.pow 2 0)) (Nat.pow 2 80))) (Nat.mul 64 t.1.1.1.1.1)) (Nat.ble (Nat.mul 
    m.1.1.1.1.2 (Nat.mod (Nat.div v (Nat.pow 2 1280)) (Nat.pow 2 80))) (Nat.mul 64 t.1.1.1.1.2))) (and (Nat.ble (Nat.mul m.1.1.1.2.1 (Nat.mod (Nat.div v 
    (Nat.pow 2 640)) (Nat.pow 2 80))) (Nat.mul 64 t.1.1.1.2.1)) (Nat.ble (Nat.mul m.1.1.1.2.2 (Nat.mod (Nat.div v (Nat.pow 2 1920)) (Nat.pow 2 80))) 
    (Nat.mul 64 t.1.1.1.2.2)))) (and (and (Nat.ble (Nat.mul m.1.1.2.1.1 (Nat.mod (Nat.div v (Nat.pow 2 320)) (Nat.pow 2 80))) (Nat.mul 64 t.1.1.2.1.1)) 
    (Nat.ble (Nat.mul m.1.1.2.1.2 (Nat.mod (Nat.div v (Nat.pow 2 1600)) (Nat.pow 2 80))) (Nat.mul 64 t.1.1.2.1.2))) (and (Nat.ble (Nat.mul m.1.1.2.2.1 
    (Nat.mod (Nat.div v (Nat.pow 2 960)) (Nat.pow 2 80))) (Nat.mul 64 t.1.1.2.2.1)) (Nat.ble (Nat.mul m.1.1.2.2.2 (Nat.mod (Nat.div v (Nat.pow 2 2240)) 
    (Nat.pow 2 80))) (Nat.mul 64 t.1.1.2.2.2))))) (and (and (and (Nat.ble (Nat.mul m.1.2.1.1.1 (Nat.mod (Nat.div v (Nat.pow 2 160)) (Nat.pow 2 80))) 
    (Nat.mul 64 t.1.2.1.1.1)) (Nat.ble (Nat.mul m.1.2.1.1.2 (Nat.mod (Nat.div v (Nat.pow 2 1440)) (Nat.pow 2 80))) (Nat.mul 64 t.1.2.1.1.2))) (and 
    (Nat.ble (Nat.mul m.1.2.1.2.1 (Nat.mod (Nat.div v (Nat.pow 2 800)) (Nat.pow 2 80))) (Nat.mul 64 t.1.2.1.2.1)) (Nat.ble (Nat.mul m.1.2.1.2.2 (Nat.mod 
    (Nat.div v (Nat.pow 2 2080)) (Nat.pow 2 80))) (Nat.mul 64 t.1.2.1.2.2)))) (and (and (Nat.ble (Nat.mul m.1.2.2.1.1 (Nat.mod (Nat.div v (Nat.pow 2 480)) 
    (Nat.pow 2 80))) (Nat.mul 64 t.1.2.2.1.1)) (Nat.ble (Nat.mul m.1.2.2.1.2 (Nat.mod (Nat.div v (Nat.pow 2 1760)) (Nat.pow 2 80))) (Nat.mul 64 
    t.1.2.2.1.2))) (and (Nat.ble (Nat.mul m.1.2.2.2.1 (Nat.mod (Nat.div v (Nat.pow 2 1120)) (Nat.pow 2 80))) (Nat.mul 64 t.1.2.2.2.1)) (Nat.ble (Nat.mul 
    m.1.2.2.2.2 (Nat.mod (Nat.div v (Nat.pow 2 2400)) (Nat.pow 2 80))) (Nat.mul 64 t.1.2.2.2.2)))))) (and (and (and (and (Nat.ble (Nat.mul m.2.1.1.1.1 
    (Nat.mod (Nat.div v (Nat.pow 2 80)) (Nat.pow 2 80))) (Nat.mul 64 t.2.1.1.1.1)) (Nat.ble (Nat.mul m.2.1.1.1.2 (Nat.mod (Nat.div v (Nat.pow 2 1360)) 
    (Nat.pow 2 80))) (Nat.mul 64 t.2.1.1.1.2))) (and (Nat.ble (Nat.mul m.2.1.1.2.1 (Nat.mod (Nat.div v (Nat.pow 2 720)) (Nat.pow 2 80))) (Nat.mul 64 
    t.2.1.1.2.1)) (Nat.ble (Nat.mul m.2.1.1.2.2 (Nat.mod (Nat.div v (Nat.pow 2 2000)) (Nat.pow 2 80))) (Nat.mul 64 t.2.1.1.2.2)))) (and (and (Nat.ble 
    (Nat.mul m.2.1.2.1.1 (Nat.mod (Nat.div v (Nat.pow 2 400)) (Nat.pow 2 80))) (Nat.mul 64 t.2.1.2.1.1)) (Nat.ble (Nat.mul m.2.1.2.1.2 (Nat.mod (Nat.div v 
    (Nat.pow 2 1680)) (Nat.pow 2 80))) (Nat.mul 64 t.2.1.2.1.2))) (and (Nat.ble (Nat.mul m.2.1.2.2.1 (Nat.mod (Nat.div v (Nat.pow 2 1040)) (Nat.pow 2 
    80))) (Nat.mul 64 t.2.1.2.2.1)) (Nat.ble (Nat.mul m.2.1.2.2.2 (Nat.mod (Nat.div v (Nat.pow 2 2320)) (Nat.pow 2 80))) (Nat.mul 64 t.2.1.2.2.2))))) (and 
    (and (and (Nat.ble (Nat.mul m.2.2.1.1.1 (Nat.mod (Nat.div v (Nat.pow 2 240)) (Nat.pow 2 80))) (Nat.mul 64 t.2.2.1.1.1)) (Nat.ble (Nat.mul m.2.2.1.1.2 
    (Nat.mod (Nat.div v (Nat.pow 2 1520)) (Nat.pow 2 80))) (Nat.mul 64 t.2.2.1.1.2))) (and (Nat.ble (Nat.mul m.2.2.1.2.1 (Nat.mod (Nat.div v (Nat.pow 2 
    880)) (Nat.pow 2 80))) (Nat.mul 64 t.2.2.1.2.1)) (Nat.ble (Nat.mul m.2.2.1.2.2 (Nat.mod (Nat.div v (Nat.pow 2 2160)) (Nat.pow 2 80))) (Nat.mul 64 
    t.2.2.1.2.2)))) (and (and (Nat.ble (Nat.mul m.2.2.2.1.1 (Nat.mod (Nat.div v (Nat.pow 2 560)) (Nat.pow 2 80))) (Nat.mul 64 t.2.2.2.1.1)) (Nat.ble 
    (Nat.mul m.2.2.2.1.2 (Nat.mod (Nat.div v (Nat.pow 2 1840)) (Nat.pow 2 80))) (Nat.mul 64 t.2.2.2.1.2))) (and (Nat.ble (Nat.mul m.2.2.2.2.1 (Nat.mod 
    (Nat.div v (Nat.pow 2 1200)) (Nat.pow 2 80))) (Nat.mul 64 t.2.2.2.2.1)) (Nat.ble (Nat.mul m.2.2.2.2.2 (Nat.mod (Nat.div v (Nat.pow 2 2480)) (Nat.pow 2 
    80))) (Nat.mul 64 t.2.2.2.2.2)))))))
theorem chk5_and {w lam v n : Nat} (m t : P Nat (n + 1)) (off st : Nat) :
    chk5 w lam v (n + 1) m t off st = and (chk5 w lam v n m.1 t.1 off (Nat.add st st)) (chk5 w lam v n m.2 t.2 (Nat.add off st) (Nat.add st st)) := by
  show (match chk5 w lam v n m.1 t.1 off (Nat.add st st) with
    | true => chk5 w lam v n m.2 t.2 (Nat.add off st) (Nat.add st st) | false => false) = _
  cases chk5 w lam v n m.1 t.1 off (Nat.add st st) <;> rfl
theorem chk5_zero {v x y : Nat} (off st q : Nat) (hq : q = 80 * off) :
    chk5 80 6 v 0 x y off st = Nat.ble (Nat.mul x (Nat.mod (Nat.div v (Nat.pow 2 q)) (Nat.pow 2 80))) (Nat.mul 64 y) := by
  show Nat.ble (x * (v / (2 ^ 80) ^ off % 2 ^ 80)) (2 ^ 6 * y) = Nat.ble (x * (v / 2 ^ q % 2 ^ 80)) (64 * y)
  rw [hq, Nat.pow_mul]
theorem and_cg {a b c d : Bool} (h : a = c) (g : b = d) : and a b = and c d := by rw [h, g]
theorem chU_eq (v : Nat) (m t : P Nat 5) : chU v m t = chk5 80 6 v 5 m t 0 1 := by
  simp only [chk5_and]
  exact (and_cg (and_cg (and_cg (and_cg (and_cg (chk5_zero 0 32 0 rfl).symm (chk5_zero 16 32 1280 rfl).symm) (and_cg (chk5_zero 8 32 640 rfl).symm (chk5_zero 
    24 32 1920 rfl).symm)) (and_cg (and_cg (chk5_zero 4 32 320 rfl).symm (chk5_zero 20 32 1600 rfl).symm) (and_cg (chk5_zero 12 32 960 rfl).symm 
    (chk5_zero 28 32 2240 rfl).symm))) (and_cg (and_cg (and_cg (chk5_zero 2 32 160 rfl).symm (chk5_zero 18 32 1440 rfl).symm) (and_cg (chk5_zero 10 32 800 
    rfl).symm (chk5_zero 26 32 2080 rfl).symm)) (and_cg (and_cg (chk5_zero 6 32 480 rfl).symm (chk5_zero 22 32 1760 rfl).symm) (and_cg (chk5_zero 14 32 
    1120 rfl).symm (chk5_zero 30 32 2400 rfl).symm)))) (and_cg (and_cg (and_cg (and_cg (chk5_zero 1 32 80 rfl).symm (chk5_zero 17 32 1360 rfl).symm) 
    (and_cg (chk5_zero 9 32 720 rfl).symm (chk5_zero 25 32 2000 rfl).symm)) (and_cg (and_cg (chk5_zero 5 32 400 rfl).symm (chk5_zero 21 32 1680 rfl).symm) 
    (and_cg (chk5_zero 13 32 1040 rfl).symm (chk5_zero 29 32 2320 rfl).symm))) (and_cg (and_cg (and_cg (chk5_zero 3 32 240 rfl).symm (chk5_zero 19 32 1520 
    rfl).symm) (and_cg (chk5_zero 11 32 880 rfl).symm (chk5_zero 27 32 2160 rfl).symm)) (and_cg (and_cg (chk5_zero 7 32 560 rfl).symm (chk5_zero 23 32 
    1840 rfl).symm) (and_cg (chk5_zero 15 32 1200 rfl).symm (chk5_zero 31 32 2480 rfl).symm)))))
noncomputable def chkA (M : P Nat 5) : (n : Nat) → P Nat n → P (P Nat 5) n → Bool
  | 0, v, t => chU v M t
  | n + 1, v, t => match chkA M n v.1 t.1 with | true => chkA M n v.2 t.2 | false => false

theorem get_two {α : Type} {n : Nat} (a : P α (n + 1)) (j : Nat) : P.get a (2 * j) = P.get a.1 j ∧ P.get a (2 * j + 1) = P.get a.2 j := by
  constructor
  · show (match Nat.beq ((2 * j) % 2) 0 with | true => P.get a.1 ((2 * j) / 2) | false => P.get a.2 ((2 * j) / 2)) = _
    rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega]
  · show (match Nat.beq ((2 * j + 1) % 2) 0 with | true => P.get a.1 ((2 * j + 1) / 2) | false => P.get a.2 ((2 * j + 1) / 2)) = _
    rw [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]

theorem chk5_ok {w lam v n : Nat} {m t : P Nat n} {off st : Nat} (h : chk5 w lam v n m t off st = true) :
    ∀ i < 2 ^ n, m.get i * dig w v (off + st * i) ≤ 2 ^ lam * t.get i := by
  induction n generalizing off st with
  | zero =>
    intro i hi
    rw [show i = 0 by simp at hi; exact hi, Nat.mul_zero, Nat.add_zero]
    exact Nat.le_of_ble_eq_true h
  | succ n ih =>
    unfold chk5 at h
    cases h1 : chk5 w lam v n m.1 t.1 off (Nat.add st st) with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      intro i hi
      rw [Nat.pow_succ] at hi
      rcases (by omega : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1) with e | e <;> rw [e]
      · rw [(get_two m _).1, (get_two t _).1]
        have := ih h1 (i / 2) (by omega)
        rwa [show Nat.add st st = st + st from rfl, Nat.add_mul, ← Nat.two_mul, Nat.mul_left_comm] at this
      · rw [(get_two m _).2, (get_two t _).2]
        have := ih h (i / 2) (by omega)
        rwa [show Nat.add st st = st + st from rfl, show Nat.add off st = off + st from rfl, Nat.add_assoc, Nat.add_mul, ← Nat.two_mul, Nat.mul_left_comm,
          Nat.add_comm st, ← Nat.mul_succ] at this

theorem chkA_ok {n : Nat} {M : P Nat 5} {V : P Nat n} {T : P (P Nat 5) n} (h : chkA M n V T = true) :
    ∀ t < 2 ^ n, chk5 80 6 (V.get t) 5 M (T.get t) 0 1 = true := by
  induction n with
  | zero => intro t _; rw [← chU_eq]; exact h
  | succ n ih =>
    unfold chkA at h
    cases h1 : chkA M n V.1 T.1 with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      intro i hi
      rw [Nat.pow_succ] at hi
      rcases (by omega : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1) with e | e <;> rw [e]
      · rw [(get_two V _).1, (get_two T _).1]; exact ih h1 (i / 2) (by omega)
      · rw [(get_two V _).2, (get_two T _).2]; exact ih h (i / 2) (by omega)

/-- Digits below `2 ^ Pb7`. -/
noncomputable def ble5 : (n : Nat) → P Nat n → Bool
  | 0, t => Nat.ble t (Nat.pow 2 129)
  | n + 1, t => match ble5 n t.1 with | true => ble5 n t.2 | false => false
/-- The digits as one number. -/
noncomputable def pk5 : (n : Nat) → P Nat n → Nat → Nat → Nat
  | 0, t, off, _ => Nat.mul t (Nat.pow 2 (Nat.mul 1600 off))
  | n + 1, t, off, st => Nat.add (pk5 n t.1 off (Nat.add st st)) (pk5 n t.2 (Nat.add off st) (Nat.add st st))
/-- The same functions without recursion, faster in the kernel. -/
noncomputable def bleU (t : P Nat 5) : Bool :=
    (and (and (and (and (and (Nat.ble t.1.1.1.1.1 (Nat.pow 2 129)) (Nat.ble t.1.1.1.1.2 (Nat.pow 2 129))) (and (Nat.ble t.1.1.1.2.1 (Nat.pow 2 129)) 
    (Nat.ble t.1.1.1.2.2 (Nat.pow 2 129)))) (and (and (Nat.ble t.1.1.2.1.1 (Nat.pow 2 129)) (Nat.ble t.1.1.2.1.2 (Nat.pow 2 129))) (and (Nat.ble 
    t.1.1.2.2.1 (Nat.pow 2 129)) (Nat.ble t.1.1.2.2.2 (Nat.pow 2 129))))) (and (and (and (Nat.ble t.1.2.1.1.1 (Nat.pow 2 129)) (Nat.ble t.1.2.1.1.2 
    (Nat.pow 2 129))) (and (Nat.ble t.1.2.1.2.1 (Nat.pow 2 129)) (Nat.ble t.1.2.1.2.2 (Nat.pow 2 129)))) (and (and (Nat.ble t.1.2.2.1.1 (Nat.pow 2 129)) 
    (Nat.ble t.1.2.2.1.2 (Nat.pow 2 129))) (and (Nat.ble t.1.2.2.2.1 (Nat.pow 2 129)) (Nat.ble t.1.2.2.2.2 (Nat.pow 2 129)))))) (and (and (and (and 
    (Nat.ble t.2.1.1.1.1 (Nat.pow 2 129)) (Nat.ble t.2.1.1.1.2 (Nat.pow 2 129))) (and (Nat.ble t.2.1.1.2.1 (Nat.pow 2 129)) (Nat.ble t.2.1.1.2.2 (Nat.pow 
    2 129)))) (and (and (Nat.ble t.2.1.2.1.1 (Nat.pow 2 129)) (Nat.ble t.2.1.2.1.2 (Nat.pow 2 129))) (and (Nat.ble t.2.1.2.2.1 (Nat.pow 2 129)) (Nat.ble 
    t.2.1.2.2.2 (Nat.pow 2 129))))) (and (and (and (Nat.ble t.2.2.1.1.1 (Nat.pow 2 129)) (Nat.ble t.2.2.1.1.2 (Nat.pow 2 129))) (and (Nat.ble t.2.2.1.2.1 
    (Nat.pow 2 129)) (Nat.ble t.2.2.1.2.2 (Nat.pow 2 129)))) (and (and (Nat.ble t.2.2.2.1.1 (Nat.pow 2 129)) (Nat.ble t.2.2.2.1.2 (Nat.pow 2 129))) (and 
    (Nat.ble t.2.2.2.2.1 (Nat.pow 2 129)) (Nat.ble t.2.2.2.2.2 (Nat.pow 2 129)))))))
noncomputable def pkU (t : P Nat 5) : Nat :=
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.1.1.1.1.1 (Nat.pow 2 0)) (Nat.mul t.1.1.1.1.2 (Nat.pow 2 25600))) (Nat.add (Nat.mul 
    t.1.1.1.2.1 (Nat.pow 2 12800)) (Nat.mul t.1.1.1.2.2 (Nat.pow 2 38400)))) (Nat.add (Nat.add (Nat.mul t.1.1.2.1.1 (Nat.pow 2 6400)) (Nat.mul t.1.1.2.1.2 
    (Nat.pow 2 32000))) (Nat.add (Nat.mul t.1.1.2.2.1 (Nat.pow 2 19200)) (Nat.mul t.1.1.2.2.2 (Nat.pow 2 44800))))) (Nat.add (Nat.add (Nat.add (Nat.mul 
    t.1.2.1.1.1 (Nat.pow 2 3200)) (Nat.mul t.1.2.1.1.2 (Nat.pow 2 28800))) (Nat.add (Nat.mul t.1.2.1.2.1 (Nat.pow 2 16000)) (Nat.mul t.1.2.1.2.2 (Nat.pow 
    2 41600)))) (Nat.add (Nat.add (Nat.mul t.1.2.2.1.1 (Nat.pow 2 9600)) (Nat.mul t.1.2.2.1.2 (Nat.pow 2 35200))) (Nat.add (Nat.mul t.1.2.2.2.1 (Nat.pow 2 
    22400)) (Nat.mul t.1.2.2.2.2 (Nat.pow 2 48000)))))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.2.1.1.1.1 (Nat.pow 2 1600)) (Nat.mul t.2.1.1.1.2 
    (Nat.pow 2 27200))) (Nat.add (Nat.mul t.2.1.1.2.1 (Nat.pow 2 14400)) (Nat.mul t.2.1.1.2.2 (Nat.pow 2 40000)))) (Nat.add (Nat.add (Nat.mul t.2.1.2.1.1 
    (Nat.pow 2 8000)) (Nat.mul t.2.1.2.1.2 (Nat.pow 2 33600))) (Nat.add (Nat.mul t.2.1.2.2.1 (Nat.pow 2 20800)) (Nat.mul t.2.1.2.2.2 (Nat.pow 2 46400))))) 
    (Nat.add (Nat.add (Nat.add (Nat.mul t.2.2.1.1.1 (Nat.pow 2 4800)) (Nat.mul t.2.2.1.1.2 (Nat.pow 2 30400))) (Nat.add (Nat.mul t.2.2.1.2.1 (Nat.pow 2 
    17600)) (Nat.mul t.2.2.1.2.2 (Nat.pow 2 43200)))) (Nat.add (Nat.add (Nat.mul t.2.2.2.1.1 (Nat.pow 2 11200)) (Nat.mul t.2.2.2.1.2 (Nat.pow 2 36800))) 
    (Nat.add (Nat.mul t.2.2.2.2.1 (Nat.pow 2 24000)) (Nat.mul t.2.2.2.2.2 (Nat.pow 2 49600)))))))
theorem pkU_eq (t : P Nat 5) : pkU t = pk5 5 t 0 1 := rfl
theorem ble5_and {n : Nat} (t : P Nat (n + 1)) : ble5 (n + 1) t = and (ble5 n t.1) (ble5 n t.2) := by
  show (match ble5 n t.1 with | true => ble5 n t.2 | false => false) = _
  cases ble5 n t.1 <;> rfl
theorem bleU_eq (t : P Nat 5) : bleU t = ble5 5 t := by
  simp only [ble5_and]; rfl
/-- `rep 8`. -/
noncomputable def rep8 : Nat := Nat.div (Nat.sub (Nat.pow 2 1600) 1) (Nat.sub (Nat.pow 2 200) 1)
theorem rep8_eq : Nat.beq rep8 (rep 8) = true := by decide +kernel

noncomputable def topB8 (t : P Nat 5) (V : Nat) : Bool :=
  match bleU t with
  | true => match Nat.beq V (Nat.mul rep8 (pkU t)) with
    | true => (match Nat.beq t.1.1.2.2.2 0, Nat.beq t.2.1.2.2.2 0, Nat.beq t.1.2.2.2.2 0, Nat.beq t.2.2.2.2.2 0 with | true, true, true, true => true | _, _, _, _ => false)
    | false => false
  | false => false
noncomputable def chkT : (n : Nat) → P (P Nat 5) n → P (P Nat 3) n → Bool
  | 0, t, Q => topB8 t Q.1.1.1
  | n + 1, t, Q => match chkT n t.1 Q.1 with | true => chkT n t.2 Q.2 | false => false

theorem ble5_ok {n : Nat} {t : P Nat n} (h : ble5 n t = true) (i : Nat) : t.get i ≤ 2 ^ 129 := by
  induction n generalizing i with
  | zero => exact Nat.le_of_ble_eq_true h
  | succ n ih =>
    unfold ble5 at h
    cases h1 : ble5 n t.1 with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      rcases (by omega : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1) with e | e <;> rw [e]
      · rw [(get_two t _).1]; exact ih h1 _
      · rw [(get_two t _).2]; exact ih h _

theorem S_two (m : Nat) (f : Nat → Nat) : S (List.range (2 * m)) f = (S (List.range m) fun j => f (2 * j)) + S (List.range m) fun j => f (2 * j + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.range_succ, List.range_succ, S_append, S_append, ih, List.range_succ, S_append, S_append]
    simp only [S_cons, S_nil]; omega

theorem pk5_ok {n : Nat} (t : P Nat n) (off st : Nat) : pk5 n t off st = S (List.range (2 ^ n)) fun i => t.get i * 2 ^ (1600 * (off + st * i)) := by
  induction n generalizing off st with
  | zero => show _ = _ * _ + 0; rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, S_two]
    show pk5 n t.1 off (st + st) + pk5 n t.2 (off + st) (st + st) = _
    rw [ih, ih]
    congr 1 <;> refine S_congr fun j _ => ?_
    · rw [(get_two t j).1, show off + (st + st) * j = off + st * (2 * j) by rw [Nat.add_mul, ← Nat.two_mul, Nat.mul_left_comm]]
    · rw [(get_two t j).2, show off + st + (st + st) * j = off + st * (2 * j + 1) by
        rw [Nat.add_mul, ← Nat.two_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_one]; omega]

theorem S_32 (a B : Nat → Nat) (h0 : a 28 = 0) (h1 : a 29 = 0) (h2 : a 30 = 0) (h3 : a 31 = 0) :
    S (List.range 32) (fun i => a i * B i) = S (List.range 28) fun i => a i * B i := by
  rw [show List.range 32 = List.range 28 ++ [28, 29, 30, 31] from rfl, S_append]
  simp only [S_cons, S_nil, h0, h1, h2, h3, Nat.zero_mul, Nat.add_zero]

theorem topB8_ok {t : P Nat 5} {V : Nat} (h : topB8 t V = true) : topB7 t V = true := by
  unfold topB8 at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      split at h
      · rename_i z0 z1 z2 z3
        rw [bleU_eq] at h1
        rw [pkU_eq, Nat.eq_of_beq_eq_true rep8_eq] at h2
        have hP : Pb7 = 129 := by unfold Pb7; rfl
        have hW : ∀ n, W * (8 * n) = 1600 * n := fun n => by unfold W; omega
        unfold topB7
        rw [Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun n _ => Nat.ble_eq_true_of_le (hP ▸ ble5_ok h1 n), ?_⟩
        rw [Nat.eq_of_beq_eq_true h2]
        rw [Nat.beq_eq]
        show Nat.mul (rep 8) (pk5 5 t 0 1) = _
        rw [pk5_ok]
        have e := S_32 t.get (fun i => 2 ^ (1600 * (0 + 1 * i))) (Nat.eq_of_beq_eq_true z0) (Nat.eq_of_beq_eq_true z1) (Nat.eq_of_beq_eq_true z2) (Nat.eq_of_beq_eq_true z3)
        refine (congrArg (Nat.mul (rep 8)) e).trans ?_
        generalize rep 8 = x
        show x * _ = _
        rw [← S_mul_left]
        refine S_congr fun n _ => ?_
        rw [Nat.zero_add, Nat.one_mul, ← Nat.pow_mul, hW]; generalize (2 : Nat) ^ (1600 * n) = y; rw [Nat.mul_comm (t.get n) x, Nat.mul_assoc]
      · cases h
    · cases h
  · cases h

theorem chkT_ok {n : Nat} {T : P (P Nat 5) n} {Q : P (P Nat 3) n} (h : chkT n T Q = true) : ∀ t < 2 ^ n, topB7 (T.get t) (Q.get t).1.1.1 = true := by
  induction n with
  | zero => intro t _; exact topB8_ok h
  | succ n ih =>
    unfold chkT at h
    cases h1 : chkT n T.1 Q.1 with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      intro i hi
      rw [Nat.pow_succ] at hi
      rcases (by omega : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1) with e | e <;> rw [e]
      · rw [(get_two T _).1, (get_two Q _).1]; exact ih h1 (i / 2) (by omega)
      · rw [(get_two T _).2, (get_two Q _).2]; exact ih h (i / 2) (by omega)

theorem topB_all {n m : Nat} {T : P (P Nat 5) n} {Q : P (P Nat 3) n} (h : chkT n T Q = true) (hm : Nat.ble m (2 ^ n) = true) :
    ∀ t < m, topB7 (T.get t) (Q.get t).1.1.1 = true := fun t ht => chkT_ok h t (Nat.lt_of_lt_of_le ht (Nat.le_of_ble_eq_true hm))

/-- `M` are the products of the factors and the units of the certificate. -/
theorem topOK.of {φ sg : Nat → Nat} (hφ : ∀ i, 28 ≤ i → φ i = 0) (M : P Nat 5) (hM : ((List.range 28).all fun i => Nat.beq (φ i * sg i) (M.get i)) = true)
    {n : Nat} {V : P Nat n} {T : P (P Nat 5) n} (h : chkA M n V T = true) : topOK φ sg 80 6 V T := ⟨hφ, by
  intro t ht
  rw [List.all_eq_true]; intro i hi
  have h1 := chk5_ok (chkA_ok h t ht) i (Nat.lt_trans (List.mem_range.1 hi) (by decide))
  have h2 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 hM i hi)
  rw [Nat.zero_add, Nat.one_mul, ← h2, Nat.mul_assoc] at h1
  exact Nat.ble_eq_true_of_le h1⟩

theorem surL_big {L LB : List (List (List Nat))} (h : (LB.all fun x => x.all fun y => Nat.ble y.length 28) = true) (g td : Nat) :
    ∀ n, 28 ≤ n → surL L LB g td n = 0 := fun n hn => by unfold surL; rw [facL_big h g td n hn, Nat.zero_sub]

/-! ## Tables

What the runs use of the table side: factors `L` (group of `M`'s king, type of `D`'s king, number of officers) and constants `c` for the types `lo ≤ td < hi`
of the square of `D`'s king. -/

def Tab1 (lo hi : Nat) (L LB : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → TabN1 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c
def Tab2 (lo hi : Nat) (L LB : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → TabN2 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c

theorem Tab1.at {lo hi : Nat} {L LB : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab1 lo hi L LB c) {tm td : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi) = true) : TabN1 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c := by
  simp only [Bool.and_eq_true] at hs
  exact h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2)
theorem Tab2.at {lo hi : Nat} {L LB : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab2 lo hi L LB c) {tm td : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi) = true) : TabN2 tm td (facL L (grp6 tm) td) (facL LB (grp6 tm) td) c := by
  simp only [Bool.and_eq_true] at hs
  exact h tm (Nat.le_of_ble_eq_true hs.1.1) td (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2)

/-- Constants of the two machines. -/
def c7E : Nat → Nat → Nat → Nat → Nat := c6N 0
def c7I : Nat → Nat → Nat → Nat → Nat := c6N 3
theorem c6N_E {td : Nat} (h : td < 3) : c6N td = c7E := by funext n a b f; unfold c7E c6N; rw [ite_eq_left h, ite_eq_left (by decide)]
theorem c6N_I {td : Nat} (h : 3 ≤ td) : c6N td = c7I := by funext n a b f; unfold c7I c6N; rw [ite_eq_right (by omega), ite_eq_right (by decide)]

theorem tab1E (h : TableS1E) : Tab1 0 3 fX fXB c7E := fun tm htm td _ htd l cc a b f h1 h2 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd (Nat.zero_le _) l cc a b f h1 h2 h3 h4 h5 h6 h7
  rw [c6N_E htd] at this; exact this
theorem tab1I (h : TableS1I) : Tab1 3 6 fX fXB c7I := fun tm htm td h0 htd l cc a b f h1 h2 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd h0 l cc a b f h1 h2 h3 h4 h5 h6 h7
  rw [c6N_I h0] at this; exact this
theorem tab2E (h : TableS2E) : Tab2 0 3 mX mXB c7E := fun tm htm td _ htd ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd (Nat.zero_le _) ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7
  rw [c6N_E htd] at this; exact this
theorem tab2I (h : TableS2I) : Tab2 3 6 mX mXB c7I := fun tm htm td h0 htd ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7 => by
  have := h tm htm td htd h0 ty l mk cc a b f h1 h2 h8 h3 h4 h5 h6 h7
  rw [c6N_I h0] at this; exact this

/-- Factor of a cell for the weights `wDN`: the weights become nearly whole numbers. -/
def cellEN (DK df dr td f r : Nat) : Nat :=
  match kdP DK df dr f r with
  | .rt _ _ => [53, 56, 25, 8, 50, 38].getD td 1 | .lt _ _ => [53, 56, 25, 8, 50, 38].getD td 1 | .kd => 1
  | .no => if absd f df * absd r dr = 2 then [60, 50, 54, 50, 13, 25].getD td 1 else 1

theorem RB.mkV {DK F R df dr : Nat} {val : Of → Nat} {E : Nat → Nat → Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat} (hv : ValOK val)
    (hs : (Nat.ble 1 K && Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 DK) = true)
    (hX : S (List.range 8) (fun s => VF7 H (fileG val E K DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) : RB DK F R df dr val K (R5.PP (eK7 E F R df dr)) H X := by
  simp only [Bool.and_eq_true] at hs
  exact RB.ofG hv E (Nat.le_of_ble_eq_true hs.1.1.1) (Nat.le_of_ble_eq_true hs.1.1.2) (Nat.le_of_ble_eq_true hs.1.2) (Nat.le_of_ble_eq_true hs.2) hX
theorem RB.mk1 {DK F R df dr : Nat} {val : Of → Nat} {e : Nat} {K : Nat} {H : PS → Nat → Nat} {X : Nat} (hv : ValOK val)
    (hs : (Nat.ble 1 K && Nat.blt dr 8) = true)
    (hX : S (List.range 8) (fun s => VF7 H (fileG1 val e K DK F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X) : RB DK F R df dr val K (EwB F R df dr e) H X := by
  simp only [Bool.and_eq_true] at hs
  exact RB.ofG1 hv e (Nat.le_of_ble_eq_true hs.1) (Nat.le_of_ble_eq_true hs.2) hX

/-- A pair of kings, at most one checker, with the check of the numbers. -/
theorem N1_pair {DK F R df dr p q z E0 e K v : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat}
    {X YT YF U : Nat} (hT : TabN1 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c)
    (r0 : RB DK F R df dr (val0 (ktyp df dr)) 1000 (R5.PP (eK7 (cellEN DK df dr (ktyp df dr)) F R df dr)) (Hv (hF (facL L g (ktyp df dr)) c K)) X)
    (rT : RB DK F R df dr (valC (ktyp df dr) p q true) (1000 * (p * q)) (EwB F R df dr e) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YT)
    (rF : RB DK F R df dr (valC (ktyp df dr) p q false) (1000 * (p * q)) (EwB F R df dr e) (Hv (hF (surL L LB g (ktyp df dr)) c K)) YF)
    (rU : RB DK F R df dr (valU (ktyp df dr) z) (1000 * z) (EwB F R df dr e) (Hv (hF (facL LB g (ktyp df dr)) c K)) U)
    (hE0 : Nat.beq E0 (R5.PP (eK7 (cellEN DK df dr (ktyp df dr)) F R df dr)) = true)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 E0) = true)
    (hv : Nat.ble (32 * p * z * EwB F R df dr e * X + 32 * q * z * E0 * YT + 32 * q * z * E0 * YF + 6 * p * E0 * U)
      (v * (2 ^ 25 * 2 ^ K * p * z * E0 * EwB F R df dr e)) = true) : CardLE (PosS DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  have hE : 0 < EwB F R df dr e := PP_pos fun f r => by
    unfold eK7; split
    · decide
    · exact Nat.le_of_ble_eq_true h6
  rw [← Nat.eq_of_beq_eq_true hE0] at r0
  exact (pairN1 (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5)
    (Nat.le_of_ble_eq_true h7) hE r0 rT rF rU).mono (fun _ h => h) (div_ble hv)

theorem N2_pair {DK F R df dr p q z e K v ρ : Nat} {L LB : List (List (List Nat))} {g : Nat} {c : Nat → Nat → Nat → Nat → Nat} {au : Nat → Au}
    {X YT YF U : Nat} (hT : TabN2 (ktyp F R) (ktyp df dr) (facL L g (ktyp df dr)) (facL LB g (ktyp df dr)) c) (hA : AuOK DK df dr au)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF (facL L g (ktyp df dr)) c K)) (fun f => fileP F R df dr f (au f)) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hYT : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fileC2 p q true F R df dr e) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YT)
    (hYF : S (List.range 8) (fun s => VF7 (Hv (hF (surL L LB g (ktyp df dr)) c K)) (fileC2 p q false F R df dr e) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ YF)
    (hU : S (List.range 8) (fun s => VF7 (Hv (hF (facL LB g (ktyp df dr)) c K)) (fileB2 F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ U)
    (hρ : S (Chess.DC.pats DK (qs df dr)) (fun q => rT q.ty) ≤ ρ)
    (hs : (Nat.blt df 8 && Nat.blt dr 8 && Nat.ble 1 q && Nat.ble q p && Nat.ble 2 z && Nat.ble 1 e && Nat.ble 1 DK) = true)
    (hv : Nat.ble (16 * q * z * EwB F R df dr e * X + 16 * p * z * EwP F R df dr * (ρ * YT) + 16 * p * z * EwP F R df dr * (ρ * YF) +
      6 * q * z ^ 2 * EwP F R df dr * (ρ * U)) (v * (1600 * 2 ^ 20 * 2 ^ K * q * z * EwP F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosP DK F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
  exact (pairN2 (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hT (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4)
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) hA hX hYT hYF hU hρ).mono (fun _ h => h) (div_ble hv)

/-- Castling: `L` at the numbers of the rooks of `M` and `D` on given squares. -/
def Tab3 (lo hi : Nat) (L : List (List (List Nat))) (c : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ tm < 6, ∀ td, lo ≤ td → td < hi → ∀ nw < 3, ∀ nb < 3, 0 < nw + nb → TabR tm td nw nb fun n a b f => facL L nw nb n * c n a b f

theorem Tab3.at {lo hi : Nat} {L : List (List (List Nat))} {c : Nat → Nat → Nat → Nat → Nat} (h : Tab3 lo hi L c) {tm td nw nb : Nat}
    (hs : (Nat.blt tm 6 && Nat.ble lo td && Nat.blt td hi && Nat.blt nw 3 && Nat.blt nb 3 && Nat.blt 0 (nw + nb)) = true) :
    TabR tm td nw nb fun n a b f => facL L nw nb n * c n a b f := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  exact h tm (Nat.le_of_ble_eq_true h1) td (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3) nw (Nat.le_of_ble_eq_true h4) nb
    (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6)

theorem S3_pair {mw mb : List (Nat × Nat)} {F R df dr e z : Nat} {c : Nat → Nat → Nat → Nat → Nat} {K : Nat} {φ : Nat → Nat} {X Y v : Nat}
    (hT : TabR (ktyp F R) (ktyp df dr) mw.length mb.length fun n a b f => φ n * c n a b f)
    (hX : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileR (mw ++ mb) F R df dr) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ X)
    (hY : S (List.range 8) (fun s => VF7 (Hv (hF φ c K)) (fileRB (mw ++ mb) F R df dr e z) 8 ⟨0, 0, 0, 0⟩ 0 s) ≤ Y)
    (hs : (decide (mw ++ mb).Nodup && Nat.ble 2 z && Nat.ble 1 e) = true)
    (hv : Nat.ble (16 * z * EwB F R df dr e * X + 6 * EwP F R df dr * Y) (v * (16 * 2 ^ 20 * 2 ^ K * z * EwP F R df dr * EwB F R df dr e)) = true) :
    CardLE (PosR mw mb F R df dr) v := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  exact (pairR (of_decide_eq_true h1) hT (hF_ok φ c K) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3) (Nat.two_pow_pos K) hX hY).mono
    (fun _ h => h) (div_ble hv)

/-- Both parts of a pair. -/
theorem pairN_mk {DK F R df dr c1 c2 c : Nat} (h1 : CardLE (PosS DK F R df dr) c1) (h2 : CardLE (PosP DK F R df dr) c2)
    (hc : Nat.ble (c1 + c2) c = true) : PairN DK F R df dr c := PairN.of h1 h2 (Nat.le_of_ble_eq_true hc)

end Chess.R7
