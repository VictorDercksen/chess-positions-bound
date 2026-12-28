import ChessBound.R6Iface
import ChessBound.R6ConstE
/-!
# Interface with exact constants for both machines

Two machines: `E` for the types 0 to 2 of `D`'s king, `I` for 3 to 5. The statements are the same for both; they are separate because they are proved separately.

Differences to `TableS1`, `TableS2` of `R6Iface`:
* constants `c6N` and factors `fac6N`, `mfac6N` of `R6ConstE`, new weights `wDN` at `D`'s king in S1 (S2 keeps `wt62`);
* hypothesis `Col6E`: also the diagonal first men at `M`'s king have the color of its square;
* the exact constants hold for shapes with at most as many doubly classified officers as free ones in EACH color (`badC l = false`). For the other
  shapes the bound without colors is used: same constant and weights, larger factor `facB6N`, `mfacB6N`. The surplus depends on `n` and on the types of the
  kings, it is at most `rhoS1`, `rhoS2` per mille and 0 for `n ≤ 18` (`facB6N_le`, `mfacB6N_le`);
* the term for shapes that are bad without regard to colors is the old one, `3 * bad6 l`. If `badC l = false`, it is 0 (`bad6_zero`).
-/

namespace Chess.R6
open Count R5 T

/-! ## Constants, factors, weights -/

def c6N (td n a b f : Nat) : Nat := ((((if td < 3 then cXE else cXI).getD n []).getD a []).getD b []).getD f 0
def fac6N (tm td n : Nat) : Nat := ((fX.getD (grp6 tm) []).getD td []).getD n 0
def facB6N (tm td n : Nat) : Nat := ((fXB.getD (grp6 tm) []).getD td []).getD n 0
def mfac6N (tm td n : Nat) : Nat := ((mX.getD (grp6 tm) []).getD td []).getD n 0
def mfacB6N (tm td n : Nat) : Nat := ((mXB.getD (grp6 tm) []).getD td []).getD n 0

/-- Weight of a class at `D`'s king of type `td`, times 1000, for shapes with at most one checker. -/
def wDN (td : Nat) : Fl → Nat
  | .n => 1000 | .h => [952, 940, 935, 930, 923, 920].getD td 0 | _ => [915, 895, 880, 875, 860, 855].getD td 0

def wt6N (td : Nat) (l : List Of) : Nat := (l.map fun x => wM x.m * wDN td x.d).prod

/-! ## Colors and bad shapes -/

/-- Colors: `c'` is the color of the square of `M`'s king, `c` that of `D`'s king. Nothing is said about orthogonal lines. -/
structure Col6E (c : Bool) (l : List Of) : Prop where
  m : ∃ c', ∀ x ∈ l, (x.m = .g → x.dark = c') ∧ (x.m = .h → x.dark = !c')
  d : ∀ x ∈ l, (x.d = .g → x.dark = c) ∧ (x.d = .h → x.dark = !c)

theorem Col6E.col6 {c : Bool} {l : List Of} (h : Col6E c l) : Col6 c l :=
  ⟨let ⟨c', hc⟩ := h.m; ⟨!c', fun x hx hh => (hc x hx).2 hh⟩, h.d⟩

/-- Officers on squares of color `X` with a class at both kings, and those without a class. -/
def dblX (X : Bool) (l : List Of) : Nat := l.countP fun x => (x.dark == X) && (decide (x.m ≠ .n) && decide (x.d ≠ .n))
def freX (X : Bool) (l : List Of) : Nat := l.countP fun x => (x.dark == X) && (decide (x.m = .n) && decide (x.d = .n))

/-- In one of the colors there are more doubly classified officers than free ones. -/
def badC (l : List Of) : Bool := !(decide (dblX true l ≤ freX true l) && decide (dblX false l ≤ freX false l))

theorem badC_false {l : List Of} : badC l = false ↔ ∀ X, dblX X l ≤ freX X l := by
  unfold badC
  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h X => by cases X; exact h.2; exact h.1, fun h => ⟨h true, h false⟩⟩

theorem countP_color (l : List Of) (q : Of → Bool) :
    l.countP q = l.countP (fun x => (x.dark == true) && q x) + l.countP fun x => (x.dark == false) && q x := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]; cases x.dark <;> cases q x <;> simp <;> omega

theorem bad6_zero {l : List Of} (h : badC l = false) : bad6 l = 0 := by
  have h := badC_false.1 h
  have h1 := h true
  have h2 := h false
  have e1 : dbl6 l = dblX true l + dblX false l := countP_color l _
  have e2 : fre6 l = freX true l + freX false l := countP_color l _
  unfold bad6
  exact ite_eq_left (by omega)

/-! ## The surplus for shapes that are bad in one color -/

theorem fac_le_aux {F B : List (List (List Nat))} {r : List Nat} (h : ((List.range 3).all fun g => (List.range 6).all fun d => (List.range 27).all fun n =>
      Nat.ble (((B.getD g []).getD d []).getD n 0 * 1000) (((F.getD g []).getD d []).getD n 0 * (1000 + r.getD n 0))) = true)
    (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) :
    ((B.getD (grp6 tm) []).getD td []).getD n 0 * 1000 ≤ ((F.getD (grp6 tm) []).getD td []).getD n 0 * (1000 + r.getD n 0) :=
  Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h (grp6 tm)
    (List.mem_range.2 (by unfold grp6; split; (exact Nat.zero_lt_succ _); (split <;> omega)))) td (List.mem_range.2 hd)) n (List.mem_range.2 hn))

theorem facB6N_le (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) : facB6N tm td n * 1000 ≤ fac6N tm td n * (1000 + rhoS1.getD n 0) :=
  fac_le_aux (F := fX) (B := fXB) (r := rhoS1) (by decide +kernel) tm hd hn

theorem mfacB6N_le (tm : Nat) {td n : Nat} (hd : td < 6) (hn : n < 27) : mfacB6N tm td n * 1000 ≤ mfac6N tm td n * (1000 + rhoS2.getD n 0) :=
  fac_le_aux (F := mX) (B := mXB) (r := rhoS2) (by decide +kernel) tm hd hn

/-! ## Statements -/

/-- S1 for the types `lo ≤ td < hi` of `D`'s king. -/
def TableS1N (lo hi : Nat) : Prop := ∀ tm < 6, ∀ td < hi, lo ≤ td → ∀ (l : List Of) (c : Bool) (a b f : Nat), Few6 tm td l → Col6E c l →
  l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 32 * 2 ^ 20 * 8000 ^ l.length ≤
    (if badC l = true then facB6N tm td l.length else fac6N tm td l.length) * c6N td l.length a b f * wt6N td l * (32 + 3 * bad6 l)

/-- S2 for the types `lo ≤ td < hi` of `D`'s king. -/
def TableS2N (lo hi : Nat) : Prop := ∀ tm < 6, ∀ td < hi, lo ≤ td → ∀ (ty : DC.PTy) (l : List Of) (mk : List Mark) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6E c l → MkOK ty c mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l mk * 16 * 100 * 2 ^ 20 * 512 ^ l.length ≤
    (if badC l = true then mfacB6N tm td (l.length + mk.length) else mfac6N tm td (l.length + mk.length)) * c6N td (l.length + mk.length) a b f * rT ty *
      wt62 l * (16 + 3 * bad6 l)

def TableS1E : Prop := TableS1N 0 3
def TableS1I : Prop := TableS1N 3 6
def TableS2E : Prop := TableS2N 0 3
def TableS2I : Prop := TableS2N 3 6

end Chess.R6
