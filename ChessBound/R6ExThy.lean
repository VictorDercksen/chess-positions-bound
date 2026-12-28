import ChessBound.R6ExDef
import ChessBound.R6TabEnd
/-!
# Exact constants, part 2: the recursion

`NG w κ L`: the officers `L` are given to the two sides; `w` counts the letters of `M` by classes and colors, the letters of `D` are counted
exactly, with a start state. `NG_exch`: an officer with two classes and a free one of the same color can be exchanged for two officers
with one class. `NG_rec`: an officer with a class at `M`'s king is a free one minus the cases in which a man of `D` attacks from there.
-/

namespace Chess.R5.T.Ex
open Count
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000000

abbrev Cc := Fl × Bool
def cd (x : Of) : Cc := (x.d, x.dark)
def cm (x : Of) : Cc := (x.m, x.dark)

/-- Letters of `D` for the squares `Y`: none attacks, at most `M` promoted men, value `ψ` of their number. -/
def bs (q r n d l M : Nat) (ψ : Nat → Nat) (Y : List Cc) : Nat :=
  S (pi (Y.map fun _ => K4)) fun v => if hc (Y.zip v) ≤ 0 ∧ exS q r n d l (Y.zip v) ≤ M then ψ (exS q r n d l (Y.zip v)) else 0

def NG (w : Nat → List Cc → Nat) (κ : Ky) (L : List Of) : Nat :=
  S (spl L) fun p => bs κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (p.1.map cd)) (p.2.map cm)

/-- What is used of the letters of `M`. -/
structure Wok (w : Nat → List Cc → Nat) : Prop where
  perm : ∀ E {X X' : List Cc}, X.Perm X' → w E X = w E X'
  p3 : ∀ E X g c, w E ((g, c) :: X) ≤ w E ((.n, c) :: X)

/-! ## The letters of `D` -/

theorem bs_perm (q r n d l M : Nat) (ψ : Nat → Nat) {Y Y' : List Cc} (h : Y.Perm Y') : bs q r n d l M ψ Y = bs q r n d l M ψ Y' :=
  S_word_perm K4 h (fun z => if hc z ≤ 0 ∧ exS q r n d l z ≤ M then ψ (exS q r n d l z) else 0) fun z z' h => by
    simp only [hc_perm h, exS_perm _ _ _ _ _ h]

/-- The part of `bs` for one more man of kind `k` on a square of color `c` from which he does not attack. -/
def bk (q r n d l M : Nat) (ψ : Nat → Nat) (c : Bool) (k : Kind) (Y : List Cc) : Nat :=
  S (pi (Y.map fun _ => K4)) fun v => if hc (Y.zip v) ≤ 0 ∧ exS q r n d l (((.n, c), k) :: Y.zip v) ≤ M then
    ψ (exS q r n d l (((.n, c), k) :: Y.zip v)) else 0

theorem exS_cl (q r n d l : Nat) (x y : Fl) (c : Bool) (k : Kind) (z : List Cz) :
    exS q r n d l (((x, c), k) :: z) = exS q r n d l (((y, c), k) :: z) := by simp [exS, List.countP_cons]

theorem bs_cons (q r n d l M : Nat) (ψ : Nat → Nat) (x : Fl) (c : Bool) (Y : List Cc) :
    bs q r n d l M ψ ((x, c) :: Y) = S K4 fun k => if hits x k = true then 0 else bk q r n d l M ψ c k Y := by
  unfold bs
  rw [List.map_cons, S_pi_cons]
  apply S_congr; intro k _
  unfold bk
  simp only [List.zip_cons_cons]
  by_cases h : hits x k = true
  · rw [ite_eq_left h]
    apply S_eq_zero; intro v _
    apply ite_eq_right
    have : hc (((x, c), k) :: Y.zip v) = hc (Y.zip v) + 1 := by rw [hc_cons]; simp [h]
    omega
  · rw [ite_eq_right h]
    apply S_congr; intro v _
    have : hc (((x, c), k) :: Y.zip v) = hc (Y.zip v) := by rw [hc_cons]; simp [h]
    simp only [this, exS_cl q r n d l x .n]

theorem hits_n (k : Kind) : hits .n k = false := by cases k <;> rfl

theorem bs_free (q r n d l M : Nat) (ψ : Nat → Nat) (c : Bool) (Y : List Cc) :
    bs q r n d l M ψ ((.n, c) :: Y) = S K4 fun k => bk q r n d l M ψ c k Y := by
  rw [bs_cons]; apply S_congr; intro k _; rw [hits_n]; rfl

theorem bk_mono (q r n d l M : Nat) {ψ ψ' : Nat → Nat} (h : ∀ e, ψ e ≤ ψ' e) (c : Bool) (k : Kind) (Y : List Cc) :
    bk q r n d l M ψ c k Y ≤ bk q r n d l M ψ' c k Y := by
  unfold bk; apply S_mono; intro v _; split
  · exact h _
  · exact Nat.le_refl _

/-- The mixed terms of the exchange. -/
theorem bs_cross (q r n d l M : Nat) {ψ ψ' : Nat → Nat} (h : ∀ e, ψ e ≤ ψ' e) (f : Fl) (c : Bool) (Y : List Cc) :
    bs q r n d l M ψ ((.n, c) :: Y) + bs q r n d l M ψ' ((f, c) :: Y) ≤ bs q r n d l M ψ' ((.n, c) :: Y) + bs q r n d l M ψ ((f, c) :: Y) := by
  rw [bs_free, bs_free, bs_cons, bs_cons, ← S_add, ← S_add]
  apply S_mono; intro k _
  have := bk_mono q r n d l M h c k Y
  split <;> omega

/-! ## The exchange -/

theorem NG_perm {w : Nat → List Cc → Nat} (hw : Wok w) (κ : Ky) {L L' : List Of} (h : L.Perm L') : NG w κ L = NG w κ L' :=
  S_spl_perm h (fun X Y => bs κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (X.map cd)) (Y.map cm)) fun X X' Y Y' h1 h2 => by
    rw [bs_perm _ _ _ _ _ _ _ (h2.map cm)]; congr 1; funext e; exact hw.perm _ (h1.map cd)

theorem NG_exch {w : Nat → List Cc → Nat} (hw : Wok w) (κ : Ky) (f g : Fl) (c : Bool) (L : List Of) :
    NG w κ (⟨f, g, c⟩ :: ⟨.n, .n, c⟩ :: L) ≤ NG w κ (⟨f, .n, c⟩ :: ⟨.n, g, c⟩ :: L) := by
  let H : List Of → List Of → Nat := fun X Y => bs κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (X.map cd)) (Y.map cm)
  show S (spl _) (fun p => H p.1 p.2) ≤ S (spl _) fun p => H p.1 p.2
  rw [S_spl_cons, S_spl_cons, S_spl_cons _ L fun X Y => H (_ :: X) Y + H X (_ :: Y),
    S_spl_cons _ L fun X Y => H (_ :: X) Y + H X (_ :: Y)]
  apply S_mono; intro p _
  simp only [H, List.map_cons, cd, cm]
  have h1 := bs_cross κ.q κ.r κ.n κ.d κ.l κ.M (ψ := fun e => w (min κ.A (κ.C - e)) ((g, c) :: p.1.map cd))
    (ψ' := fun e => w (min κ.A (κ.C - e)) ((.n, c) :: p.1.map cd)) (fun e => hw.p3 _ _ g c) f c (p.2.map cm)
  have h2 : (fun e => w (min κ.A (κ.C - e)) ((g, c) :: (.n, c) :: p.1.map cd)) =
      fun e => w (min κ.A (κ.C - e)) ((.n, c) :: (g, c) :: p.1.map cd) := by
    funext e; exact hw.perm _ (List.Perm.swap _ _ _)
  rw [h2]
  omega

/-! ## The recursion -/

/-- One more man of `D` of kind `k` on color `c`. `none`: there is no way. -/
def Ky.add (κ : Ky) (k : Kind) (c : Bool) : Option Ky :=
  match k with
  | .rook => if κ.r < 2 then some { κ with t := κ.t - 1, r := κ.r + 1 } else if κ.M = 0 then none else some { κ with t := κ.t - 1, M := κ.M - 1, C := κ.C - 1 }
  | .queen => if κ.q < 1 then some { κ with t := κ.t - 1, q := κ.q + 1 } else if κ.M = 0 then none else some { κ with t := κ.t - 1, M := κ.M - 1, C := κ.C - 1 }
  | .knight => if κ.n < 2 then some { κ with t := κ.t - 1, n := κ.n + 1 } else if κ.M = 0 then none else some { κ with t := κ.t - 1, M := κ.M - 1, C := κ.C - 1 }
  | .bishop => if c then (if κ.d < 1 then some { κ with t := κ.t - 1, d := κ.d + 1 } else if κ.M = 0 then none else some { κ with t := κ.t - 1, M := κ.M - 1, C := κ.C - 1 })
      else (if κ.l < 1 then some { κ with t := κ.t - 1, l := κ.l + 1 } else if κ.M = 0 then none else some { κ with t := κ.t - 1, M := κ.M - 1, C := κ.C - 1 })
  | _ => none

/-- States are at most the numbers of men at the start of a game. -/
def Ky.ok (κ : Ky) : Prop := κ.q ≤ 1 ∧ κ.r ≤ 2 ∧ κ.n ≤ 2 ∧ κ.d ≤ 1 ∧ κ.l ≤ 1

/-- Value for a key that may be impossible. -/
def NGo (w : Nat → List Cc → Nat) (o : Option Ky) (L : List Of) : Nat := match o with | none => 0 | some κ => NG w κ L

theorem bk_up {q r n d l q' r' n' d' l' M : Nat} (ψ : Nat → Nat) (c : Bool) (k : Kind) (Y : List Cc)
    (h : ∀ z, exS q r n d l (((.n, c), k) :: z) = exS q' r' n' d' l' z) : bk q r n d l M ψ c k Y = bs q' r' n' d' l' M ψ Y := by
  unfold bk bs; simp only [h]

theorem bk_sat {q r n d l M : Nat} (ψ : Nat → Nat) (c : Bool) (k : Kind) (Y : List Cc)
    (h : ∀ z, exS q r n d l (((.n, c), k) :: z) = exS q r n d l z + 1) :
    bk q r n d l M ψ c k Y = if M = 0 then 0 else bs q r n d l (M - 1) (fun e => ψ (e + 1)) Y := by
  unfold bk bs; simp only [h]
  by_cases hM : M = 0
  · rw [ite_eq_left hM]; apply S_eq_zero; intro v _; apply ite_eq_right; omega
  · rw [ite_eq_right hM]; apply S_congr; intro v _
    by_cases h1 : hc (Y.zip v) ≤ 0 ∧ exS q r n d l (Y.zip v) + 1 ≤ M
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ⟨h2.1, by omega⟩]

/-- One more man of `D` changes the key. -/
theorem add_ok (w : Nat → List Cc → Nat) (κ : Ky) (hκ : κ.ok) (k : Kind) (hk : k ∈ K4) (c : Bool) (L : List Of) :
    NGo w (κ.add k c) L = S (spl L) fun p => bk κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (p.1.map cd)) c k (p.2.map cm) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hκ
  have sat : (∀ z, exS κ.q κ.r κ.n κ.d κ.l (((.n, c), k) :: z) = exS κ.q κ.r κ.n κ.d κ.l z + 1) →
      NGo w (if κ.M = 0 then none else some { κ with t := κ.t - 1, M := κ.M - 1, C := κ.C - 1 }) L =
        S (spl L) fun p => bk κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (p.1.map cd)) c k (p.2.map cm) := by
    intro h
    simp only [bk_sat _ c k _ h]
    by_cases hM : κ.M = 0
    · simp only [hM, ite_true, NGo]; rw [S_zero]
    · simp only [hM, ite_false, NGo, NG]
      apply S_congr; intro p _
      congr 1; funext e; congr 2; omega
  have up : ∀ q' r' n' d' l', (∀ z, exS κ.q κ.r κ.n κ.d κ.l (((.n, c), k) :: z) = exS q' r' n' d' l' z) →
      NGo w (some ⟨κ.t - 1, q', r', n', d', l', κ.A, κ.M, κ.C⟩) L =
        S (spl L) fun p => bk κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (p.1.map cd)) c k (p.2.map cm) := by
    intro q' r' n' d' l' h
    simp only [bk_up _ c k _ h, NGo, NG]
  rcases Typ.K4_cases hk with rfl | rfl | rfl | rfl
  · by_cases h : κ.n < 2
    · simp only [Ky.add, h, ite_true]; exact up _ _ _ _ _ fun z => by rw [← exS_N h3 (.n, c)]; simp [h]
    · simp only [Ky.add, h, ite_false]; exact sat fun z => by rw [← exS_N h3 (.n, c)]; simp [h]
  · cases c with
    | true =>
      by_cases h : κ.d < 1
      · simp only [Ky.add, h, ite_true]; exact up _ _ _ _ _ fun z => by rw [← exS_D h4 .n]; simp [h]
      · simp only [Ky.add, h, ite_true, ite_false]; exact sat fun z => by rw [← exS_D h4 .n]; simp [h]
    | false =>
      by_cases h : κ.l < 1
      · simp only [Ky.add, h, ite_true, Bool.false_eq_true, ite_false]; exact up _ _ _ _ _ fun z => by rw [← exS_L h5 .n]; simp [h]
      · simp only [Ky.add, h, Bool.false_eq_true, ite_false]; exact sat fun z => by rw [← exS_L h5 .n]; simp [h]
  · by_cases h : κ.r < 2
    · simp only [Ky.add, h, ite_true]; exact up _ _ _ _ _ fun z => by rw [← exS_R h2 (.n, c)]; simp [h]
    · simp only [Ky.add, h, ite_false]; exact sat fun z => by rw [← exS_R h2 (.n, c)]; simp [h]
  · by_cases h : κ.q < 1
    · simp only [Ky.add, h, ite_true]; exact up _ _ _ _ _ fun z => by rw [← exS_Q h1 (.n, c)]; simp [h]
    · simp only [Ky.add, h, ite_false]; exact sat fun z => by rw [← exS_Q h1 (.n, c)]; simp [h]

/-- The attacks along a class: sum over the kinds that attack. -/
def hitS (x : Fl) (φ : Kind → Nat) : Nat := match x with
  | .o => φ .rook + φ .queen | .g => φ .bishop + φ .queen | .h => φ .knight | .n => 0

theorem NG_rec (w : Nat → List Cc → Nat) (κ : Ky) (hκ : κ.ok) (x : Fl) (c : Bool) (L : List Of) :
    NG w κ (⟨x, .n, c⟩ :: L) + hitS x (fun k => NGo w (κ.add k c) L) = NG w κ (⟨.n, .n, c⟩ :: L) := by
  let H : List Of → List Of → Nat := fun X Y => bs κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (X.map cd)) (Y.map cm)
  have e1 : ∀ y : Fl, NG w κ (⟨y, .n, c⟩ :: L) = S (spl L) fun p => H (⟨y, .n, c⟩ :: p.1) p.2 + H p.1 (⟨y, .n, c⟩ :: p.2) := fun y =>
    S_spl_cons _ L H
  have mem : ∀ k ∈ K4, k ∈ K4 := fun _ h => h
  have e2 : hitS x (fun k => NGo w (κ.add k c) L) = S (spl L) fun p =>
      hitS x fun k => bk κ.q κ.r κ.n κ.d κ.l κ.M (fun e => w (min κ.A (κ.C - e)) (p.1.map cd)) c k (p.2.map cm) := by
    cases x <;> simp only [hitS, S_zero, S_add]
    · rw [add_ok w κ hκ .rook (by decide), add_ok w κ hκ .queen (by decide)]
    · rw [add_ok w κ hκ .bishop (by decide), add_ok w κ hκ .queen (by decide)]
    · rw [add_ok w κ hκ .knight (by decide)]
  rw [e1, e1, e2, ← S_add]
  apply S_congr; intro p _
  simp only [H, List.map_cons, cd, cm]
  rw [bs_cons, bs_free]
  cases x <;> simp [K4, hitS, hits] <;> omega

end Chess.R5.T.Ex
