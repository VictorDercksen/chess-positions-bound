import ChessBound.R7Mask
/-!
# The evaluation of a file with variable operations

The kernel compares the written out function of a file with `leafG` for variable operations. So it can not unfold them.
-/

namespace Chess.R7
open Count R5 R6

/-! ## Variable operations -/

noncomputable def trP : (b : Nat) → (Nat → Nat) → P Nat b
  | 0, f => f 0
  | b + 1, f => (trP b fun i => f (2 * i), trP b fun i => f (2 * i + 1))

noncomputable section
variable (ad ml sr sl ld : Nat → Nat → Nat)

def mulG (e x : Nat) : Nat := match Nat.beq e 1 with | true => x | false => ml e x
def lPG (m h b : Nat) : Nat := ad (ld b m) (ld (sr b h) m)

def uOG (M : Nat → Nat) (p : Km) (o w a : Nat) : Nat :=
  match p with
  | .fr => match Nat.beq o 8 with | true => sr a Rm | false => sr (ml a o) Rw
  | .rr t => sr (ml (ld a (M t)) (o + w * 2 ^ (W * 2 ^ t))) Rw
  | .ll t => sr (ad (ml (ld a (M t)) o) (ml (ld (sr a (W * 2 ^ t)) (M t)) w)) Rw

def uPG (M : Nat → Nat) (p : Km) (e b : Nat) : Nat :=
  match p with
  | .fr => mulG ml e b
  | .rr t => ml (ld b (M t)) (e * (1 + 2 ^ (W * 2 ^ t)))
  | .ll t => mulG ml e (lPG ad sr ld (M t) (W * 2 ^ t) b)

def uKG (M : Nat → Nat) (p : Km) (a : Nat) : Nat :=
  match p with
  | .fr => a
  | .rr t => ml (ld a (M t)) (1 + 2 ^ (W * 2 ^ t))
  | .ll t => lPG ad sr ld (M t) (W * 2 ^ t) a

/-- The parts are only computed when they are used. -/
def uTG (M : Nat → Nat) (p : Km) (tm : Tm) (A B X : Nat → Nat) : Nat :=
  match tm with
  | .em e j => mulG ml e (A j)
  | .of o w j => uOG ad ml sr ld M p o w (A j)
  | .pn e j => uPG ad ml sr ld M p e (B j)
  | .wp e j => uPG ad ml sr ld M p e (X j)
  | .kd j => uKG ad ml sr ld M p (A j)
  | .km j => sl (ld (sr (A j) (W * 1)) (M 3)) (W * 1)

def uLG (M : Nat → Nat) (p : Km) (l : List Tm) (A B X : Nat → Nat) : Nat :=
  match l with
  | [] => 0
  | tm :: l => l.foldl (fun s tm => ad s (uTG ad ml sr sl ld M p tm A B X)) (uTG ad ml sr sl ld M p tm A B X)

def uGG (M : Nat → Nat) : List Cl → (Nat → Nat → Nat) → (Nat → Nat → Nat → Nat) → Nat → Nat
  | [], N, _, j => N 0 j
  | c :: cs, N, X, j => uLG ad ml sr sl ld M c.p (c.tm j) (uGG M cs N X) (uGG M cs (fun t => N (t + 1)) fun k => X (k + 1))
      (uGG M cs (X 0) fun _ _ _ => 0)

def pInG (M : Nat → Nat) (a : Nat) : Nat := ml (ld (sr a (W * 7)) (M 3)) (1 + 1 * 2 ^ (W * 1))
def pOutG (M : Nat → Nat) (a : Nat) : Nat := sl (ad (ld a (M 3)) (ld (sr a (W * 1)) (M 3))) (W * 7)

def uInG (M : Nat → Nat) (kg : Bool) (cs : List Cl) (out : List (Option Nat)) (A : Nat → Nat → Nat) (s : Nat) : Nat :=
  let o := fun (N : Nat → Nat) (s : Nat) => match out.getD s none with | some j => N j | none => 0
  match kg with
  | true => pOutG ad sr sl ld M (uGG ad ml sr sl ld M cs
      (fun t s => pInG ml sr ld M (match Nat.blt t 7 with | true => o (A t) s | false => 0)) (fun _ _ _ => 0) s)
  | false => uGG ad ml sr sl ld M cs (fun t s => match Nat.blt t 7 with | true => o (A t) s | false => 0)
      (fun k t s => match cs.any Cl.sp && Nat.ble (k + t) 5 with | true => o (A (xt k t)) s | false => 0) s

noncomputable def uETG (M : Nat → Nat) (f : Fr) (A : Nat → Nat → Nat) (j : Nat) : Nat :=
  match f.inn.getD j [] with
  | [] => 0
  | s :: l => l.foldl (fun a s => ad a (uInG ad ml sr sl ld M f.kg f.cs f.out A s)) (uInG ad ml sr sl ld M f.kg f.cs f.out A s)

noncomputable def rndG (s x : Nat) : Nat := ld (sr (ad x (Nat.mul rp7 (2 ^ s - 1))) s) (Nat.mul rpL (2 ^ (W - s) - 1))

/-- The states `L` of a file; the arguments are a tree, first the place `σ j` of the state `j` behind the file, then the type. -/
noncomputable def GG (M : Nat → Nat) (f : Fr) (s : Nat) (a b : Nat) (σ : Nat → Nat) (x : P (P Nat 4) a) (L : List (Option Nat)) : P Nat b :=
  trP b (fun i => match L.getD i none with
    | some j => rndG ad sr ld s (uETG ad ml sr sl ld M f (fun τ j => (x.get (σ j)).get τ) j)
    | none => 0)
end

theorem mulG_eq (e x : Nat) : mulG Nat.mul e x = mulE e x := by
  unfold mulG mulE
  by_cases h : e = 1
  · subst h; rfl
  · rw [show Nat.beq e 1 = false from Bool.eq_false_iff.2 fun g => h (Nat.eq_of_beq_eq_true g), ite_eq_right h]

theorem uTG_eq (M : Nat → Nat) (p : Km) (tm : Tm) (A B X : Nat → Nat) :
    uTG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M p tm A B X = uT M p tm (A tm.j) (B tm.j) (X tm.j) := by
  have hP : ∀ e b, uPG Nat.add Nat.mul Nat.shiftRight Nat.land M p e b = uP M p e b := by
    intro e b
    cases p <;> simp only [uPG, uP, mulG_eq] <;> rfl
  cases tm with
  | em e j => exact mulG_eq _ _
  | of o w j =>
    cases p with
    | fr =>
      simp only [uTG, uOG, uT, uO]
      by_cases h : o = 8
      · subst h; rfl
      · rw [show Nat.beq o 8 = false from Bool.eq_false_iff.2 fun g => h (Nat.eq_of_beq_eq_true g), ite_eq_right h]; rfl
    | rr t => rfl
    | ll t => rfl
  | pn e j => exact hP _ _
  | wp e j => exact hP _ _
  | kd j => cases p <;> rfl
  | km j => rfl

theorem uGG_eq (M : Nat → Nat) (cs : List Cl) (N : Nat → Nat → Nat) (X : Nat → Nat → Nat → Nat) (j : Nat) :
    uGG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M cs N X j = uG M cs N X j := by
  induction cs generalizing N X j with
  | nil => rfl
  | cons c cs ih =>
    simp only [uGG, uG]
    unfold uLG uL
    cases c.tm j with
    | nil => rfl
    | cons tm l => simp only [uTG_eq, ih]

theorem uETG_eq (M : Nat → Nat) (f : Fr) (A : Nat → Nat → Nat) (j : Nat) :
    uETG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M f A j = uET M f A j := by
  have h : uInG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land M f.kg f.cs f.out A = uIn M f A := by
    funext s
    unfold uInG uIn
    cases f.kg with
    | true => simp only [uGG_eq]; rfl
    | false => simp only [uGG_eq]; rfl
  unfold uETG uET
  rw [h]
  cases f.inn.getD j [] <;> rfl

theorem rndG_eq (s x : Nat) : rndG Nat.add Nat.shiftRight Nat.land s x = rnd7 s x := by
  unfold rndG rnd7 rnd
  rw [← Nat.eq_of_beq_eq_true rp7_eq, ← Nat.eq_of_beq_eq_true rpL_eq]

theorem trP_get (b : Nat) (f : Nat → Nat) (i : Nat) (h : i < 2 ^ b) : (trP b f).get i = f i := by
  induction b generalizing f i with
  | zero => have : i = 0 := by simpa using h
            subst this; rfl
  | succ b ih =>
    have h1 : i / 2 < 2 ^ b := by rw [Nat.pow_succ] at h; omega
    simp only [trP, P.get]
    split
    · rename_i e
      refine (ih _ _ h1).trans ?_
      have : Nat.mod i 2 = 0 := Nat.eq_of_beq_eq_true e
      have : i % 2 = 0 := this
      show f (2 * (i / 2)) = _
      congr 1; omega
    · rename_i e
      refine (ih _ _ h1).trans ?_
      have : ¬ i % 2 = 0 := fun h => by
        rw [show Nat.beq (Nat.mod i 2) 0 = true from by rw [show Nat.mod i 2 = 0 from h]; rfl] at e; cases e
      show f (2 * (i / 2) + 1) = _
      congr 1; omega

/-- The function `G` computes the states `L` of the file `f`: entry `i` of the result is state `L i`. -/
def GOK (f : Fr) (s a b : Nat) (σ : Nat → Nat) (L : List (Option Nat)) (G : P (P Nat 4) a → P Nat b) : Prop :=
  ∀ x, ∀ i < 2 ^ b, ∀ j, L.getD i none = some j → (G x).get i = rnd7 s (uET MM f (fun τ j => (x.get (σ j)).get τ) j)

theorem GOK.of {f : Fr} {s a b : Nat} {σ : Nat → Nat} {L : List (Option Nat)} {G : P (P Nat 4) a → P Nat b}
    (h : ∀ x, G x = GG Nat.add Nat.mul Nat.shiftRight Nat.shiftLeft Nat.land MM f s a b σ x L) : GOK f s a b σ L G := by
  intro x i hi j hj
  rw [h]
  unfold GG
  rw [trP_get _ _ _ hi, hj]
  show rndG _ _ _ _ _ = _
  rw [rndG_eq, uETG_eq]

end Chess.R7
