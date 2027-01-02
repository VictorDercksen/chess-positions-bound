import ChessBound.Few.Four.Grid.Move

/-! A small language of certificates. Each expression denotes a mask of pairs,
all of which come from games. The expressions themselves carry no proof. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {D R : List Man} {w b : Sq} {c t : Color} {r : Castling} {m n : Nat}

/-- All the indicated pairs come from games. -/
def Good (r : Castling) (D : List Man) (t : Color) (m : Nat) : Prop :=
  ∀ w b, Has m w b → Fit D w b ∧ Reachable ⟨brd D w b,t,r,none⟩

theorem Good.zero : Good r D t 0 := fun _ _ h => (has_zero h).elim

theorem Good.or (h : Good r D t m) (g : Good r D t n) : Good r D t (m ||| n) :=
  fun w b e => (hit_or.mp e).elim (h w b) (g w b)

theorem Good.mono (h : Good r D t m) (g : ∀ w b, Has n w b → Has m w b) : Good r D t n :=
  fun w b e => h w b (g w b e)

abbrev Mat := List (Color × Kind)

/-- Men of the listed kinds on the squares given by the base 64 digits of p. -/
def place : Mat → Nat → List Man
  | [], _ => []
  | q :: M, p => ⟨q.1,q.2,p % 64⟩ :: place M (p / 64)

noncomputable def index (D : List Man) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun m _ x => Nat.add m.s (Nat.mul 64 x)) D

def kinds (D : List Man) : Mat := D.map fun m => (m.c,m.k)

theorem place_index (h : ∀ m ∈ D, m.s < 64) : place (kinds D) (index D) = D := by
  induction D with
  | nil => rfl
  | cons m D ih =>
    have lt := h m (by simp)
    change (⟨m.c,m.k,(m.s+64*index D) % 64⟩ : Man) :: place (kinds D) ((m.s+64*index D)/64) = _
    rw [show (m.s+64*index D) % 64 = m.s by omega,show (m.s+64*index D)/64 = index D by omega,
      ih (fun n hn => h n (by simp [hn]))]

/-- A family of rows already settled: those whose index is a set bit. -/
structure Claim where
  mat : Mat
  vis : Nat

/-- Test one bit of a long number. -/
def bit (x i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1

theorem bit_iff {x i : Nat} : bit x i = true ↔ x.testBit i = true := by
  rw [bit,Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  change (x >>> i) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]

/-- Kings with a right are at home. -/
noncomputable def stay (r : Castling) (m : Nat) : Nat :=
  force (cond (r.wk || r.wq) (Nat.land m (line true 4)) m) fun m =>
    cond (r.bk || r.bq) (Nat.land m (line false 60)) m

/-- The pairs that a claim is about: the last move can have been a step of a king without rights. -/
noncomputable def basis (r : Castling) (D : List Man) (t : Color) : Nat :=
  cond (match t with | .white => r.bk || r.bq | .black => r.wk || r.wq) 0 (stay r (base D t))

def Claim.Holds (r : Castling) (a : Claim) : Prop :=
  ∀ p, a.vis.testBit p = true → ∀ t, Good r (place a.mat p) t (basis r (place a.mat p) t)

structure Env where
  rights : Castling
  claims : List Claim
  seeds : List Nat

structure Env.Holds (E : Env) : Prop where
  claims : ∀ a ∈ E.claims, a.Holds E.rights
  seeds : ∀ n ∈ E.seeds, Reachable (Low.dec n)

/-- Reorder up to three men. -/
def perm (p : Nat) (D : List Man) : List Man :=
  match D with
  | [a,b] => cond (Nat.beq p 1) [b,a] [a,b]
  | [a,b,c] => cond (Nat.beq p 1) [b,a,c] (cond (Nat.beq p 2) [a,c,b] (cond (Nat.beq p 3) [c,a,b]
      (cond (Nat.beq p 4) [b,c,a] (cond (Nat.beq p 5) [c,b,a] [a,b,c]))))
  | D => D

theorem perm_perm (p : Nat) (D : List Man) : (perm p D).Perm D := by
  unfold perm
  split
  · rename_i a b
    cases Nat.beq p 1
    · exact .refl _
    · exact .swap ..
  · rename_i a b c
    cases Nat.beq p 1 <;> cases Nat.beq p 2 <;> cases Nat.beq p 3 <;> cases Nat.beq p 4 <;>
      cases Nat.beq p 5 <;> simp only [Bool.cond_true,Bool.cond_false] <;>
      first
      | exact .refl _
      | exact .swap ..
      | exact .cons _ (.swap ..)
      | exact (List.Perm.swap ..).trans (.cons _ (.swap ..))
      | exact (List.Perm.cons _ (.swap ..)).trans (.swap ..)
      | exact ((List.Perm.cons _ (.swap ..)).trans (.swap ..)).trans (.cons _ (.swap ..))
  · exact .refl _

theorem brd_perm {D E : List Man} (h : WF D) (h' : WF E) (p : D.Perm E) : brd D w b = brd E w b := by
  funext i
  by_cases q : ∃ m ∈ D, m.s = i.val
  · obtain ⟨m,hm,e⟩ := q
    rw [brd_man h hm e,brd_man h' (p.mem_iff.mp hm) e]
  · rw [brd_off (fun m hm e => q ⟨m,hm,e⟩),brd_off (fun m hm e => q ⟨m,p.mem_iff.mpr hm,e⟩)]

theorem WF.perm {D E : List Man} (h : WF D) (p : D.Perm E) : WF E :=
  ⟨fun m hm => h.lt m (p.mem_iff.mpr hm),(p.map Man.s).nodup_iff.mp h.nd,
    fun m hm => h.nk m (p.mem_iff.mpr hm)⟩

theorem Fit.perm {D E : List Man} (h : Fit D w b) (p : D.Perm E) : Fit E w b :=
  ⟨h.sep,fun m hm => h.fw m (p.mem_iff.mpr hm),fun m hm => h.fb m (p.mem_iff.mpr hm)⟩

theorem Good.perm {D E : List Man} (h : WF D) (p : D.Perm E) (g : Good r D t m) : Good r E t m := by
  intro w b e
  obtain ⟨f,hr⟩ := g w b e
  exact ⟨f.perm p,brd_perm h (h.perm p) p ▸ hr⟩

inductive Src
  /-- rows settled before, after reordering the men -/
  | claim (j q : Nat)
  /-- a game ending in this row -/
  | seed (j w b : Nat)
  | join (a b : Src)
  /-- a quiet step of the king that has just moved -/
  | king (a : Src)
  /-- that king has taken a man of kind k on v -/
  | take (v : Nat) (k : Kind) (a : Src)
  /-- the man brought to the front by q has come from x, where it had kind k, taking V -/
  | man (q x : Nat) (k : Kind) (V : Option Kind) (a : Src)
  /-- alternate the two kings, from a with White to move and b with Black to move -/
  | sweep (n : Nat) (a b : Src)

/-- Alternate both kings inside u (White to move) and v (Black to move). -/
noncomputable def grow {α : Type} (r : Castling) (u v : Nat) (f : Nat → Nat → α) (n : Nat) : Nat → Nat → α :=
  Nat.rec (motive := fun _ => Nat → Nat → α) f (fun _ ih x y =>
    force (off r .black y) fun y' => force (spreadB y') fun z =>
    force (Nat.lor x (Nat.land (off r .black z) u)) fun x =>
    force (off r .white x) fun x' => force (spreadW x') fun z =>
    force (Nat.lor y (Nat.land (off r .white z) v)) fun y => ih x y) n

def matEq : Mat → Mat → Bool
  | [], [] => true
  | a :: l, b :: k => same a.1 b.1 && a.2 == b.2 && matEq l k
  | _, _ => false

noncomputable def claimed (r : Castling) (D : List Man) (t : Color) : Option Claim → Nat
  | none => 0
  | some a => cond (matEq (kinds D) a.mat) (cond (force (index D) fun i => bit a.vis i) (basis r D t) 0) 0

def seeded (r : Castling) (D : List Man) (t : Color) (w b : Nat) : Option Nat → Nat
  | none => 0
  | some n => cond (far (Fin.ofNat 64 w) (Fin.ofNat 64 b) && Nat.ble (w+1) 64 && Nat.ble (b+1) 64 &&
      D.all (fun m => !Nat.beq m.s w && !Nat.beq m.s b) &&
      Low.same (Low.dec n) ⟨brd D (Fin.ofNat 64 w) (Fin.ofNat 64 b),t,r,none⟩)
      (Nat.pow 2 (Nat.add (Nat.mul 64 b) w)) 0

noncomputable def ask (D : List Man) (t : Color) (x : Nat) : Nat :=
  force (allow D t) fun u => force x fun x => Nat.land u x

noncomputable def raw (E : Env) (a : Src) : List Man → Color → Nat :=
  Src.rec (motive := fun _ => List Man → Color → Nat)
    (fun j q D t => claimed E.rights (perm q D) t E.claims[j]?)
    (fun j w b D t => seeded E.rights D t w b E.seeds[j]?)
    (fun _ _ x y D t => force (x D t) fun x => force (y D t) fun y => Nat.lor x y)
    (fun _ x D t => ask D t (force (off E.rights t.opp (x D t.opp)) fun m =>
      off E.rights t.opp (spread' (isW t.opp) m)))
    (fun v k _ x D t => force v fun v =>
      cond (Nat.ble (Nat.add v 1) 64 && !(k == .king) && !(sqs D).contains v)
        (ask D t (Nat.land (line (isW t.opp) v) (force (off E.rights t.opp (x (⟨t,k,v⟩ :: D) t.opp)) fun m =>
          off E.rights t.opp (spread' (isW t.opp) m)))) 0)
    (fun q x k V _ f D t => force x fun x =>
      match perm q D with
      | [] => 0
      | m :: R => cond (same m.c t.opp && Nat.ble (Nat.add x 1) 64 && !Nat.beq x m.s &&
          !(sqs R).contains x && !(V == some .king) && !(touch E.rights).contains x &&
          !(touch E.rights).contains m.s &&
          arrive m.c k m.k x m.s V R && (btw x m.s).all fun i => !(sqs R).contains i)
        (ask D t (force (cup exc (btw x m.s)) fun p =>
          force (f (withCap t V m.s (⟨m.c,k,x⟩ :: R)) t.opp) fun m => less m p)) 0)
    (fun n _ _ x y D t => force (allow D .white) fun u => force (allow D .black) fun v =>
      force (Nat.land u (x D .white)) fun x => force (Nat.land v (y D .black)) fun y =>
        grow E.rights u v (fun x y => cond (isW t) x y) n x y)
    a

/-! ## Soundness -/

theorem has_ask (h : WF D) : Has (ask D t m) w b ↔
    (Fit D w b ∧ kingSafe (brd D w b) t.opp = true) ∧ Has m w b := by
  rw [ask,force_eq,force_eq]
  change Has (_ &&& _) w b ↔ _
  rw [hit_and,has_allow h]

theorem king_good {V : Option Kind} {v : Nat} (h : WF D) (g : Good r (withCap t V v D) t.opp m)
    (hv : V = none ∨ (v < 64 ∧ n = line (isW t.opp) v)) :
    Good r D t (ask D t (if V = none then off r t.opp (spread' (isW t.opp) (off r t.opp m)) else
      n &&& off r t.opp (spread' (isW t.opp) (off r t.opp m)))) := by
  intro w b e
  obtain ⟨⟨f,safe⟩,e⟩ := (has_ask h).mp e
  refine ⟨f,?_⟩
  have e' : Has (off r t.opp (spread' (isW t.opp) (off r t.opp m))) w b ∧
      (V = none ∨ v = (at' (isW t.opp) w b).val) := by
    rcases hv with rfl|⟨hv,rfl⟩
    · exact ⟨by simpa using e,.inl rfl⟩
    · by_cases q : V = none
      · rw [ite_eq_left q] at e; exact ⟨e,.inl q⟩
      · rw [ite_eq_right q] at e
        obtain ⟨a,e⟩ := hit_and.mp e
        refine ⟨e,.inr ?_⟩
        have := (has_line (z := ⟨v,hv⟩)).mp a
        exact congrArg Fin.val this.symm
  obtain ⟨e,hv⟩ := e'
  obtain ⟨e,t1⟩ := has_off.mp e
  obtain ⟨z,st,e⟩ := has_spread.mp e
  obtain ⟨e,t2⟩ := has_off.mp e
  obtain ⟨fz,hr⟩ := g _ _ e
  have cap (x : Sq) (hx : x = at' (isW t.opp) w b) : withCap t V v D = withCap t V x.val D := by
    rcases hv with rfl|rfl
    · rfl
    · rw [hx]
  cases t with
  | white =>
    rw [cap b rfl] at fz hr
    exact black_move f fz hr st safe ⟨t2,t1⟩
  | black =>
    rw [cap w rfl] at fz hr
    exact white_move f fz hr st safe ⟨t2,t1⟩

theorem grow_good {α : Type} {f : Nat → Nat → α} {Q : α → Prop} (h : WF D) (n : Nat) {x y : Nat}
    (hx : Good r D .white x) (hy : Good r D .black y)
    (hf : ∀ x y, Good r D .white x → Good r D .black y → Q (f x y)) :
    Q (grow r (allow D .white) (allow D .black) f n x y) := by
  induction n generalizing x y with
  | zero => exact hf x y hx hy
  | succ n ih =>
    change Q (force (off r .black y) fun y' => force (spreadB y') fun z =>
      force (Nat.lor x (Nat.land (off r .black z) (allow D .white))) fun x =>
      force (off r .white x) fun x' => force (spreadW x') fun z =>
      force (Nat.lor y (Nat.land (off r .white z) (allow D .black))) fun y =>
      grow r (allow D .white) (allow D .black) f n x y)
    simp only [force_eq]
    have and_ask (t : Color) (q : Nat) : Good r D t (ask D t q) → Good r D t (Nat.land q (allow D t)) := by
      intro g
      apply g.mono
      intro w b e
      rw [ask,force_eq,force_eq]
      change Has (q &&& allow D t) w b at e
      change Has (allow D t &&& q) w b
      rw [hit_and] at e ⊢
      exact e.symm
    have hx' := hx.or (and_ask .white _ (by
      simpa using king_good (V := none) (v := 0) (n := 0) h hy (.inl rfl)))
    apply ih hx'
    refine hy.or (and_ask .black _ ?_)
    have k := king_good (t := .black) (V := none) (v := 0) (n := 0) h hx' (.inl rfl)
    rw [ite_eq_left rfl] at k
    exact k

theorem claimed_good {a : Option Claim} (h : WF D)
    (g : ∀ c, a = some c → c.Holds r) : Good r D t (claimed r D t a) := by
  cases a with
  | none => exact .zero
  | some a =>
    change Good r D t (cond (matEq (kinds D) a.mat) (cond (force (index D) fun i => bit a.vis i) (basis r D t) 0) 0)
    cases e : matEq (kinds D) a.mat
    · exact .zero
    rw [force_eq]
    cases q : bit a.vis (index D)
    · exact .zero
    have eq : ∀ k l : Mat, matEq k l = true → k = l := by
      intro k
      induction k with
      | nil => intro l h; cases l with
        | nil => rfl
        | cons _ _ => cases h
      | cons x k ih => intro l h; cases l with
        | nil => cases h
        | cons y l =>
          simp only [matEq,Bool.and_eq_true,beq_iff_eq] at h
          rw [ih l h.2,Prod.ext (same_iff.mp h.1.1) h.1.2]
    have x := g a rfl _ (bit_iff.mp q) t
    rw [← eq _ _ e,place_index h.lt] at x
    exact x

theorem seeded_good {n : Option Nat} {x y : Nat} (h : ∀ k, n = some k → Reachable (Low.dec k)) :
    Good r D t (seeded r D t x y n) := by
  cases n with
  | none => exact .zero
  | some n =>
    change Good r D t (cond _ _ _)
    generalize e : (far (Fin.ofNat 64 x) (Fin.ofNat 64 y) && Nat.ble (x+1) 64 && Nat.ble (y+1) 64 &&
      D.all (fun m => !Nat.beq m.s x && !Nat.beq m.s y) &&
      Low.same (Low.dec n) ⟨brd D (Fin.ofNat 64 x) (Fin.ofNat 64 y),t,r,none⟩) = z
    cases z
    · exact .zero
    simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at e
    obtain ⟨⟨⟨⟨sep,hx⟩,hy⟩,hm⟩,eq⟩ := e
    have hx : x < 64 := Nat.le_of_ble_eq_true hx
    have hy : y < 64 := Nat.le_of_ble_eq_true hy
    have ex : (Fin.ofNat 64 x).val = x := Nat.mod_eq_of_lt hx
    have ey : (Fin.ofNat 64 y).val = y := Nat.mod_eq_of_lt hy
    intro w b i
    change (2^(64*y+x)).testBit (64*b.val+w.val) = true at i
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at i
    have hw : w = Fin.ofNat 64 x := Fin.ext (by omega)
    have hb : b = Fin.ofNat 64 y := Fin.ext (by omega)
    subst hw; subst hb
    refine ⟨⟨sep,?_,?_⟩,Low.eq_of_same eq ▸ h n rfl⟩
    · intro m hm' e
      have := (hm m hm').1
      rw [Nat.beq_eq.mpr (e.trans ex)] at this; cases this
    · intro m hm' e
      have := (hm m hm').2
      rw [Nat.beq_eq.mpr (e.trans ey)] at this; cases this

theorem not_mem {l : List Nat} {n : Nat} (h : l.contains n = false) : n ∉ l :=
  fun q => by rw [List.contains_iff_mem.mpr q] at h; cases h

theorem raw_good {E : Env} (hE : E.Holds) (a : Src) :
    ∀ D t, WF D → Good E.rights D t (raw E a D t) := by
  induction a with
  | claim j q =>
    intro D t h
    have p := perm_perm q D
    have h' := h.perm p.symm
    refine Good.perm h' p (claimed_good h' ?_)
    intro c e
    exact hE.claims c (List.mem_of_getElem? e)
  | seed j w b =>
    intro D t _
    exact seeded_good fun k e => hE.seeds k (List.mem_of_getElem? e)
  | join a b x y =>
    intro D t h
    change Good _ _ _ (force (raw E a D t) fun x => force (raw E b D t) fun y => Nat.lor x y)
    rw [force_eq,force_eq]
    exact (x D t h).or (y D t h)
  | king a x =>
    intro D t h
    have k := king_good (t := t) (V := none) (v := 0) (n := 0) h (x D t.opp h) (.inl rfl)
    rw [ite_eq_left rfl] at k
    change Good _ _ _ (ask D t (force (off E.rights t.opp (raw E a D t.opp)) fun m =>
      off E.rights t.opp (spread' (isW t.opp) m)))
    rw [force_eq]
    exact k
  | take v k a x =>
    intro D t h
    change Good _ _ _ (force v fun v =>
      cond (Nat.ble (Nat.add v 1) 64 && !(k == .king) && !(sqs D).contains v)
        (ask D t (Nat.land (line (isW t.opp) v) (force (off E.rights t.opp (raw E a (⟨t,k,v⟩ :: D) t.opp))
          fun m => off E.rights t.opp (spread' (isW t.opp) m)))) 0)
    rw [force_eq,force_eq]
    cases e : (Nat.ble (Nat.add v 1) 64 && !(k == .king) && !(sqs D).contains v)
    · exact .zero
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at e
    have lt : v < 64 := Nat.le_of_ble_eq_true e.1.1
    have nv : v ∉ sqs D := fun q => by rw [List.contains_iff_mem.mpr q] at e; cases e.2
    have h' : WF (withCap t (some k) v D) := h.cap lt nv (fun q => e.1.2 (Option.some.inj q))
    have g := king_good (t := t) (V := some k) (v := v) h (x _ t.opp h') (.inr ⟨lt,rfl⟩)
    rw [ite_eq_right (by simp)] at g
    exact g
  | man q x k V a f =>
    intro D t h
    have p := perm_perm q D
    have h1 := h.perm p.symm
    change Good _ _ _ (force x fun x =>
      match perm q D with
      | [] => 0
      | m :: R => cond (same m.c t.opp && Nat.ble (Nat.add x 1) 64 && !Nat.beq x m.s &&
          !(sqs R).contains x && !(V == some .king) && !(touch E.rights).contains x &&
          !(touch E.rights).contains m.s &&
          arrive m.c k m.k x m.s V R && (btw x m.s).all fun i => !(sqs R).contains i)
        (ask D t (force (cup exc (btw x m.s)) fun p =>
          force (raw E a (withCap t V m.s (⟨m.c,k,x⟩ :: R)) t.opp) fun m => less m p)) 0)
    rw [force_eq]
    generalize perm q D = D1 at p h1
    cases D1 with
    | nil => exact .zero
    | cons m R =>
      simp only []
      generalize e : (same m.c t.opp && Nat.ble (Nat.add x 1) 64 && !Nat.beq x m.s &&
          !(sqs R).contains x && !(V == some .king) && !(touch E.rights).contains x &&
          !(touch E.rights).contains m.s &&
          arrive m.c k m.k x m.s V R && (btw x m.s).all fun i => !(sqs R).contains i) = z
      cases z
      · exact .zero
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,List.all_eq_true] at e
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨col,lt⟩,ne⟩,nR⟩,nV⟩,t1⟩,t2⟩,geo⟩,clear⟩ := e
      have lt : x < 64 := Nat.le_of_ble_eq_true lt
      obtain ⟨mc,mk,ms⟩ := m
      have col : mc = t.opp := same_iff.mp col
      subst col
      simp only at *
      have ms' : ms < 64 := h1.lt _ List.mem_cons_self
      have ne' : x ≠ ms := fun e => by rw [Nat.beq_eq.mpr e] at ne; cases ne
      have hR : WF R := ⟨fun m hm => h1.lt m (List.mem_cons_of_mem _ hm),(List.nodup_cons.mp h1.nd).2,
        fun m hm => h1.nk m (List.mem_cons_of_mem _ hm)⟩
      have kk : k ≠ .king := by rintro rfl; simp [arrive] at geo
      have h2 : WF (⟨t.opp,k,x⟩ :: R) := by
        have := hR.cap (t := t.opp) (V := some k) lt (not_mem nR) (fun q => kk (Option.some.inj q))
        exact this
      have h3 : WF (withCap t V ms (⟨t.opp,k,x⟩ :: R)) := by
        refine h2.cap ms' ?_ nV
        intro q
        rcases List.mem_cons.mp q with q|q
        · exact ne' q.symm
        · exact (List.nodup_cons.mp h1.nd).1 q
      have g := f _ t.opp h3
      rw [force_eq,force_eq]
      intro w b i
      obtain ⟨⟨fit,safe⟩,i⟩ := (has_ask h).mp i
      refine ⟨fit,?_⟩
      have fit1 := fit.perm p.symm
      have eq := brd_perm (w := w) (b := b) h h1 p.symm
      rw [eq] at safe ⊢
      obtain ⟨i,out⟩ := has_less.mp i
      obtain ⟨g1,g2⟩ := g w b i
      have g1' := g1
      have g2' := g2
      have tt : t = t.opp.opp := (opp_opp t).symm
      have res := man_step (c := t.opp) (x := ⟨x,lt⟩) (y := ⟨ms,ms'⟩) (V := V) (kk := k) (k := mk) (R := R)
        (w := w) (b := b) (r := E.rights) (fun e => ne' (congrArg Fin.val e)) h1 (by rw [opp_opp]; exact h3) fit1
        (by rw [opp_opp]; exact g1) (by rw [opp_opp]; exact g2) geo ?_ safe ⟨not_mem t1,not_mem t2⟩
      · rw [opp_opp] at res; exact res
      · intro j hj
        refine ⟨not_mem (clear _ hj),?_⟩
        have : ¬ Has (exc j.val) w b := fun q => out (has_cup.mpr ⟨_,hj,q⟩)
        rw [has_exc,not_or] at this
        exact ⟨fun q => this.1 q.symm,fun q => this.2 q.symm⟩
  | sweep n a b x y =>
    intro D t h
    change Good _ _ _ (force (allow D .white) fun u => force (allow D .black) fun v =>
      force (Nat.land u (raw E a D .white)) fun x => force (Nat.land v (raw E b D .black)) fun y =>
        grow E.rights u v (fun x y => cond (isW t) x y) n x y)
    simp only [force_eq]
    apply grow_good (Q := fun m => Good E.rights D t m) h n
      ((x D .white h).mono fun _ _ e => (hit_and.mp e).2)
      ((y D .black h).mono fun _ _ e => (hit_and.mp e).2)
    intro x y hx hy
    cases t
    · exact hx
    · exact hy

end Chess.Few.Four.Grid
