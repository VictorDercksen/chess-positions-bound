import ChessBound.Few.Four.Grid.Source
import ChessBound.Few.Four.Grid.Dead
import ChessBound.Few.Four.Grid.Tally

/-! Check whole lists of rows. Certificates are packed numbers. Decoding them needs
no proof, since every decoded expression is sound. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {D R : List Man} {w b : Sq} {c t : Color} {r : Castling} {E : Env}

def kindOf (n : Nat) : Kind :=
  cond (Nat.beq n 0) .pawn (cond (Nat.beq n 1) .knight (cond (Nat.beq n 2) .bishop
    (cond (Nat.beq n 3) .rook .queen)))

def takenOf (n : Nat) : Option Kind := cond (Nat.beq n 0) none (some (kindOf (Nat.sub n 1)))

/-- Bits i to i+k-1 of a number, with m = 2^k-1. -/
def part (x i m : Nat) : Nat := Nat.land (Nat.shiftRight x i) m

/-- Read words of 28 bits. A leaf starts a new expression, the other words act on it. -/
noncomputable def read (fuel : Nat) : Nat → Option Src → List Src → List Src :=
  Nat.rec (motive := fun _ => Nat → Option Src → List Src → List Src)
    (fun _ s l => match s with | none => l | some s => s :: l)
    (fun _ ih x s l => force (Nat.land x 0xfffffff) fun u => force (Nat.shiftRight x 28) fun y =>
      force (Nat.land u 7) fun o =>
      cond (Nat.beq o 1) (force (part u 3 1023) fun j => force (part u 13 7) fun q =>
        ih y (some (.claim j q)) (match s with | none => l | some s => s :: l))
      (cond (Nat.beq o 2) (force (part u 3 4095) fun j => force (part u 15 63) fun w =>
        force (part u 21 63) fun b =>
        ih y (some (.seed j w b)) (match s with | none => l | some s => s :: l))
      (match s with
        | none => []
        | some s =>
          cond (Nat.beq o 3) (ih y (some (.king s)) l)
          (cond (Nat.beq o 4) (force (part u 3 63) fun v => force (part u 9 7) fun k =>
            ih y (some (.take v (kindOf k) s)) l)
          (cond (Nat.beq o 5) (force (part u 3 7) fun q => force (part u 6 63) fun v =>
            force (part u 12 7) fun k => force (part u 15 7) fun a =>
            ih y (some (.man q v (kindOf k) (takenOf a) s)) l)
          (match s with | s => s :: l)))))) fuel

noncomputable def pool (E : Env) (D : List Man) (t : Color) (l : List Src) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ x => force x fun x => force (raw E a D t) fun y => Nat.lor x y) l

theorem pool_good (hE : E.Holds) (h : WF D) (l : List Src) : Good E.rights D t (pool E D t l) := by
  induction l with
  | nil => exact .zero
  | cons a l ih =>
    change Good _ _ _ (force (pool E D t l) fun x => force (raw E a D t) fun y => Nat.lor x y)
    rw [force_eq,force_eq]
    exact ih.or (raw_good hE a D t h)

/-- One row: the square index, the number of extra king rounds, the certificates for White
and Black to move with their lengths, and the positions ruled out one by one. -/
structure Row where
  p : Nat
  n : Nat
  la : Nat
  a : Nat
  lb : Nat
  b : Nat
  da : List Nat := []
  db : List Nat := []

/-- Everything that the certificate yields, for both turns. -/
noncomputable def settle {α : Type} (E : Env) (e : Row) (D : List Man) (f : Nat → Nat → α) : α :=
  force (allow D .white) fun u => force (allow D .black) fun v =>
  force (Nat.land u (pool E D .white (read e.la e.a none []))) fun x =>
  force (Nat.land v (pool E D .black (read e.lb e.b none []))) fun y =>
    grow E.rights u v f e.n x y

theorem Good.land {m u : Nat} (h : Good r D t m) : Good r D t (Nat.land u m) :=
  h.mono fun _ _ e => (hit_and.mp e).2

theorem settle_good {α : Type} {Q : α → Prop} {f : Nat → Nat → α} (hE : E.Holds) (h : WF D) (e : Row)
    (hf : ∀ x y, Good E.rights D .white x → Good E.rights D .black y → Q (f x y)) :
    Q (settle E e D f) := by
  simp only [settle,force_eq]
  exact grow_good h _ (pool_good hE h _).land (pool_good hE h _).land hf

def solid (M : Mat) : Bool := M.all fun q => q.2 != .king

noncomputable def apart' : List Man → Bool :=
  List.rec (motive := fun _ => Bool) true (fun m R ih => cond (clash R m.s) false ih)

/-- The row with the given index, with every square reduced to a numeral. -/
noncomputable def placed {α : Type} (M : Mat) : Nat → (List Man → α) → α :=
  List.rec (motive := fun _ => Nat → (List Man → α) → α) (fun _ f => f [])
    (fun q _ ih p f => force (Nat.mod p 64) fun s => force (Nat.div p 64) fun p =>
      ih p fun R => f (⟨q.1,q.2,s⟩ :: R)) M

theorem placed_eq {α : Type} {M : Mat} {p : Nat} {f : List Man → α} : placed M p f = f (place M p) := by
  induction M generalizing p f with
  | nil => rfl
  | cons q M ih =>
    change force (Nat.mod p 64) (fun s => force (Nat.div p 64) fun p =>
      placed M p fun R => f (⟨q.1,q.2,s⟩ :: R)) = _
    rw [force_eq,force_eq,ih]; rfl

theorem place_lt {M : Mat} {p : Nat} : ∀ m ∈ place M p, m.s < 64 := by
  induction M generalizing p with
  | nil => intro m h; cases h
  | cons q M ih =>
    intro m h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.mod_lt _ (by decide)
    · exact ih m h

theorem place_kinds {M : Mat} {p : Nat} : kinds (place M p) = M := by
  induction M generalizing p with
  | nil => rfl
  | cons q M ih => change (q.1,q.2) :: kinds (place M (p/64)) = _; rw [ih]

theorem apart_nodup : ∀ {D : List Man}, apart' D = true → (sqs D).Nodup
  | [], _ => List.nodup_nil
  | m :: D, h => by
    change cond (clash D m.s) false (apart' D) = true at h
    cases e : clash D m.s
    · rw [e] at h
      refine List.nodup_cons.mpr ⟨fun q => ?_,apart_nodup h⟩
      rw [clash_iff.mpr q] at e; cases e
    · rw [e] at h; cases h

theorem place_wf {M : Mat} {p : Nat} (hM : solid M = true) (h : apart' (place M p) = true) :
    WF (place M p) := by
  refine ⟨place_lt,apart_nodup h,?_⟩
  intro m hm
  have : (m.c,m.k) ∈ M := by
    rw [← place_kinds (M := M) (p := p)]
    exact List.mem_map.mpr ⟨m,hm,rfl⟩
  simpa using List.all_eq_true.mp hM _ this

/-! ## Rows of the base kind -/

def below (s x : Nat) : Bool := Nat.beq (Nat.land s x) s

theorem below_has {s x : Nat} (h : below s x = true) (g : Has s w b) : Has x w b := by
  have h : s &&& x = s := Nat.beq_eq.mp h
  rw [← h] at g; exact (hit_and.mp g).2

/-- Settle rows in order. Each may use the earlier ones as claim 0. The result marks the
rows that are done. -/
noncomputable def bases (r : Castling) (C : List Claim) (S : List Nat) (M : Mat) (l : List Row) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun v => v) (fun e _ ih v =>
    cond (placed M e.p fun D => cond (apart' D)
      (settle ⟨r,⟨M,v⟩ :: C,S⟩ e D fun x y =>
        cond (force (base D .white) fun s => below s x) (force (base D .black) fun s => below s y) false) false)
      (force (Nat.lor v (Nat.shiftLeft 1 e.p)) ih) 0) l

theorem holds_zero {M : Mat} : Claim.Holds r ⟨M,0⟩ := by
  intro p h; simp at h

theorem bases_good {C : List Claim} {S : List Nat} {M : Mat} (hM : solid M = true)
    (hC : ∀ a ∈ C, a.Holds r) (hS : ∀ n ∈ S, Reachable (Low.dec n)) : ∀ (l : List Row) {v : Nat},
    Claim.Holds r ⟨M,v⟩ → Claim.Holds r ⟨M,bases r C S M l v⟩
  | [], _, h => h
  | e :: l, v, h => by
    change Claim.Holds r ⟨M,cond _ (force (Nat.lor v (Nat.shiftLeft 1 e.p)) (bases r C S M l)) 0⟩
    generalize q : (placed M e.p fun D => cond (apart' D)
      (settle ⟨r,⟨M,v⟩ :: C,S⟩ e D fun x y =>
        cond (force (base D .white) fun s => below s x) (force (base D .black) fun s => below s y) false) false) = z
    cases z
    · exact holds_zero
    rw [Bool.cond_true,force_eq]
    refine bases_good hM hC hS l ?_
    rw [placed_eq] at q
    obtain ⟨ap,q⟩ := cond_and q
    have wf := place_wf hM ap
    have hE : Env.Holds ⟨r,⟨M,v⟩ :: C,S⟩ := ⟨by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h
      · exact hC a ha,hS⟩
    have g : ∀ t, Good r (place M e.p) t (base (place M e.p) t) := by
      refine settle_good (Q := fun z : Bool => z = true → ∀ t, Good r (place M e.p) t (base (place M e.p) t))
        hE wf e ?_ q
      intro x y hx hy z
      obtain ⟨z1,z2⟩ := cond_and z
      rw [force_eq] at z1 z2
      intro t
      cases t
      · exact hx.mono fun _ _ => below_has z1
      · exact hy.mono fun _ _ => below_has z2
    intro p hp t
    change (v ||| 1 <<< e.p).testBit p = true at hp
    rw [Nat.testBit_or,Bool.or_eq_true] at hp
    rcases hp with hp|hp
    · exact h p hp t
    · have : p = e.p := by
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hp
        have := hp.2
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at this
        omega
      subst this
      exact g t

/-! ## Complete rows -/

/-- Pairs from games with these rights and no target. -/
def Real (r : Castling) (D : List Man) (t : Color) (w b : Sq) : Prop :=
  Fit D w b ∧ Reachable ⟨brd D w b,t,r,none⟩

open Classical in
noncomputable def size (r : Castling) (D : List Man) (t : Color) : Nat :=
  (List.range 4096).countP fun i => decide (Real r D t (Fin.ofNat 64 i) (Fin.ofNat 64 (i / 64)))

/-- Kings with a right are at home. -/
noncomputable def stay (r : Castling) (m : Nat) : Nat :=
  force (cond (r.wk || r.wq) (Nat.land m (line true 4)) m) fun m =>
    cond (r.bk || r.bq) (Nat.land m (line false 60)) m

theorem stay_has {m : Nat} (hr : Reachable ⟨brd D w b,t,r,none⟩) (h : WF D) (f : Fit D w b)
    (g : Has m w b) : Has (stay r m) w b := by
  have inv := (reachable_inv hr).castling
  have a : Has (cond (r.wk || r.wq) (Nat.land m (line true 4)) m) w b := by
    cases e : r.wk || r.wq
    · exact g
    · refine hit_and.mpr ⟨g,(has_line (z := 4)).mpr ?_⟩
      have k : brd D w b 4 = some ⟨.white,.king⟩ := by
        rcases (Bool.or_eq_true _ _).mp e with e|e
        · exact (inv.wk e).1
        · exact (inv.wq e).1
      exact (f.kings h k).symm
  rw [stay,force_eq]
  cases e : r.bk || r.bq
  · exact a
  · refine hit_and.mpr ⟨a,(has_line (z := 60)).mpr ?_⟩
    have k : brd D w b 60 = some ⟨.black,.king⟩ := by
      rcases (Bool.or_eq_true _ _).mp e with e|e
      · exact (inv.bk e).1
      · exact (inv.bq e).1
    exact (f.kings h k).symm

/-- The pairs in l do not come from games. They are given as 64*b+w. -/
noncomputable def gone (T : List Nat) (D : List Man) (t : Color) (l : List Nat) : Bool :=
  every (fun i => force (Nat.mod i 64) fun w => force (Nat.div i 64) fun b =>
    cond (isW t) (dead T t.opp D b w) (dead T t.opp D w b)) l

noncomputable def bitsOf (l : List Nat) : Nat := cup (fun i => Nat.shiftLeft 1 i) l

/-- The mask x misses no pair from a game with t to move. -/
noncomputable def full (r : Castling) (D : List Man) (t : Color) (x : Nat) (l : List Nat) : Bool :=
  force (stay r (allow D t)) fun u => force (less u x) fun z => cond (Nat.beq z 0) true
    (force (bitsOf l) fun m => force (less z m) fun z =>
      cond (gone (touch r) D t l) (quiet (touch r) t.opp false D z) false)

theorem full_sound {x : Nat} {l : List Nat} (h : WF D) (len : D.length ≤ 2)
    (q : full r D t x l = true) (real : Real r D t w b) : Has x w b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨f,hr⟩ := real
  have safe := (reachable_inv hr).safe
  have u := stay_has hr h f ((has_allow h).mpr ⟨f,safe⟩)
  rw [full,force_eq,force_eq] at q
  have z := has_less.mpr ⟨u,no⟩
  have q := cond_true_or q (not_zero z)
  rw [force_eq,force_eq] at q
  obtain ⟨d,q⟩ := cond_and q
  have hr' : Reachable ⟨brd D w b,t.opp.opp,r,none⟩ := by rw [opp_opp]; exact hr
  by_cases m : Has (bitsOf l) w b
  · obtain ⟨i,hi,m⟩ := has_cup.mp m
    have e : i = 64*b.val+w.val := by
      change (1 <<< i).testBit (64*b.val+w.val) = true at m
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at m
      omega
    have d := every_iff.mp d i hi
    rw [force_eq,force_eq] at d
    have e1 : Nat.mod i 64 = w.val := by change i % 64 = _; omega
    have e2 : Nat.div i 64 = b.val := by change i / 64 = _; omega
    rw [e1,e2] at d
    refine dead_sound hr' h f len (fun _ h => h) ?_
    cases t
    · exact d
    · exact d
  · exact quiet_sound hr' h f (by omega) (.inr rfl) (fun _ h => h) q (has_less.mpr ⟨z,m⟩)

open Classical in
theorem size_eq {x : Nat} {l : List Nat} (h : WF D) (len : D.length ≤ 2)
    (q : full r D t x l = true) (g : Good r D t x) : size r D t = tally x := by
  rw [tally_eq]
  unfold size ones
  apply List.countP_congr
  intro i hi
  have hi := List.mem_range.mp hi
  have e : Has x (Fin.ofNat 64 i) (Fin.ofNat 64 (i/64)) ↔ x.testBit i = true := by
    unfold Has ix
    rw [show 64*(Fin.ofNat 64 (i/64)).val + (Fin.ofNat 64 i).val = i by
      change 64*(i/64%64)+i%64 = i; omega]
  rw [← e]
  constructor
  · intro z; exact full_sound h len q (of_decide_eq_true z)
  · intro z; exact decide_eq_true (g _ _ z)

/-- Count complete rows. A failure returns 0. -/
noncomputable def counts (E : Env) (M : Mat) (l : List Row) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun v => v) (fun e _ ih v =>
    force (placed M e.p fun D => cond (apart' D)
      (settle E e D fun x y =>
        cond (full E.rights D .white x e.da) (cond (full E.rights D .black y e.db)
          (force (tally x) fun m => force (tally y) fun n => Nat.add (Nat.add m n) v) 0) 0) 0) fun v =>
      cond (Nat.beq v 0) 0 (ih v)) l

theorem counts_sum {M : Mat} (hM : solid M = true) (len : M.length ≤ 2) (hE : E.Holds) :
    ∀ (l : List Row) {v : Nat}, counts E M l v ≠ 0 → counts E M l v = v +
      (l.map fun e => size E.rights (place M e.p) .white + size E.rights (place M e.p) .black).sum
  | [], v, _ => by simp [counts]
  | e :: l, v, h => by
    have un : counts E M (e :: l) v = force (placed M e.p fun D => cond (apart' D)
      (settle E e D fun x y =>
        cond (full E.rights D .white x e.da) (cond (full E.rights D .black y e.db)
          (force (tally x) fun m => force (tally y) fun n => Nat.add (Nat.add m n) v) 0) 0) 0) fun v =>
      cond (Nat.beq v 0) 0 (counts E M l v) := rfl
    rw [un,force_eq,placed_eq] at h ⊢
    cases ap : apart' (place M e.p)
    · rw [ap] at h; exact (h rfl).elim
    rw [ap] at h
    rw [Bool.cond_true] at h ⊢
    have wf := place_wf hM ap
    have dl : (place M e.p).length ≤ 2 := by
      have := congrArg List.length (place_kinds (M := M) (p := e.p))
      simp only [kinds,List.length_map] at this
      omega
    have key : ∀ k : Nat, k = settle E e (place M e.p) (fun x y =>
        cond (full E.rights (place M e.p) .white x e.da) (cond (full E.rights (place M e.p) .black y e.db)
          (force (tally x) fun m => force (tally y) fun n => Nat.add (Nat.add m n) v) 0) 0) → k ≠ 0 →
        k = size E.rights (place M e.p) .white + size E.rights (place M e.p) .black + v := by
      intro k hk
      subst hk
      refine settle_good (Q := fun k : Nat => k ≠ 0 → k = size E.rights (place M e.p) .white +
        size E.rights (place M e.p) .black + v) hE wf e ?_
      intro x y hx hy nz
      cases q1 : full E.rights (place M e.p) .white x e.da
      · rw [q1] at nz; exact (nz rfl).elim
      cases q2 : full E.rights (place M e.p) .black y e.db
      · rw [q1,q2] at nz; exact (nz rfl).elim
      rw [size_eq wf dl q1 hx,size_eq wf dl q2 hy]
      simp only [Bool.cond_true,force_eq]
      rfl
    generalize settle E e (place M e.p) _ = k at h key ⊢
    have key := key k rfl
    cases z : Nat.beq k 0
    · rw [z] at h
      have nz : k ≠ 0 := fun e => by rw [e] at z; cases z
      rw [Bool.cond_false] at h ⊢
      rw [counts_sum hM len hE l h,key nz,List.map_cons,List.sum_cons]
      omega
    · rw [z] at h; exact (h rfl).elim

/-! ## Statements for the generated modules -/

/-- A long numeral in pieces of 4,096 bits, lowest first. -/
noncomputable def glue (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ n => Nat.add a (Nat.shiftLeft n 4096)) l

/-- Add the squares of these rows to a set. -/
noncomputable def mark (l : List Row) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun v => v)
    (fun e _ ih v => force (Nat.lor v (Nat.shiftLeft 1 e.p)) ih) l

def no : Castling := ⟨false,false,false,false⟩

theorem nil_all {α : Type} {P : α → Prop} : ∀ a ∈ ([] : List α), P a := fun _ h => nomatch h

theorem cons_all {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (g : ∀ b ∈ l, P b) :
    ∀ b ∈ a :: l, P b := fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (g _)

theorem holds_step {C : List Claim} {S : List Nat} {M : Mat} {l : List Row} {v x : Nat}
    (e : bases r C S M l v = x) (h : Claim.Holds r ⟨M,v⟩) (hM : solid M = true)
    (hC : ∀ a ∈ C, a.Holds r) (hS : ∀ n ∈ S, Reachable (Low.dec n)) : Claim.Holds r ⟨M,x⟩ :=
  e ▸ bases_good hM hC hS l h

/-- Positions of one row, for both turns. -/
noncomputable def turns (r : Castling) (M : Mat) (p : Nat) : Nat :=
  size r (place M p) .white + size r (place M p) .black

theorem counts_step {C : List Claim} {S : List Nat} {M : Mat} {l : List Row} {m : Nat}
    (e : counts ⟨r,C,S⟩ M l 1 = m + 1) (hM : solid M = true) (len : M.length ≤ 2)
    (hC : ∀ a ∈ C, a.Holds r) (hS : ∀ n ∈ S, Reachable (Low.dec n)) :
    ((l.map Row.p).map (turns r M)).sum = m := by
  have h := counts_sum (E := ⟨r,C,S⟩) hM len ⟨hC,hS⟩ l (v := 1) (by omega)
  rw [e] at h
  rw [List.map_map]
  change m + 1 = 1 + (l.map fun e => turns r M e.p).sum at h
  change (l.map fun e => turns r M e.p).sum = m
  omega

def keyOf (m : Man) : Nat :=
  Nat.add (Nat.mul 64 (Nat.add (cond (same m.c .white) 0 5)
    (match m.k with | .pawn => 0 | .knight => 1 | .bishop => 2 | .rook => 3 | .queen => 4 | .king => 9))) m.s

/-- Rook squares that the rights need. -/
def homes (r : Castling) (D : List Man) : Bool :=
  (!r.wk || D.any fun m => same m.c .white && m.k == .rook && Nat.beq m.s 7) &&
  (!r.wq || D.any fun m => same m.c .white && m.k == .rook && Nat.beq m.s 0) &&
  (!r.bk || D.any fun m => same m.c .black && m.k == .rook && Nat.beq m.s 63) &&
  (!r.bq || D.any fun m => same m.c .black && m.k == .rook && Nat.beq m.s 56)

/-- Rows that count: two men in order, pawns between the ends, rooks at home. -/
def okRow (r : Castling) (D : List Man) : Bool :=
  (match D with | [a,b] => Nat.ble (Nat.add (keyOf a) 1) (keyOf b) && !Nat.beq a.s b.s | _ => false) &&
  D.all (fun m => !(m.k == .pawn) || (Nat.ble 8 m.s && Nat.ble m.s 55)) && homes r D

def rowsOf (r : Castling) (M : Mat) : List Nat := (List.range 4096).filter fun p => okRow r (place M p)

end Chess.Few.Four.Grid
