import ChessBound.Few.Four.Grid.Prev

/-! Masks of pairs that no last move can reach. Everything is tested on whole masks. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {D E R A : List Man} {w b x y z : Sq} {c t : Color} {m : Man} {T L : List Nat} {Z F : Nat}

noncomputable def every {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => cond (f a) ih false) l

theorem every_iff {α : Type} {f : α → Bool} {l : List α} :
    every f l = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [every]
  | cons a l ih =>
    change cond (f a) (every f l) false = true ↔ _
    cases h : f a <;> simp [h,ih]

noncomputable def some' {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (f a) true ih) l

theorem some_iff {α : Type} {f : α → Bool} {l : List α} :
    some' f l = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp [some']
  | cons a l ih =>
    change cond (f a) true (some' f l) = true ↔ _
    cases h : f a <;> simp [h,ih]

noncomputable def clash (R : List Man) (x : Nat) : Bool := some' (fun m => Nat.beq m.s x) R

theorem clash_iff {x : Nat} : clash R x = true ↔ x ∈ sqs R := by
  rw [clash,some_iff]; simp [sqs]

/-! ## Sealed corners -/

def partner (c : Color) (s : Nat) : Nat :=
  match c with
  | .white => cond (Nat.beq s 0) 9 (cond (Nat.beq s 7) 14 64)
  | .black => cond (Nat.beq s 56) 49 (cond (Nat.beq s 63) 54 64)

def isB : Kind → Bool
  | .bishop => true
  | _ => false

theorem isB_iff {k : Kind} : isB k = true ↔ k = .bishop := by cases k <;> decide

noncomputable def sealedD (D : List Man) : Bool :=
  some' (fun n => cond (isB n.k) (force (partner n.c n.s) fun p => cond (Nat.ble 64 p) false
    (some' (fun m => cond (isP m.k) (cond (same m.c n.c) (Nat.beq m.s p) false) false) D)) false) D

theorem Pre.notSealed (h : Pre T c E w b) (sub : ∀ m ∈ A, m ∈ E) : sealedD A = false := by
  obtain ⟨wf,_,r,e,_,hr⟩ := h
  rw [Bool.eq_false_iff]
  intro s
  obtain ⟨n,hn,g⟩ := some_iff.mp s
  cases hb : isB n.k
  · rw [hb] at g; cases g
  rw [hb,Bool.cond_true,force_eq] at g
  cases hp : Nat.ble 64 (partner n.c n.s)
  case true => rw [hp] at g; cases g
  rw [hp,Bool.cond_false] at g
  obtain ⟨m,hm,g⟩ := some_iff.mp g
  cases h1 : isP m.k
  · rw [h1] at g; cases g
  cases h2 : same m.c n.c
  · rw [h1,h2] at g; cases g
  rw [h1,h2] at g
  have e3 : m.s = partner n.c n.s := Nat.beq_eq.mp g
  have e1 := isP_iff.mp h1
  have e2 := same_iff.mp h2
  have e0 := isB_iff.mp hb
  have bn {i : Sq} (hi : n.s = i.val) : brd E w b i = some ⟨n.c,.bishop⟩ := by
    rw [brd_man wf (sub n hn) hi,Man.p,e0]
  have bm {i : Sq} (hi : m.s = i.val) : brd E w b i = some ⟨n.c,.pawn⟩ := by
    rw [brd_man wf (sub m hm) hi,Man.p,e1,e2]
  obtain ⟨a1,a2,a3,a4⟩ := corners hr
  rw [e3] at bm
  cases hc : n.c <;> rw [hc] at bm bn hp <;> simp only [partner] at bm hp
  · cases q : Nat.beq n.s 0
    · rw [q] at bm hp
      cases q' : Nat.beq n.s 7
      · rw [q'] at hp; cases hp
      · rw [q'] at bm
        exact a2 (bm (i := 14) rfl) (bn (i := 7) (Nat.beq_eq.mp q'))
    · rw [q] at bm
      exact a1 (bm (i := 9) rfl) (bn (i := 0) (Nat.beq_eq.mp q))
  · cases q : Nat.beq n.s 56
    · rw [q] at bm hp
      cases q' : Nat.beq n.s 63
      · rw [q'] at hp; cases hp
      · rw [q'] at bm
        exact a4 (bm (i := 54) rfl) (bn (i := 63) (Nat.beq_eq.mp q'))
    · rw [q] at bm
      exact a3 (bm (i := 49) rfl) (bn (i := 56) (Nat.beq_eq.mp q))

/-! ## Men giving check before the move -/

noncomputable def silent (c : Color) (L : List Nat) (A : List Man) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun Z => Nat.beq Z 0)
    (fun m _ ih Z => cond (Nat.beq Z 0) true (cond (same m.c c)
      (force (att m.c m.k m.s L) fun a => force (less Z a) ih) (ih Z))) A

theorem not_zero (h : Has Z w b) : Nat.beq Z 0 = false := by
  rw [Bool.eq_false_iff]; intro e; rw [Nat.beq_eq.mp e] at h; exact has_zero h

theorem silent_spec : ∀ {A : List Man} {Z : Nat}, silent c L A Z = true → Has Z w b →
    ∃ m ∈ A, m.c = c ∧ Has (att m.c m.k m.s L) w b
  | [], Z, h, g => by have := not_zero g; rw [show silent c L [] Z = Nat.beq Z 0 from rfl,this] at h; cases h
  | m :: A, Z, h, g => by
    change cond (Nat.beq Z 0) true (cond (same m.c c) (force (att m.c m.k m.s L) fun a =>
      force (less Z a) (silent c L A)) (silent c L A Z)) = true at h
    rw [not_zero g,Bool.cond_false,force_eq,force_eq] at h
    cases e : same m.c c
    · rw [e] at h
      obtain ⟨n,hn,q⟩ := silent_spec h g
      exact ⟨n,List.mem_cons_of_mem _ hn,q⟩
    · rw [e] at h
      by_cases a : Has (att m.c m.k m.s L) w b
      · exact ⟨m,List.mem_cons_self,same_iff.mp e,a⟩
      · obtain ⟨n,hn,q⟩ := silent_spec h (has_less.mpr ⟨g,a⟩)
        exact ⟨n,List.mem_cons_of_mem _ hn,q⟩

theorem Pre.safe (h : Pre T c E w b) : kingSafe (brd E w b) c.opp = true := by
  obtain ⟨_,_,r,e,_,hr⟩ := h
  exact (reachable_inv hr).safe

theorem Pre.noAttack (h : Pre T c E w b) (hm : m ∈ E) (mc : m.c = c) :
    ¬Has (att m.c m.k m.s (sqs E)) w b := by
  intro a
  have s := (safe_iff h.1 h.2.1 c.opp).mp h.safe
  rw [opp_opp] at s
  exact s (has_attAll.mpr ⟨m,hm,mc,a⟩)

theorem Pre.silent (h : Pre T c E w b) (sub : ∀ m ∈ A, m ∈ E) (lt : ∀ n ∈ L, n < 64)
    (cover : ∀ n ∈ sqs E, n ∈ L) (g : Has Z w b) : silent c L A Z ≠ true := by
  intro s
  obtain ⟨m,hm,mc,a⟩ := silent_spec s g
  have me := sub m hm
  apply h.noAttack me mc
  have a' := (has_att (s := ⟨m.s,h.1.lt m me⟩) (h.1.nk m me) lt).mp a
  exact (has_att (s := ⟨m.s,h.1.lt m me⟩) (h.1.nk m me) (sqs_lt h.1.lt)).mpr
    ⟨a'.1,a'.2.1,fun q hq => a'.2.2 q (cover q hq)⟩

/-! ## The king -/

noncomputable def quietK (c : Color) (L : List Nat) (A : List Man) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun F Z => Nat.beq (Nat.land Z (spread' (isW c) F)) 0)
    (fun m _ ih F Z => cond (Nat.beq Z 0) true (cond (same m.c c)
      (force (att m.c m.k m.s L) fun a => force (less Z a) fun Y => cond (ih F Y)
        (force (less F a) fun G => ih G Z) false) (ih F Z))) A

theorem quietK_spec (st : step z (at' (isW c) w b) = true) : ∀ {A : List Man} {F Z : Nat},
    quietK c L A F Z = true → Has Z w b →
    Has F (putK (isW c) z w b).1 (putK (isW c) z w b).2 →
    ∃ m ∈ A, m.c = c ∧ Has (att m.c m.k m.s L) w b ∧
      Has (att m.c m.k m.s L) (putK (isW c) z w b).1 (putK (isW c) z w b).2
  | [], F, Z, h, g, f => by
    have a : Has (Nat.land Z (spread' (isW c) F)) w b := by
      refine hit_and.mpr ⟨g,has_spread.mpr ⟨z,st,?_⟩⟩
      cases c <;> exact f
    have h : Nat.beq (Nat.land Z (spread' (isW c) F)) 0 = true := h
    rw [not_zero a] at h; cases h
  | m :: A, F, Z, h, g, f => by
    change cond (Nat.beq Z 0) true (cond (same m.c c) (force (att m.c m.k m.s L) fun a =>
      force (less Z a) fun Y => cond (quietK c L A F Y) (force (less F a) fun G => quietK c L A G Z) false)
        (quietK c L A F Z)) = true at h
    rw [not_zero g,Bool.cond_false,force_eq,force_eq,force_eq] at h
    cases e : same m.c c
    · rw [e] at h
      obtain ⟨n,hn,q⟩ := quietK_spec st h g f
      exact ⟨n,List.mem_cons_of_mem _ hn,q⟩
    · rw [e,Bool.cond_true] at h
      cases h1 : quietK c L A F (less Z (att m.c m.k m.s L))
      · rw [h1] at h; cases h
      rw [h1,Bool.cond_true] at h
      by_cases a : Has (att m.c m.k m.s L) w b
      · by_cases a' : Has (att m.c m.k m.s L) (putK (isW c) z w b).1 (putK (isW c) z w b).2
        · exact ⟨m,List.mem_cons_self,same_iff.mp e,a,a'⟩
        · obtain ⟨n,hn,q⟩ := quietK_spec st h g (has_less.mpr ⟨f,a'⟩)
          exact ⟨n,List.mem_cons_of_mem _ hn,q⟩
      · obtain ⟨n,hn,q⟩ := quietK_spec st h1 (has_less.mpr ⟨g,a⟩) f
        exact ⟨n,List.mem_cons_of_mem _ hn,q⟩

theorem mem_cap {V : Option Kind} {s : Nat} (hm : m ∈ A) : m ∈ withCap t V s A := by
  cases V <;> simp [withCap,hm]

theorem cap_sqs {V : Option Kind} {s n : Nat} (h : n ∈ sqs (withCap t V s A)) :
    n = s ∨ n ∈ sqs A := by
  cases V with
  | none => exact .inr h
  | some k => simpa [withCap,sqs] using h

theorem king_out {V : Option Kind} (h : WF D) (lt : ∀ n ∈ T, n < 64)
    (kept : z.val ∉ T ∧ (at' (isW c) w b).val ∉ T)
    (st : step z (at' (isW c) w b) = true)
    (pre : Pre T c (withCap c.opp V (at' (isW c) w b).val D) (putK (isW c) z w b).1 (putK (isW c) z w b).2)
    (q : quietK c (sqs D) D (offT T c (free D)) (offT T c Z) = true) (g : Has Z w b) : False := by
  have hf : Has (offT T c (free D)) (putK (isW c) z w b).1 (putK (isW c) z w b).2 :=
    (has_offT lt).mpr ⟨(has_free h.lt).mpr pre.2.1.uncap,by rw [(king_at (isW c) z w b).1]; exact kept.1⟩
  obtain ⟨m,hm,mc,a,a'⟩ := quietK_spec st q ((has_offT lt).mpr ⟨g,kept.2⟩) hf
  have k := king_at (isW c) z w b
  apply pre.noAttack (mem_cap hm) mc
  have x := (has_att (s := ⟨m.s,h.lt m hm⟩) (h.nk m hm) (sqs_lt h.lt)).mp a
  have x' := (has_att (s := ⟨m.s,h.lt m hm⟩) (h.nk m hm) (sqs_lt h.lt)).mp a'
  refine (has_att (s := ⟨m.s,h.lt m hm⟩) (h.nk m hm) (sqs_lt pre.1.lt)).mpr ⟨x'.1,x'.2.1,?_⟩
  intro q hq
  rcases cap_sqs hq with rfl|hq
  · rw [mc,k.2,← mc]; exact x.2.1
  · exact x'.2.2 q hq

/-! ## The other men -/

noncomputable def strip (Z : Nat) (l : List Nat) : Nat := force (cup exc l) fun x => less Z x

theorem has_strip {l : List Nat} (lt : ∀ n ∈ l, n < 64) (g : Has Z w b)
    (h : ∀ n ∈ l, n ≠ w.val ∧ n ≠ b.val) : Has (strip Z l) w b := by
  rw [strip,force_eq,has_less,has_cup]
  refine ⟨g,?_⟩
  rintro ⟨n,hn,a⟩
  have := has_exc (p := ⟨n,lt n hn⟩) |>.mp a
  rcases this with a|a
  · exact (h n hn).1 (congrArg Fin.val a).symm
  · exact (h n hn).2 (congrArg Fin.val a).symm

/-- One origin, described by its square, kind and code. Most origins fall at once because a
man that did not move gave check before. -/
noncomputable def manOk (T : List Nat) (c : Color) (any : Bool) (y : Nat) (R : List Man) (Z : Nat)
    (o : Nat × Kind × Nat) : Bool :=
  cond (some' (fun n => cond (Nat.beq n o.1) true (Nat.beq n y)) T) true (cond (silent c (cond (Nat.beq o.2.2 1 || Nat.beq o.2.2 2) (o.1 :: sqs R) (y :: o.1 :: sqs R)) R Z) true (cond (clash R o.1) true (cond (some' (clash R) (btw o.1 y)) true
    (cond (Nat.beq o.2.2 2) (cond any false (beside c y R)) false |> fun q => cond q true
      (cond (sealedD (⟨c,o.2.1,o.1⟩ :: R)) true (force (strip Z (o.1 :: btw o.1 y)) fun Y =>
        silent c (cond (Nat.beq o.2.2 1 || Nat.beq o.2.2 2) (o.1 :: sqs R) (y :: o.1 :: sqs R))
          (⟨c,o.2.1,o.1⟩ :: R) Y))))))

noncomputable def passantOk (c : Color) (y : Nat) (R : List Man) (Z : Nat) : Bool :=
  cond (Nat.beq (Nat.div y 8) (cond (isW c) 5 2))
    (every (fun x => force (passed c y).1 fun p => force (passed c y).2 fun h =>
      cond (some' (clash R) [x,p,h]) true (force (strip Z [x,p,h]) fun Y =>
        silent c (p :: x :: sqs R) (⟨c,.pawn,x⟩ :: R) Y)) (diags c y)) true

/-- Transport the pairs with the moving king on k to its home square. -/
noncomputable def moveK (c : Color) (k : Nat) (Z : Nat) : Nat :=
  force (Nat.land Z (line (isW c) k)) fun X => force (cond (isW c) 1 64) fun u =>
  force (homeK c).val fun h => cond (Nat.ble k h) (Nat.shiftLeft X (Nat.mul u (Nat.sub h k)))
    (Nat.shiftRight X (Nat.mul u (Nat.sub k h)))

theorem has_moveK (g : Has Z w b) :
    Has (moveK c (at' (isW c) w b).val Z) (putK (isW c) (homeK c) w b).1 (putK (isW c) (homeK c) w b).2 := by
  have x : Has (Nat.land Z (line (isW c) (at' (isW c) w b).val)) w b :=
    hit_and.mpr ⟨g,has_line.mpr (by cases c <;> rfl)⟩
  rw [moveK,force_eq,force_eq,force_eq]
  generalize Nat.land Z _ = X at x
  cases c
  · change Has (cond (Nat.ble w.val 4) (X <<< (1*(4-w.val))) (X >>> (1*(w.val-4)))) 4 b
    unfold Has ix at *
    cases e : Nat.ble w.val 4
    · have : ¬ w.val ≤ 4 := by rw [← Nat.ble_eq,e]; decide
      rw [Bool.cond_false,Nat.testBit_shiftRight]
      rw [show 1*(w.val-4)+(64*b.val+(4:Sq).val) = 64*b.val+w.val by change _ + (_+4) = _; omega]; exact x
    · have : w.val ≤ 4 := Nat.ble_eq.mp e
      rw [Bool.cond_true,Nat.testBit_shiftLeft,Bool.and_eq_true]
      refine ⟨decide_eq_true (by change 1*(4-_) ≤ _ + 4; omega),?_⟩
      rw [show (64*b.val+(4:Sq).val)-1*(4-w.val) = 64*b.val+w.val by change (_+4)-_ = _; omega]; exact x
  · change Has (cond (Nat.ble b.val 60) (X <<< (64*(60-b.val))) (X >>> (64*(b.val-60)))) w 60
    unfold Has ix at *
    cases e : Nat.ble b.val 60
    · have : ¬ b.val ≤ 60 := by rw [← Nat.ble_eq,e]; decide
      rw [Bool.cond_false,Nat.testBit_shiftRight]
      rw [show 64*(b.val-60)+(64*(60:Sq).val+w.val) = 64*b.val+w.val by change _ + (64*60+_) = _; omega]; exact x
    · have : b.val ≤ 60 := Nat.ble_eq.mp e
      rw [Bool.cond_true,Nat.testBit_shiftLeft,Bool.and_eq_true]
      refine ⟨decide_eq_true (by change 64*(60-_) ≤ 64*60+_; omega),?_⟩
      rw [show (64*(60:Sq).val+w.val)-64*(60-b.val) = 64*b.val+w.val by change (64*60+_)-_ = _; omega]; exact x

noncomputable def castleOk (T : List Nat) (c : Color) (y : Nat) (R : List Man) (Z : Nat) : Bool :=
  every (fun q => cond (Nat.beq q.2.1.val y) (force q.2.2.val fun h => force (homeK c).val fun o =>
    cond (some' (fun n => Nat.beq n o) T) true (cond (clash R h || clash R o) true (force (moveK c q.1.val Z) fun X => force (Nat.land X sep) fun X =>
      force (strip X [h]) fun X => silent c (h :: sqs R) (⟨c,.rook,h⟩ :: R) X))) true) (castles c)

def isR : Kind → Bool
  | .rook => true
  | _ => false

/-- No last move by c leads to any pair of Z. With any, the position may have a target. -/
noncomputable def quiet (T : List Nat) (c : Color) (any : Bool) (D : List Man) (Z : Nat) : Bool :=
  cond (Nat.beq Z 0) true (cond (sealedD D) true (cond (quietK c (sqs D) D (offT T c (free D)) (offT T c Z))
    (every (fun q => cond (same q.1.c c) (cond (every (manOk T c any q.1.s q.2 Z) (origins c q.1.k q.1.s))
      (cond (isP q.1.k) (passantOk c q.1.s q.2 Z) (cond (isR q.1.k) (castleOk T c q.1.s q.2 Z) true)) false)
        true) (picks D)) false))

theorem cond_true_or {a b : Bool} (h : cond a true b = true) (n : a = false) : b = true := by
  rw [n] at h; exact h

theorem cond_and {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl,h⟩

theorem hits_bound {k : Kind} (nk : k ≠ .king) {n : Nat} (h : n ∈ hits c k y.val) : n < 64 :=
  nat_lt (hits_lt c (by cases c <;> decide) k (by cases k <;> simp_all) y) h

theorem castle_clash {h : Nat} {R : List Man}
    (pre : Pre T c (⟨c,.rook,h⟩ :: R) (putK (isW c) (homeK c) w b).1 (putK (isW c) (homeK c) w b).2) :
    (clash R h || clash R (homeK c).val) = false := by
  have f := pre.2.1
  have hR : h ∉ sqs R := (List.nodup_cons.mp pre.1.nd).1
  have oR : (homeK c).val ∉ sqs R := by
    intro o
    obtain ⟨n,hn,e⟩ := List.mem_map.mp o
    cases c
    · exact f.fw n (List.mem_cons_of_mem _ hn) e
    · exact f.fb n (List.mem_cons_of_mem _ hn) e
  rw [Bool.or_eq_false_iff]
  exact ⟨Bool.eq_false_iff.mpr (fun e => hR (clash_iff.mp e)),
    Bool.eq_false_iff.mpr (fun e => oR (clash_iff.mp e))⟩

theorem not_kept {n : Nat} (h : n ∉ T) : some' (fun m => Nat.beq m n) T = false := by
  rw [Bool.eq_false_iff]
  intro e
  obtain ⟨m,hm,e⟩ := some_iff.mp e
  exact h (Nat.beq_eq.mp e ▸ hm)

theorem not_kept2 {n k : Nat} (h : n ∉ T ∧ k ∉ T) :
    some' (fun m => cond (Nat.beq m n) true (Nat.beq m k)) T = false := by
  rw [Bool.eq_false_iff]
  intro e
  obtain ⟨m,hm,e⟩ := some_iff.mp e
  cases q : Nat.beq m n
  · rw [q] at e; exact h.2 (Nat.beq_eq.mp e ▸ hm)
  · exact h.1 (Nat.beq_eq.mp q ▸ hm)

theorem castle_out (R : List Man) {h kg : Sq}
    (mem : (kg,y,h) ∈ castles c) (at_ : at' (isW c) w b = kg)
    (pre : Pre T c (⟨c,.rook,h.val⟩ :: R) (putK (isW c) (homeK c) w b).1 (putK (isW c) (homeK c) w b).2)
    (kept : (homeK c).val ∉ T) (q : castleOk T c y.val R Z = true) (g : Has Z w b) : False := by
  have q := every_iff.mp q _ mem
  simp only at q
  rw [show Nat.beq y.val y.val = true from Nat.beq_refl _,Bool.cond_true,force_eq,force_eq,force_eq,force_eq,force_eq] at q
  have f := pre.2.1
  have q := cond_true_or q (not_kept kept)
  have q := cond_true_or q (castle_clash pre)
  refine pre.silent (fun _ h => h) ?_ (fun _ h => h) ?_ q
  · exact sqs_lt pre.1.lt
  · refine has_strip (by simp) ?_ ?_
    · exact hit_and.mpr ⟨at_ ▸ has_moveK g,has_sep.mpr f.sep⟩
    · intro n hn
      rw [List.mem_singleton.mp hn]
      exact ⟨f.fw _ List.mem_cons_self,f.fb _ List.mem_cons_self⟩

theorem passant_facts {R : List Man} {p h : Nat} 
    (pre : Pre T c (⟨c.opp,.pawn,p⟩ :: ⟨c,.pawn,x.val⟩ :: R) w b)
    (pre2 : Pre T c.opp (⟨c.opp,.pawn,h⟩ :: ⟨c,.pawn,x.val⟩ :: R) w b) (g : Has Z w b) :
    some' (clash R) [x.val,p,h] = false ∧
      silent c (p :: x.val :: sqs R) (⟨c,.pawn,x.val⟩ :: R) (strip Z [x.val,p,h]) ≠ true := by
  have n1 := pre.1.nd
  have n2 := pre2.1.nd
  simp only [sqs,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at n1 n2
  constructor
  · rw [Bool.eq_false_iff]
    intro u
    obtain ⟨a,ha,v⟩ := some_iff.mp u
    have e := clash_iff.mp v
    clear u v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact n1.2.1 e
    · exact n1.1.2 e
    · exact n2.1.2 e
  refine pre.silent (A := ⟨c,.pawn,x.val⟩ :: R) (fun _ h => List.mem_cons_of_mem _ h)
    (sqs_lt pre.1.lt) (fun _ h => h) ?_
  refine has_strip ?_ g ?_ <;> intro n hn <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn <;> rcases hn with rfl|rfl|rfl
  · exact x.isLt
  · exact pre.1.lt _ List.mem_cons_self
  · exact pre2.1.lt _ List.mem_cons_self
  · exact ⟨pre.2.1.fw _ (List.mem_cons_of_mem _ List.mem_cons_self),
      pre.2.1.fb _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact ⟨pre.2.1.fw _ List.mem_cons_self,pre.2.1.fb _ List.mem_cons_self⟩
  · exact ⟨pre2.2.1.fw _ List.mem_cons_self,pre2.2.1.fb _ List.mem_cons_self⟩

theorem passant_out {R : List Man} (org : x.val ∈ diags c y.val)
    (hr : Nat.beq (Nat.div y.val 8) (cond (isW c) 5 2) = true)
    (pre : Pre T c (⟨c.opp,.pawn,(passed c y.val).1⟩ :: ⟨c,.pawn,x.val⟩ :: R) w b)
    (pre2 : Pre T c.opp (⟨c.opp,.pawn,(passed c y.val).2⟩ :: ⟨c,.pawn,x.val⟩ :: R) w b)
    (q : passantOk c y.val R Z = true) (g : Has Z w b) : False := by
  rw [passantOk,hr,Bool.cond_true] at q
  have q := every_iff.mp q _ org
  rw [force_eq,force_eq] at q
  obtain ⟨a1,a2⟩ := passant_facts pre pre2 g
  have q := cond_true_or q a1
  rw [force_eq] at q
  exact a2 q

/-- Facts shared by the mask test and the pointwise test for one origin. -/
theorem man_facts {kk : Kind} {code : Nat} {V : Option Kind} {R : List Man}
    (keep : code = 0 ∨ ((code = 1 ∨ code = 2) ∧ V = none) ∨ (code = 3 ∧ V ≠ none))
    (clear : ∀ i : Sq, i.val ∈ btw x.val y.val → i.val ∉ sqs R ∧ i ≠ w ∧ i ≠ b)
    (pre : Pre T c (withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R)) w b) (g : Has Z w b) :
    clash R x.val = false ∧ some' (clash R) (btw x.val y.val) = false ∧
    sealedD (⟨c,kk,x.val⟩ :: R) = false ∧
    Has (strip Z (x.val :: btw x.val y.val)) w b ∧
    ∀ A Y, (∀ m ∈ A, m ∈ (⟨c,kk,x.val⟩ :: R : List Man)) → Has Y w b →
      silent c (cond (Nat.beq code 1 || Nat.beq code 2) (x.val :: sqs R)
        (y.val :: x.val :: sqs R)) A Y ≠ true := by
  have bl : ∀ n ∈ btw x.val y.val, n < 64 := fun n hn => nat_lt (btw_lt x y) hn
  have xe : (⟨c,kk,x.val⟩ : Man) ∈ withCap c.opp V y.val (⟨c,kk,x.val⟩ :: R) := mem_cap List.mem_cons_self
  have nd : (sqs (⟨c,kk,x.val⟩ :: R)).Nodup := by
    cases V with
    | none => exact pre.1.nd
    | some _ => exact (List.nodup_cons.mp pre.1.nd).2
  have lt : ∀ n ∈ y.val :: x.val :: sqs R, n < 64 := by
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact y.isLt
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (show n ∈ sqs (⟨c,kk,x.val⟩ :: R) from hn)
      exact pre.1.lt m (mem_cap hm)
  refine ⟨Bool.eq_false_iff.mpr (fun e => (List.nodup_cons.mp nd).1 (clash_iff.mp e)),?_,
    pre.notSealed (fun _ h => mem_cap h),has_strip ?_ g ?_,?_⟩
  · rw [Bool.eq_false_iff]
    intro e
    obtain ⟨a,ha,e⟩ := some_iff.mp e
    exact (clear ⟨a,bl a ha⟩ ha).1 (clash_iff.mp e)
  · intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact x.isLt
    · exact bl n hn
  · intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact ⟨pre.2.1.fw _ xe,pre.2.1.fb _ xe⟩
    · have := (clear ⟨n,bl n hn⟩ hn).2
      exact ⟨fun e => this.1 (Fin.ext e),fun e => this.2 (Fin.ext e)⟩
  · intro A Y sub gY
    refine pre.silent (fun _ h => mem_cap (sub _ h)) ?_ ?_ gY
    · intro n hn
      apply lt n
      generalize (Nat.beq code 1 || Nat.beq code 2) = q at hn
      cases q
      · exact hn
      · exact List.mem_cons_of_mem _ hn
    · intro n hn
      rcases keep with rfl|⟨_,rfl⟩|⟨rfl,_⟩
      · exact List.mem_cons.mpr (cap_sqs hn)
      · cases Nat.beq code 1 || Nat.beq code 2
        · exact List.mem_cons_of_mem _ hn
        · exact hn
      · exact List.mem_cons.mpr (cap_sqs hn)

theorem quiet_sound {any : Bool} {r : Castling} {e : Option Sq}
    (hr : Reachable ⟨brd D w b,c.opp,r,e⟩) (h : WF D) (ft : Fit D w b) (len : D.length ≤ 3)
    (ha : any = true ∨ e = none)
    (hT : ∀ n ∈ T, n ∈ touch r) (q : quiet T c any D Z = true) (g : Has Z w b) : False := by
  have q := cond_true_or q (not_zero g)
  have self : Pre T c.opp D w b := ⟨h,ft,r,e,hT,hr⟩
  have q := cond_true_or q (Pre.notSealed (E := D) (A := D) self (fun _ h => h))
  obtain ⟨qk,q⟩ := cond_and q
  have q := every_iff.mp q
  cases back hr h ft len hT with
  | king z V st kept pre => exact king_out h (fun n hn => touch_lt r n (hT n hn)) kept st pre qk g
  | man k kk y x R code V pick org keep clear nb kept pre =>
    have q := q _ pick
    rw [show same c c = true from same_iff.mpr rfl,Bool.cond_true] at q
    have q := every_iff.mp (cond_and q).1 _ org
    obtain ⟨a1,a2,a3,a4,a5⟩ := man_facts keep clear pre g
    have q := cond_true_or (cond_true_or q (not_kept2 kept))
      (Bool.eq_false_iff.mpr (a5 R _ (fun _ h => List.mem_cons_of_mem _ h) g))
    have q := cond_true_or (cond_true_or q a1) a2
    have b : cond (Nat.beq code 2) (cond any false (beside c y.val R)) false = false := by
      cases e1 : Nat.beq code 2
      · rfl
      · cases e2 : any
        · exact nb (Nat.beq_eq.mp e1) (ha.resolve_left (by rw [e2]; decide))
        · rfl
    have q := cond_true_or (cond_true_or q b) a3
    rw [force_eq] at q
    exact a5 _ _ (fun _ h => h) a4 q
  | passant y x R pick org hk pre pre2 =>
    have q := q _ pick
    rw [show same c c = true from same_iff.mpr rfl,Bool.cond_true] at q
    exact passant_out org hk pre pre2 (cond_and q).2 g
  | castle y h' kg R pick mem at_ kept pre safe =>
    have q := q _ pick
    rw [show same c c = true from same_iff.mpr rfl,Bool.cond_true] at q
    exact castle_out R mem at_ pre kept (cond_and q).2 g

end Chess.Few.Four.Grid
