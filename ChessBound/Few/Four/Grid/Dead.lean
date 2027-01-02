import ChessBound.Few.Four.Grid.Quiet

/-! Single positions whose every predecessor is itself unreachable. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

variable {D E R A : List Man} {w b x y z : Sq} {c t : Color} {m : Man} {T L : List Nat} {Z F : Nat}

noncomputable def badPawn (E : List Man) : Bool :=
  some' (fun m => cond (isP m.k) (force (Nat.div m.s 8) fun r => cond (Nat.beq r 0) true (Nat.beq r 7)) false) E

theorem Pre.pawns (h : Pre T c E w b) : badPawn E = false := by
  obtain ⟨wf,_,r,e,_,hr⟩ := h
  rw [Bool.eq_false_iff]
  intro s
  obtain ⟨m,hm,g⟩ := some_iff.mp s
  obtain ⟨hp,g⟩ := cond_and g
  rw [force_eq] at g
  have a := (reachable_inv hr).board.pawnRanks ⟨m.s,wf.lt m hm⟩ m.c (by
    change brd E w b _ = _
    rw [brd_man wf hm rfl,Man.p,isP_iff.mp hp])
  change 1 ≤ m.s/8 ∧ m.s/8 ≤ 6 at a
  cases q : Nat.beq (Nat.div m.s 8) 0
  · rw [q] at g
    have : m.s/8 = 7 := Nat.beq_eq.mp g
    omega
  · have : m.s/8 = 0 := Nat.beq_eq.mp q
    omega

/-- No game reaches this board with c to move and the kings as in Z. -/
noncomputable def refuted (T : List Nat) (c : Color) (E : List Man) (Z : Nat) : Bool :=
  cond (badPawn E) true (cond (Nat.beq (Nat.land Z (allow E c)) 0) true (quiet T c.opp true E Z))

theorem refuted_sound (h : Pre T c E w b) (len : E.length ≤ 3) (g : Has Z w b) : refuted T c E Z ≠ true := by
  intro q
  have q := cond_true_or q h.pawns
  have q := cond_true_or q (not_zero (hit_and.mpr ⟨g,(has_allow h.1).mpr ⟨h.2.1,h.safe⟩⟩))
  obtain ⟨wf,ft,r,e,hT,hr⟩ := h
  exact quiet_sound (c := c.opp) (by rw [opp_opp]; exact hr) wf ft len (.inl rfl) hT q g

/-- The pair with the king of c on y and the other on o. -/
noncomputable def pt (c : Color) (y o : Nat) : Nat :=
  Nat.shiftLeft 1 (cond (isW c) (Nat.add (Nat.mul 64 o) y) (Nat.add (Nat.mul 64 y) o))

theorem has_pt : Has (pt c (at' (isW c) w b).val (at' (!isW c) w b).val) w b := by
  have e : pt c (at' (isW c) w b).val (at' (!isW c) w b).val = 1 <<< (64*b.val+w.val) := by
    cases c <;> rfl
  rw [e]
  change Nat.testBit _ (ix w b) = true
  simp [ix,Nat.testBit_shiftLeft]

theorem has_pt' : Has (pt c z.val (at' (!isW c) w b).val) (putK (isW c) z w b).1 (putK (isW c) z w b).2 := by
  have k := king_at (isW c) z w b
  have h := has_pt (c := c) (w := (putK (isW c) z w b).1) (b := (putK (isW c) z w b).2)
  rwa [k.1,k.2] at h

noncomputable def kingSteps (y : Nat) : List Nat :=
  [(1,1),(1,2),(1,3),(2,1),(2,3),(3,1),(3,2),(3,3)].flatMap (hop y)

theorem kingSteps_ok : ∀ z y : Sq, step z y = true → z.val ∈ kingSteps y.val := by decide +kernel

def taken5 : List (Option Kind) := [some .pawn,some .knight,some .bishop,some .rook,some .queen]

theorem taken5_ok {V : Option Kind} (h : V ≠ some .king) (h' : V ≠ none) : V ∈ taken5 := by
  cases V with
  | none => exact (h' rfl).elim
  | some k => cases k <;> first | exact (h rfl).elim | simp [taken5]

theorem taken6_ok {V : Option Kind} (h : V ≠ some .king) : V ∈ none :: taken5 := by
  cases V with
  | none => exact List.mem_cons_self
  | some k => exact List.mem_cons_of_mem _ (taken5_ok h (by simp))

theorem Pre.noKing {V : Option Kind} {s : Nat} (h : Pre T c (withCap t V s A) w b) : V ≠ some .king := by
  rintro rfl
  exact h.1.nk ⟨t,.king,s⟩ List.mem_cons_self rfl

noncomputable def deadK (T : List Nat) (c : Color) (D : List Man) (y o : Nat) : Bool :=
  every (fun z => cond (some' (fun n => cond (Nat.beq n z) true (Nat.beq n y)) T) true (force (pt c z o) fun P => cond (Nat.beq (Nat.land P (free D)) 0) true
    (cond (silent c (y :: sqs D) D P) true
      (every (fun V => refuted T c (withCap c.opp V y D) P) (none :: taken5))))) (kingSteps y)

noncomputable def deadM (T : List Nat) (c : Color) (y : Nat) (R : List Man) (Z : Nat) (o : Nat × Kind × Nat) : Bool :=
  cond (some' (fun n => cond (Nat.beq n o.1) true (Nat.beq n y)) T) true (cond
    (silent c (cond (Nat.beq o.2.2 1 || Nat.beq o.2.2 2) (o.1 :: sqs R) (y :: o.1 :: sqs R)) R Z) true (cond (clash R o.1) true (cond (some' (clash R) (btw o.1 y)) true
    (cond (cond (Nat.beq o.2.2 2) (beside c y R) false) true
      (cond (sealedD (⟨c,o.2.1,o.1⟩ :: R)) true (cond (force (strip Z (o.1 :: btw o.1 y)) fun Y =>
        silent c (cond (Nat.beq o.2.2 1 || Nat.beq o.2.2 2) (o.1 :: sqs R) (y :: o.1 :: sqs R))
          (⟨c,o.2.1,o.1⟩ :: R) Y) true
        (every (fun V => refuted T c (withCap c.opp V y (⟨c,o.2.1,o.1⟩ :: R)) Z)
          (cond (Nat.beq o.2.2 0) (none :: taken5) (cond (Nat.beq o.2.2 3) taken5 [none])))))))))

/-- Before the double step that set the target, the pawn was at home. -/
noncomputable def deadP (T : List Nat) (c : Color) (y : Nat) (R : List Man) (Z : Nat) : Bool :=
  cond (Nat.beq (Nat.div y 8) (cond (isW c) 5 2))
    (every (fun x => force (passed c y).1 fun p => force (passed c y).2 fun h =>
      cond (some' (clash R) [x,p,h]) true (cond (force (strip Z [x,p,h]) fun Y =>
        silent c (p :: x :: sqs R) (⟨c,.pawn,x⟩ :: R) Y) true
          (refuted T c.opp (⟨c.opp,.pawn,h⟩ :: ⟨c,.pawn,x⟩ :: R) Z))) (diags c y)) true

/-- The square crossed by the king was attacked. -/
noncomputable def crossed (c : Color) (y h o k : Nat) (R : List Man) : Bool :=
  some' (fun m => cond (same m.c c.opp) (cond (some' (fun n => Nat.beq n y) (hits m.c m.k m.s))
    (every (fun i => cond (clash (⟨c,.rook,h⟩ :: R) i) false (cond (Nat.beq i k) false
      (cond (Nat.beq i o) false true))) (btw y m.s)) false) false) R

noncomputable def deadC (T : List Nat) (c : Color) (y o s : Nat) (R : List Man) : Bool :=
  every (fun q => cond (Nat.beq q.2.1.val s) (cond (Nat.beq q.1.val y)
    (force q.2.2.val fun h => force (homeK c).val fun k => cond (some' (fun n => Nat.beq n k) T) true (cond (clash R h || clash R k) true
      (cond (crossed c s h o k R) true (force (pt c k o) fun P => refuted T c (⟨c,.rook,h⟩ :: R) P))))
    true) true) (castles c)

/-- The king of c, who moved last, is on y and the other king on o. -/
noncomputable def dead (T : List Nat) (c : Color) (D : List Man) (y o : Nat) : Bool :=
  cond (sealedD D) true (cond (deadK T c D y o) (force (pt c y o) fun Z =>
    every (fun q => cond (same q.1.c c) (cond (every (deadM T c q.1.s q.2 Z) (origins c q.1.k q.1.s))
      (cond (isP q.1.k) (deadP T c q.1.s q.2 Z) (cond (isR q.1.k) (deadC T c y o q.1.s q.2) true)) false)
        true) (picks D)) false)

theorem picks_len {D R : List Man} {m : Man} (h : (m,R) ∈ picks D) : D.length = R.length + 1 :=
  (picks_perm h).length_eq

theorem cap_len {V : Option Kind} {s : Nat} : (withCap t V s A).length ≤ A.length + 1 := by
  cases V <;> simp [withCap]

theorem crossed_sound {h : Nat} {s : Sq} {w' b' : Sq} (pre : Pre T c (⟨c,.rook,h⟩ :: R) w' b')
    (wk : at' (isW c) w' b' = homeK c)
    (q : crossed c s.val h (at' (!isW c) w' b').val (homeK c).val R = true) :
    attacked (brd (⟨c,.rook,h⟩ :: R) w' b') c.opp s = true := by
  obtain ⟨m,hm,q⟩ := some_iff.mp q
  obtain ⟨mc,q⟩ := cond_and q
  obtain ⟨hit,q⟩ := cond_and q
  have mc := same_iff.mp mc
  have me : m ∈ (⟨c,.rook,h⟩ :: R : List Man) := List.mem_cons_of_mem _ hm
  have nk := pre.1.nk m me
  obtain ⟨n,hn,en⟩ := some_iff.mp hit
  rw [Nat.beq_eq.mp en] at hn
  refine attacked_iff.mpr ⟨⟨m.s,pre.1.lt m me⟩,?_⟩
  rw [from_eq (k := m.k) s (by rw [brd_man pre.1 me rfl,Man.p,mc])]
  refine (check_iff nk).mpr ⟨(hits_ok c.opp m.k nk ⟨m.s,pre.1.lt m me⟩ s).mp (mc ▸ hn),?_⟩
  intro i hi
  have q := every_iff.mp q _ hi
  apply (brd_none pre.1).mpr
  cases q1 : clash (⟨c,.rook,h⟩ :: R) i.val
  case true => rw [q1] at q; cases q
  cases q2 : Nat.beq i.val (homeK c).val
  case true => rw [q1,q2] at q; cases q
  cases q3 : Nat.beq i.val (at' (!isW c) w' b').val
  case true => rw [q1,q2,q3] at q; cases q
  have a1 : i ≠ at' (isW c) w' b' := by
    rw [wk]; intro e; rw [e,Nat.beq_refl] at q2; cases q2
  have a2 : i ≠ at' (!isW c) w' b' := by
    intro e; rw [e,Nat.beq_refl] at q3; cases q3
  refine ⟨fun e => (by rw [clash_iff.mpr e] at q1; cases q1),?_⟩
  cases c
  · exact ⟨a1,a2⟩
  · exact ⟨a2,a1⟩

theorem dead_sound {r : Castling} (hr : Reachable ⟨brd D w b,c.opp,r,none⟩) (h : WF D)
    (ft : Fit D w b) (len : D.length ≤ 2)
    (hT : ∀ n ∈ T, n ∈ touch r)
    (q : dead T c D (at' (isW c) w b).val (at' (!isW c) w b).val = true) : False := by
  have self : Pre T c.opp D w b := ⟨h,ft,r,none,hT,hr⟩
  have q := cond_true_or q (Pre.notSealed (E := D) (A := D) self (fun _ h => h))
  obtain ⟨qk,q⟩ := cond_and q
  rw [force_eq] at q
  have g := has_pt (c := c) (w := w) (b := b)
  have q := every_iff.mp q
  cases back hr h ft (by omega) hT with
  | king z V st kept pre =>
    have qk := every_iff.mp qk _ (kingSteps_ok _ _ st)
    have qk := cond_true_or qk (not_kept2 kept)
    rw [force_eq] at qk
    have g := has_pt' (c := c) (z := z) (w := w) (b := b)
    have qk := cond_true_or qk (not_zero (hit_and.mpr ⟨g,(has_free h.lt).mpr pre.2.1.uncap⟩))
    have qk := cond_true_or qk (Bool.eq_false_iff.mpr (pre.silent (fun _ h => mem_cap h) (by
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact (at' (isW c) w b).isLt
      · exact sqs_lt h.lt n hn) (fun n hn => List.mem_cons.mpr (cap_sqs hn)) g))
    exact refuted_sound pre (Nat.le_trans cap_len (by omega)) g
      (every_iff.mp qk V (taken6_ok pre.noKing))
  | man k kk y x R code V pick org keep clear nb kept pre =>
    have q := q _ pick
    rw [show same c c = true from same_iff.mpr rfl,Bool.cond_true] at q
    have q := every_iff.mp (cond_and q).1 _ org
    obtain ⟨a1,a2,a3,a4,a5⟩ := man_facts keep clear pre g
    have q := cond_true_or (cond_true_or q (not_kept2 kept))
      (Bool.eq_false_iff.mpr (a5 R _ (fun _ h => List.mem_cons_of_mem _ h) g))
    have q := cond_true_or (cond_true_or q a1) a2
    have b' : cond (Nat.beq code 2) (beside c y.val R) false = false := by
      cases e1 : Nat.beq code 2
      · rfl
      · exact nb (Nat.beq_eq.mp e1) rfl
    have q := cond_true_or (cond_true_or q b') a3
    rw [force_eq] at q
    have q := cond_true_or q (Bool.eq_false_iff.mpr (a5 _ _ (fun _ h => h) a4))
    have l := picks_len pick
    refine refuted_sound pre (Nat.le_trans cap_len (by simp; omega)) g (every_iff.mp q V ?_)
    rcases keep with rfl|⟨rfl|rfl,rfl⟩|⟨rfl,nn⟩
    · exact taken6_ok pre.noKing
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact taken5_ok pre.noKing nn
  | passant y x R pick org hk pre pre2 =>
    have q := q _ pick
    rw [show same c c = true from same_iff.mpr rfl,Bool.cond_true] at q
    have q : deadP T c y.val R _ = true := (cond_and q).2
    rw [deadP,hk,Bool.cond_true] at q
    have q := every_iff.mp q _ org
    rw [force_eq,force_eq] at q
    obtain ⟨a1,a2⟩ := passant_facts pre pre2 g
    have q := cond_true_or q a1
    rw [force_eq] at q
    have q := cond_true_or q (Bool.eq_false_iff.mpr a2)
    have l := picks_len pick
    exact refuted_sound pre2 (by simp; omega) g q
  | castle y h' kg R pick mem at_ kept pre safe =>
    have q := q _ pick
    rw [show same c c = true from same_iff.mpr rfl,Bool.cond_true] at q
    have q : deadC T c _ _ y.val R = true := (cond_and q).2
    have q := every_iff.mp q _ mem
    simp only at q
    rw [show Nat.beq y.val y.val = true from Nat.beq_refl _,at_,
      show Nat.beq kg.val kg.val = true from Nat.beq_refl _,Bool.cond_true,Bool.cond_true,
      force_eq,force_eq,force_eq] at q
    have q := cond_true_or q (not_kept kept)
    have q := cond_true_or q (castle_clash pre)
    have k := king_at (isW c) (homeK c) w b
    have l := picks_len pick
    have q := cond_true_or q (by
      rw [Bool.eq_false_iff]
      intro e
      rw [← k.2] at e
      have := crossed_sound (s := y) pre k.1 e
      rw [safe] at this; cases this)
    exact refuted_sound pre (by simp; omega) has_pt' q

end Chess.Few.Four.Grid
