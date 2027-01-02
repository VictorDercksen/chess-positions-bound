import ChessBound.Few.Four.Grid.Run

/-! Replay games with arithmetic on the position code. A ply takes a tenth of the time
of `Low.play`. Castling and en passant captures still use `Low.play`. -/
namespace Chess.Few.Four.Grid
open Chess.Low (force force_eq dec code)

def nib (n t : Nat) : Nat := (n >>> (4*t)) % 16

theorem nib_bit {n t j : Nat} : (nib n t).testBit j = (decide (j < 4) && n.testBit (4*t+j)) := by
  rw [nib,show 16 = 2^4 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem nib_ext {n m t s : Nat} (h : ∀ j < 4, n.testBit (4*t+j) = m.testBit (4*s+j)) : nib n t = nib m s := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [nib_bit,nib_bit]
  by_cases l : j < 4
  · rw [h j l]
  · simp [l]

def full256 : Nat := 2^256-1

/-- Replace one entry of the board part. -/
def put (b s v : Nat) : Nat :=
  Nat.lor (Nat.land b (Nat.xor full256 (Nat.shiftLeft 15 (Nat.mul 4 s)))) (Nat.shiftLeft v (Nat.mul 4 s))

theorem put_bit {b s v i : Nat} (hv : v < 16) (hs : s < 64) : (put b s v).testBit i =
    if 4*s ≤ i ∧ i < 4*s+4 then v.testBit (i-4*s)
      else decide (i < 256) && b.testBit i := by
  change ((b &&& (full256 ^^^ (15 <<< (4*s)))) ||| (v <<< (4*s))).testBit i = _
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    show full256 = 2^256-1 from rfl,Nat.testBit_two_pow_sub_one]
  have f (k : Nat) : (15 : Nat).testBit k = decide (k < 4) := Nat.testBit_two_pow_sub_one (n := 4) (i := k)
  rw [f]
  by_cases a : 4*s ≤ i
  · by_cases d : i < 4*s+4
    · have e : i-4*s < 4 := by omega
      have z : i < 256 := by omega
      simp [a,d,e,z]
    · have e : ¬ i-4*s < 4 := by omega
      have v0 : v.testBit (i-4*s) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (n := 2) (by decide) (show 4 ≤ i-4*s by omega)))
      simp [a,d,e,v0,Bool.and_comm]
  · have d : ¬ (4*s ≤ i ∧ i < 4*s+4) := by omega
    simp [a,Bool.and_comm]

theorem put_nib {b s v t : Nat} (hv : v < 16) (hs : s < 64) (ht : t < 64) :
    nib (put b s v) t = if t = s then v else nib b t := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [nib_bit,put_bit hv hs]
  by_cases l : j < 4
  · by_cases e : t = s
    · subst e
      rw [ite_eq_left ⟨by omega,by omega⟩,ite_eq_left rfl,show 4*t+j-4*t = j by omega]
      simp [l]
    · rw [ite_eq_right (by omega),ite_eq_right e,nib_bit]
      have : 4*t+j < 256 := by omega
      simp [l,this]
  · by_cases e : t = s
    · rw [ite_eq_left e]
      have : v.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (n := 2) (by decide) (show 4 ≤ j by omega)))
      simp [l,this]
    · rw [ite_eq_right e,nib_bit]; simp [l]

theorem put_high {b s v i : Nat} (hv : v < 16) (hs : s < 64) (hi : 256 ≤ i) : (put b s v).testBit i = false := by
  rw [put_bit hv hs,ite_eq_right (by omega)]
  simp [show ¬ i < 256 by omega]

def flag (b : Bool) (n : Nat) : Nat := cond b n 0

/-- Turn, rights and target of the position after a move. -/
def head (t : Color) (r : Castling) (e : Option Sq) : Nat :=
  Nat.add (flag (t == .black) 1) (Nat.add (flag r.wk 2) (Nat.add (flag r.wq 4) (Nat.add (flag r.bk 8)
    (Nat.add (flag r.bq 16) (Nat.mul 32 (match e with | none => 0 | some s => Nat.add s.val 1))))))

theorem head_bits (t : Color) (r : Castling) (e : Option Sq) :
    (head t r e).testBit 0 = (t == .black) ∧ (head t r e).testBit 1 = r.wk ∧
    (head t r e).testBit 2 = r.wq ∧ (head t r e).testBit 3 = r.bk ∧ (head t r e).testBit 4 = r.bq ∧
    head t r e / 32 = (match e with | none => 0 | some s => s.val + 1) := by
  generalize hk : (match e with | none => 0 | some s => s.val + 1) = k
  have h : head t r e = flag (t == .black) 1 + (flag r.wk 2 + (flag r.wq 4 + (flag r.bk 8 +
    (flag r.bq 16 + 32*k)))) := by rw [← hk]; rfl
  rw [h]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨a,b,c,d⟩ := r
  cases t <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [flag,Bool.cond_true,Bool.cond_false,decide_eq_true_eq,decide_eq_false_iff_not,beq_self_eq_true,
      show (Color.white == Color.black) = false from rfl,Nat.zero_add,Nat.pow_zero,Nat.div_one] <;> omega

def after (n : Nat) (s d : Sq) (a : Option Piece) (h : Nat) : Nat :=
  Nat.lor (put (put n s.val 0) d.val (code a)) (Nat.shiftLeft h 256)

theorem code_lt (a : Option Piece) : code a < 16 := by
  rcases a with _|⟨c,k⟩
  · decide
  · cases c <;> cases k <;> decide

theorem men_code (a : Option Piece) : Low.men (code a) = a := by
  rcases a with _|⟨c,k⟩
  · rfl
  · cases c <;> cases k <;> rfl

theorem dec_after {n : Nat} {s d : Sq} {a : Option Piece} {t : Color} {r : Castling} {e : Option Sq} :
    dec (after n s d a (head t r e)) = ⟨setSq (setSq (dec n).board s none) d a,t,r,e⟩ := by
  obtain ⟨b0,b1,b2,b3,b4,he⟩ := head_bits t r e
  have hi (i : Nat) (h : 256 ≤ i) :
      (after n s d a (head t r e)).testBit i = (head t r e).testBit (i-256) := by
    change (_ ||| (head t r e) <<< 256).testBit i = _
    rw [Nat.testBit_or,put_high (code_lt a) d.isLt h,Nat.testBit_shiftLeft]
    simp [h]
  have shift : after n s d a (head t r e) >>> 261 = head t r e / 32 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,hi _ (by omega),show 32 = 2^5 from rfl,← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight]
    rw [show 261+i-256 = 5+i by omega]
  unfold dec
  simp only [Position.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    change Low.men (nib (after n s d a (head t r e)) i.val) = setSq (setSq (fun i => Low.men (nib n i.val)) s none) d a i
    have z : nib (after n s d a (head t r e)) i.val = nib (put (put n s.val 0) d.val (code a)) i.val := by
      apply nib_ext
      intro j hj
      change (_ ||| (head t r e) <<< 256).testBit _ = _
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      have : ¬ 256 ≤ 4*i.val+j := by omega
      simp [this]
    rw [z,put_nib (code_lt a) d.isLt i.isLt,put_nib (by decide) s.isLt i.isLt]
    unfold setSq
    by_cases e1 : i = d
    · rw [ite_eq_left (congrArg Fin.val e1),ite_eq_left e1,men_code]
    · rw [ite_eq_right (fun h => e1 (Fin.ext h)),ite_eq_right e1]
      by_cases e2 : i = s
      · rw [ite_eq_left (congrArg Fin.val e2),ite_eq_left e2]; rfl
      · rw [ite_eq_right (fun h => e2 (Fin.ext h)),ite_eq_right e2]
  · rw [hi 256 (by decide),b0]; cases t <;> rfl
  · rw [hi 257 (by decide),hi 258 (by decide),hi 259 (by decide),hi 260 (by decide)]
    change (⟨(head t r e).testBit 1,(head t r e).testBit 2,(head t r e).testBit 3,
      (head t r e).testBit 4⟩ : Castling) = r
    rw [b1,b2,b3,b4]
  · rw [shift,he]
    rcases e with _|e
    · rfl
    · simp

/-- Neither castling nor an en passant capture. -/
def plain (p : Position) (m : Move) (q : Piece) : Bool :=
  match q.kind with
  | .pawn => Nat.beq (file m.src) (file m.dst) || (p.board m.dst).isSome
  | .king => !(Nat.beq (file m.src) 4) || !(Nat.beq (file m.dst) 6 || Nat.beq (file m.dst) 2)
  | _ => true

theorem plain_board {p : Position} {m : Move} {q : Piece} (hq : p.board m.src = some q)
    (h : plain p m q = true) : moveBoard p m = setSq (setSq p.board m.src none) m.dst
      (some (match m.promo with | some k => ⟨q.color,k⟩ | none => q)) := by
  obtain ⟨c,k⟩ := q
  unfold moveBoard
  simp only [hq]
  cases k <;> simp only [plain,Bool.or_eq_true,Nat.beq_eq,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  · have z : ¬ ((Kind.pawn == Kind.pawn && file m.src != file m.dst && p.board m.dst == none) = true) := by
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
      rintro ⟨⟨_,a⟩,b⟩
      rcases h with h|h
      · exact a h
      · rw [b] at h; cases h
    rw [ite_eq_right z]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have z1 : ¬ ((Kind.king == Kind.king && file m.src == 4 && file m.dst == 6) = true) := by
      simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨⟨_,a⟩,b⟩
      rcases h with h|h
      · rw [a] at h; cases h
      · rw [b] at h; cases h.1
    have z2 : ¬ ((Kind.king == Kind.king && file m.src == 4 && file m.dst == 2) = true) := by
      simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨⟨_,a⟩,b⟩
      rcases h with h|h
      · rw [a] at h; cases h
      · rw [b] at h; cases h.2
    change (if (Kind.king == Kind.king && file m.src == 4 && file m.dst == 6) = true then _ else
      if (Kind.king == Kind.king && file m.src == 4 && file m.dst == 2) = true then _ else _) = _
    rw [ite_eq_right z1,ite_eq_right z2]
    rfl

/-- One ply. The king of the side that moves stands on z afterwards. -/
noncomputable def ply (n : Nat) (m : Move) (z : Sq) : Nat :=
  let p := dec n
  match p.board m.src with
  | none => 0
  | some q => cond (plain p m q)
    (cond (pseudoLegal p m && !(m.promo == some .king))
      (force (after n m.src m.dst (some (match m.promo with | some k => ⟨q.color,k⟩ | none => q))
        (head p.turn.opp (newCastling p.castling m) (newEp p m))) fun x =>
        cond ((dec x).board z == some ⟨p.turn,.king⟩ && !attacked (dec x).board p.turn.opp z) x 0) 0)
    (Low.play [m] n)

theorem ply_reach {n : Nat} {m : Move} {z : Sq} (hr : Reachable (dec n)) (h : ply n m z ≠ 0) :
    Reachable (dec (ply n m z)) := by
  generalize he : ply n m z = y at h ⊢
  unfold ply at he
  cases hq : (dec n).board m.src with
  | none => simp only [hq] at he; exact (h he.symm).elim
  | some q =>
  simp only [hq,force_eq] at he
  cases pl : plain (dec n) m q
  · rw [pl] at he
    change Low.play [m] n = y at he
    subst he
    exact Low.play_reach hr h
  rw [pl,Bool.cond_true] at he
  cases ps : pseudoLegal (dec n) m && !(m.promo == some .king)
  · rw [ps] at he; exact (h he.symm).elim
  rw [ps,Bool.cond_true,dec_after] at he
  have bd := plain_board hq pl
  rw [← bd] at he
  generalize sf : ((moveBoard (dec n) m z == some ⟨(dec n).turn,.king⟩) &&
    !attacked (moveBoard (dec n) m) (dec n).turn.opp z) = t at he
  cases t
  · exact (h he.symm).elim
  rw [Bool.cond_true] at he
  subst he
  rw [dec_after,← bd]
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne] at ps sf
  have inv := reachable_inv hr
  have uniq : ∀ s, moveBoard (dec n) m s = some ⟨(dec n).turn,.king⟩ → s = z := by
    have col : q.color = (dec n).turn := by
      have := ps.1
      unfold pseudoLegal at this
      simp only [hq,Bool.and_eq_true,beq_iff_eq] at this
      exact this.1.1
    have old : ∀ s, moveBoard (dec n) m s = some ⟨(dec n).turn,.king⟩ →
        (s = m.dst ∧ q.kind = .king) ∨ (s ≠ m.src ∧ (dec n).board s = some ⟨(dec n).turn,.king⟩) := by
      intro s hs
      rw [bd] at hs
      unfold setSq at hs
      by_cases a : s = m.dst
      · rw [ite_eq_left a] at hs
        refine .inl ⟨a,?_⟩
        cases e : m.promo with
        | none => rw [e] at hs; exact congrArg Piece.kind (Option.some.inj hs)
        | some k =>
          rw [e] at hs
          have : k = .king := congrArg Piece.kind (Option.some.inj hs)
          exact (ps.2 (by rw [e,this])).elim
      · rw [ite_eq_right a] at hs
        by_cases b : s = m.src
        · rw [ite_eq_left b] at hs; cases hs
        · rw [ite_eq_right b] at hs; exact .inr ⟨b,hs⟩
    intro s hs
    have kq : q.kind = .king → (dec n).board m.src = some ⟨(dec n).turn,.king⟩ := by
      intro e; rw [hq,← col,← e]
    rcases old s hs with ⟨a,b⟩|⟨a,b⟩ <;> rcases old z sf.1 with ⟨c,d⟩|⟨c,d⟩
    · rw [a,c]
    · exact (c (Three.onlyKing inv.board (kq b) d)).elim
    · exact (a (Three.onlyKing inv.board (kq d) b)).elim
    · exact Three.onlyKing inv.board d b
  refine Reachable.step (p := dec n) (m := m) hr ?_
  unfold legal
  rw [ps.1,Bool.true_and]
  unfold kingSafe
  rw [List.all_eq_true]
  intro s _
  by_cases k : moveBoard (dec n) m s = some ⟨(dec n).turn,.king⟩
  · rw [uniq s k,sf.2]; simp
  · simp [k]

/-- Replay moves. Each is packed as source, target, king square and promotion, 6 bits each. -/
noncomputable def replay (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ n => n) (fun _ ih x n =>
    force (Nat.mod x 64) fun a => force (part x 6 63) fun b => force (part x 12 63) fun c =>
      force (part x 18 7) fun d => force (Nat.shiftRight x 21) fun x' =>
      force (ply n ⟨Fin.ofNat 64 a,Fin.ofNat 64 b,takenOf d⟩ (Fin.ofNat 64 c)) fun y =>
    cond (Nat.beq y 0) 0 (ih x' y)) fuel

theorem replay_reach : ∀ (f : Nat) {x n : Nat}, Reachable (dec n) → replay f x n ≠ 0 →
    Reachable (dec (replay f x n))
  | 0, _, _, hr, _ => hr
  | f+1, x, n, hr, h => by
    have un : replay (f+1) x n = force (Nat.mod x 64) fun a => force (part x 6 63) fun b => force (part x 12 63) fun c =>
      force (part x 18 7) fun d => force (Nat.shiftRight x 21) fun x' =>
      force (ply n ⟨Fin.ofNat 64 a,Fin.ofNat 64 b,takenOf d⟩ (Fin.ofNat 64 c)) fun y =>
        cond (Nat.beq y 0) 0 (replay f x' y) := rfl
    rw [un] at h ⊢
    simp only [force_eq] at h ⊢
    generalize e : ply n _ _ = y at h ⊢
    cases z : Nat.beq y 0
    · rw [z] at h
      have nz : y ≠ 0 := fun e => by rw [e] at z; cases z
      rw [Bool.cond_false] at h ⊢
      refine replay_reach f ?_ h
      rw [← e]; exact ply_reach hr (by rw [e]; exact nz)
    · rw [z] at h; exact (h rfl).elim

theorem replay_step {n k : Nat} (f x : Nat) (hr : Reachable (dec n))
    (h : replay f x n = Nat.succ k) : Reachable (dec (Nat.succ k)) :=
  h ▸ replay_reach f hr (by rw [h]; exact Nat.succ_ne_zero _)

end Chess.Few.Four.Grid
