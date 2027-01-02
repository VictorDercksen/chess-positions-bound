import ChessBound.Few.Four.Grid.Attack
import ChessBound.Few.Four.Grid.Spread
import ChessBound.Few.Last

/-! Boards given by a short list of men and the two kings. -/
namespace Chess.Few.Four.Grid
open Chess.Few.Three
open Chess.Low (force force_eq)

def Man.p (m : Man) : Piece := ⟨m.c,m.k⟩

def brd (D : List Man) (w b : Sq) : Board := fun i =>
  match D.find? (fun m => m.s == i.val) with
  | some m => some m.p
  | none => if i = w then some ⟨.white,.king⟩ else if i = b then some ⟨.black,.king⟩ else none

def sqs (D : List Man) : List Nat := D.map Man.s

structure WF (D : List Man) : Prop where
  lt : ∀ m ∈ D, m.s < 64
  nd : (sqs D).Nodup
  nk : ∀ m ∈ D, m.k ≠ .king

structure Fit (D : List Man) (w b : Sq) : Prop where
  sep : far w b = true
  fw : ∀ m ∈ D, m.s ≠ w.val
  fb : ∀ m ∈ D, m.s ≠ b.val

variable {D E : List Man} {w b i : Sq} {c t : Color} {m : Man}

theorem Fit.wb (h : Fit D w b) : w ≠ b := apart h.sep

theorem WF.uniq (h : WF D) {m n : Man} (hm : m ∈ D) (hn : n ∈ D) (e : m.s = n.s) : m = n := by
  have nd := h.nd
  clear h
  induction D with
  | nil => cases hm
  | cons a D ih =>
    simp only [sqs,List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hm with x|hx <;> rcases List.mem_cons.mp hn with y|hy
    · exact x.trans y.symm
    · exact (nd.1 (List.mem_map.mpr ⟨_,hy,by rw [← x,e]⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,hx,by rw [← y,e]⟩)).elim
    · exact ih hx hy nd.2

theorem brd_man (h : WF D) (hm : m ∈ D) (e : m.s = i.val) : brd D w b i = some m.p := by
  unfold brd
  cases f : D.find? (fun m => m.s == i.val) with
  | none =>
    have := List.find?_eq_none.mp f m hm
    simp [e] at this
  | some n =>
    have hn := List.mem_of_find?_eq_some f
    have e2 := List.find?_some f
    rw [h.uniq hm hn (e.trans (by simpa using e2 : n.s = i.val).symm)]

theorem brd_off (h : ∀ m ∈ D, m.s ≠ i.val) : brd D w b i =
    if i = w then some ⟨.white,.king⟩ else if i = b then some ⟨.black,.king⟩ else none := by
  unfold brd
  rw [List.find?_eq_none.mpr (by simpa using h)]

theorem Fit.white (h : Fit D w b) : brd D w b w = some ⟨.white,.king⟩ := by
  rw [brd_off h.fw,ite_eq_left rfl]

theorem Fit.black (h : Fit D w b) : brd D w b b = some ⟨.black,.king⟩ := by
  rw [brd_off h.fb,ite_eq_right h.wb.symm,ite_eq_left rfl]

/-- The king of a colour. -/
theorem Fit.king (h : Fit D w b) (c : Color) : brd D w b (at' (isW c) w b) = some ⟨c,.king⟩ := by
  cases c
  · exact h.white
  · exact h.black

theorem brd_some (h : WF D) {p : Piece} (e : brd D w b i = some p) :
    (∃ m ∈ D, m.s = i.val ∧ m.p = p) ∨ (i = w ∧ p = ⟨.white,.king⟩) ∨ (i = b ∧ p = ⟨.black,.king⟩) := by
  by_cases q : ∃ m ∈ D, m.s = i.val
  · obtain ⟨m,hm,f⟩ := q
    rw [brd_man h hm f] at e
    exact .inl ⟨m,hm,f,Option.some.inj e⟩
  · rw [brd_off (fun m hm f => q ⟨m,hm,f⟩)] at e
    split at e
    · exact .inr (.inl ⟨‹_›,(Option.some.inj e).symm⟩)
    split at e
    · exact .inr (.inr ⟨‹_›,(Option.some.inj e).symm⟩)
    · cases e

theorem brd_none (h : WF D) : brd D w b i = none ↔ i.val ∉ sqs D ∧ i ≠ w ∧ i ≠ b := by
  constructor
  · intro e
    have a : ∀ m ∈ D, m.s ≠ i.val := by
      intro m hm f; rw [brd_man h hm f] at e; cases e
    rw [brd_off a] at e
    refine ⟨fun q => ?_,?_,?_⟩
    · obtain ⟨m,hm,f⟩ := List.mem_map.mp q; exact a m hm f
    · rintro rfl; simp at e
    · rintro rfl; split at e <;> simp at e
  · rintro ⟨a,hw,hb⟩
    rw [brd_off (fun m hm f => a (List.mem_map.mpr ⟨m,hm,f⟩)),ite_eq_right hw,ite_eq_right hb]

theorem Fit.kings (f : Fit D w b) (h : WF D) (e : brd D w b i = some ⟨c,.king⟩) :
    i = at' (isW c) w b := by
  rcases brd_some h e with ⟨m,hm,_,g⟩|⟨rfl,g⟩|⟨rfl,g⟩
  · exact (h.nk m hm (congrArg Piece.kind g)).elim
  · cases g; rfl
  · cases g; rfl

/-! ## Masks for a list -/

/-- Pairs of separated kings off the listed squares. -/
noncomputable def free (D : List Man) : Nat :=
  List.rec (motive := fun _ => Nat) sep (fun m _ x => force x fun x => force (exc m.s) fun y => less x y) D

theorem has_free (h : ∀ m ∈ D, m.s < 64) : Has (free D) w b ↔ Fit D w b := by
  induction D with
  | nil => exact ⟨fun h => ⟨has_sep.mp h,by simp,by simp⟩,fun h => has_sep.mpr h.sep⟩
  | cons m D ih =>
    have e : free (m::D) = less (free D) (exc m.s) := by
      change force (free D) (fun x => force (exc m.s) fun y => less x y) = _
      rw [force_eq,force_eq]
    have x := has_exc (p := ⟨m.s,h m (by simp)⟩) (w := w) (b := b)
    rw [e,has_less,x,ih (fun n hn => h n (by simp [hn]))]
    simp only [Fin.ext_iff]
    constructor
    · rintro ⟨f,g⟩
      refine ⟨f.sep,?_,?_⟩ <;> intro n hn <;> rcases List.mem_cons.mp hn with rfl|hn
      · exact fun e => g (.inl e.symm)
      · exact f.fw n hn
      · exact fun e => g (.inr e.symm)
      · exact f.fb n hn
    · intro f
      exact ⟨⟨f.sep,fun n hn => f.fw n (by simp [hn]),fun n hn => f.fb n (by simp [hn])⟩,
        fun g => g.elim (fun e => f.fw m (by simp) e.symm) (fun e => f.fb m (by simp) e.symm)⟩

/-- Pairs in which some man of the colour attacks the other king past the blockers L. -/
noncomputable def attAll (c : Color) (L : List Nat) (D : List Man) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun m _ x => cond (same m.c c)
    (force x fun x => force (att m.c m.k m.s L) fun y => Nat.lor x y) x) D

theorem same_iff {a b : Color} : same a b = true ↔ a = b := by cases a <;> cases b <;> decide

theorem has_attAll {L : List Nat} : Has (attAll c L D) w b ↔
    ∃ m ∈ D, m.c = c ∧ Has (att m.c m.k m.s L) w b := by
  induction D with
  | nil => simp [show attAll c L [] = 0 from rfl,has_zero]
  | cons m D ih =>
    change Has (cond (same m.c c) (force (attAll c L D) fun x => force (att m.c m.k m.s L)
      fun y => Nat.lor x y) (attAll c L D)) w b ↔ _
    rw [force_eq,force_eq]
    cases e : same m.c c
    · have ne : m.c ≠ c := fun h => by rw [same_iff.mpr h] at e; cases e
      rw [Bool.cond_false,ih]; simp [ne]
    · have eq := same_iff.mp e
      change Has (attAll c L D ||| _) w b ↔ _
      rw [hit_or,ih]
      simp only [List.mem_cons,exists_eq_or_imp,eq,true_and]
      exact or_comm

theorem sqs_lt (h : ∀ m ∈ D, m.s < 64) : ∀ n ∈ sqs D, n < 64 := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
  exact h m hm

theorem off_ends {z s i : Sq} (h : i.val ∈ btw z.val s.val) : i ≠ z ∧ i ≠ s := by
  have e := btw_ends z s
  constructor <;> rintro rfl
  · rw [List.contains_iff_mem.mpr h] at e; cases e.1
  · rw [List.contains_iff_mem.mpr h] at e; cases e.2.1

theorem at_cases (c : Color) (w b : Sq) : (at' (isW c) w b = w ∧ at' (!isW c) w b = b) ∨
    (at' (isW c) w b = b ∧ at' (!isW c) w b = w) := by
  cases c
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

/-- On the decoded board the mask gives exactly the attacks of the listed man. -/
theorem att_brd (h : WF D) (hm : m ∈ D) : Has (att m.c m.k m.s (sqs D)) w b ↔
    check (brd D w b) m.c m.k (at' (!isW m.c) w b) ⟨m.s,h.lt m hm⟩ = true := by
  apply check_att (s := ⟨m.s,h.lt m hm⟩) (h.nk m hm) (sqs_lt h.lt)
  intro i hi
  have n := (off_ends hi).1
  rw [brd_none h]
  rcases at_cases m.c w b with ⟨e,g⟩|⟨e,g⟩ <;> rw [e] <;> rw [g] at n
  · exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,n⟩⟩
  · exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,n,h.1⟩⟩

theorem far_kings (f : Fit D w b) (c : Color) (g : Board) :
    check g c .king (at' (!isW c) w b) (at' (isW c) w b) = false := by
  cases c
  · exact (far_safe f.sep g _).2
  · exact (far_safe f.sep g _).1

/-- Safety of one king, read from the attack mask of the other side. -/
theorem safe_iff (h : WF D) (f : Fit D w b) (c : Color) :
    kingSafe (brd D w b) c = true ↔ ¬ Has (attAll c.opp (sqs D) D) w b := by
  have k := f.king c
  have tgt : at' (!isW c.opp) w b = at' (isW c) w b := by cases c <;> rfl
  constructor
  · intro safe a
    obtain ⟨m,hm,rfl',a⟩ := has_attAll.mp a
    have a' := (att_brd h hm).mp a
    have bad := no_check (c := m.c) (by rw [rfl',opp_opp]; exact safe) (by rw [rfl',opp_opp]; exact k)
      (brd_man h hm rfl : brd D w b ⟨m.s,h.lt m hm⟩ = some m.p)
    rw [show at' (!isW m.c) w b = at' (isW c) w b by rw [rfl']; exact tgt] at a'
    rw [bad] at a'
    cases a'
  · intro no
    apply Low.kingSafe_of _ _ (at' (isW c) w b)
    · intro s hs; exact f.kings h hs
    rw [Bool.eq_false_iff]
    intro ha
    obtain ⟨s,hs⟩ := attacked_iff.mp ha
    obtain ⟨k,hk,_⟩ := atkFrom_spec hs
    rw [from_eq _ hk] at hs
    rcases brd_some h hk with ⟨m,hm,e,p⟩|⟨e,p⟩|⟨e,p⟩
    · obtain ⟨mc,mk,ms⟩ := m
      cases p
      apply no
      refine has_attAll.mpr ⟨_,hm,rfl,?_⟩
      apply (att_brd h hm).mpr
      have : (⟨ms,h.lt _ hm⟩ : Sq) = s := Fin.ext e
      rw [this]
      exact tgt ▸ hs
    · have cc : c.opp = .white := congrArg Piece.color p
      cases congrArg Piece.kind p
      have := far_kings f c.opp (brd D w b)
      rw [tgt,cc] at this
      rw [e,cc] at hs
      exact Bool.noConfusion (this.symm.trans hs)
    · have cc : c.opp = .black := congrArg Piece.color p
      cases congrArg Piece.kind p
      have := far_kings f c.opp (brd D w b)
      rw [tgt,cc] at this
      rw [e,cc] at hs
      exact Bool.noConfusion (this.symm.trans hs)

/-- Pairs allowed with t to move: the king of the side that has just moved is safe. -/
noncomputable def allow (D : List Man) (t : Color) : Nat :=
  force (free D) fun x => force (attAll t (sqs D) D) fun y => less x y

theorem has_allow (h : WF D) : Has (allow D t) w b ↔
    Fit D w b ∧ kingSafe (brd D w b) t.opp = true := by
  rw [allow,force_eq,force_eq,has_less,has_free h.lt]
  apply and_congr_right
  intro f
  rw [safe_iff h f,opp_opp]

/-- Both kings safe. -/
noncomputable def calm (D : List Man) : Nat :=
  force (allow D .white) fun x => force (attAll .black (sqs D) D) fun y => less x y

theorem has_calm (h : WF D) (g : Has (calm D) w b) :
    Fit D w b ∧ kingSafe (brd D w b) .white = true ∧ kingSafe (brd D w b) .black = true := by
  rw [calm,force_eq,force_eq,has_less,has_allow h] at g
  exact ⟨g.1.1,(safe_iff h g.1.1 .white).mpr g.2,g.1.2⟩

/-- Both kings safe, and the king of the side that has just moved can have come
from another square where both were safe. -/
noncomputable def base (D : List Man) (t : Color) : Nat :=
  force (calm D) fun x => force (spread' (isW t.opp) x) fun y => Nat.land x y

end Chess.Few.Four.Grid
