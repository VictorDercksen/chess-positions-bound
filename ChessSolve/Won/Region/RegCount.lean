import ChessSolve.Won.Region.RegMny
import ChessSolve.Won.Region.RegFull

/-!
# The number of boards of a family

First the squares next to the kings, behind them and at a knight's distance get coarse contents
(a queen or rook, a queen, rook or knight, a bishop, a fixed man, empty). The state is the number
of squares with each coarse content. Then the other squares: occupied or not, bishops, colours,
and at last the kinds of the men.
-/

namespace Chess.WonRegion
open Chess.Low

/-- The class of a coarse content on a square of colour `e`; 99 if there is none. -/
def cls (x : Nat) (e : Bool) : Nat :=
  bif Nat.beq x 48 then 0 else bif Nat.beq x 4 then 1 else bif Nat.beq x 16 then 2 else
  bif Nat.beq x 52 then 3 else bif Nat.beq x 8 then (bif e then 4 else 5) else
  bif Nat.beq x 3072 then 6 else bif Nat.beq x 256 then 7 else bif Nat.beq x 1024 then 8 else
  bif Nat.beq x 3328 then 9 else bif Nat.beq x 512 then (bif e then 10 else 11) else 99

/-- The number of squares with a content of class `k`. -/
def Nc (c : Abs) (k : Nat) : Nat := allSq.countP fun s => cls (c s) (dk s) == k

theorem Nc_aset {c : Abs} {s : Sq} {x k : Nat} (h : cls (c s) (dk s) = 99) (hk : k < 12) :
    Nc (aset c s x) k = Nc c k + if cls x (dk s) = k then 1 else 0 := by
  have h0 : (cls (c s) (dk s) == k) = false := by rw [h]; simp; omega
  split
  · rename_i h1
    refine countP_new nodup_all (mem_all s) h0 (by simp [aset, h1]) ?_
    intro t _ ht; simp [aset, ht]
  · rename_i h1
    rw [Nat.add_zero]
    apply List.countP_congr
    intro t _
    by_cases ht : t = s
    · subst ht; simp only [aset, ite_true, beq_iff_eq]
      constructor
      · intro e; exact absurd e h1
      · intro e; rw [e] at h0; simp at h0
    · simp [aset, ht]

theorem pset_cons (c : Abs) (a : Sq) (L : List Sq) (x : Nat) :
    pset c (a :: L) x = aset (pset c L x) a x := by
  funext s
  simp only [pset, aset, List.contains_cons]
  by_cases h : s = a
  · subst h; simp
  · simp [h]

theorem Nc_pset {c : Abs} {x k k0 : Nat} (hk : k < 12) : ∀ {L : List Sq}, L.Nodup →
    (∀ s, s ∈ L → cls (c s) (dk s) = 99) → (∀ s, s ∈ L → cls x (dk s) = k0) →
    Nc (pset c L x) k = Nc c k + if k0 = k then L.length else 0
  | [], _, _, _ => by rw [pset_nil]; simp
  | a :: L, hl, h1, h2 => by
    rw [List.nodup_cons] at hl
    have ih := Nc_pset (c := c) (x := x) (k0 := k0) hk hl.2 (fun s hs => h1 s (by simp [hs]))
      fun s hs => h2 s (by simp [hs])
    rw [pset_cons, Nc_aset _ hk, ih, h2 a (by simp)]
    · split <;> simp <;> omega
    · rw [pset_out hl.1]; exact h1 a (by simp)

/-- Weight of a class. -/
def wg (x : Nat) (e : Bool) : Nat := bif Nat.blt (cls x e) 12 then Nat.pow 128 (cls x e) else 0

/-- The state: all numbers in one numeral. -/
def Sn (c : Abs) : Nat := sumR 12 fun k => Nc c k * 128 ^ k

theorem sumR_one (a w : Nat → Nat) (k0 : Nat) : ∀ n, sumR n (fun k => (a k + if k0 = k then 1 else 0) * w k) =
    sumR n (fun k => a k * w k) + if k0 < n then w k0 else 0
  | 0 => rfl
  | n + 1 => by
    rw [sumR_succ, sumR_succ, sumR_one a w k0 n, Nat.add_mul]
    by_cases h : k0 = n
    · subst h; simp [Nat.add_assoc]
    · by_cases h1 : k0 < n
      · have h2 : k0 < n + 1 := by omega
        simp only [h, h1, h2, ite_true, ite_false, Nat.zero_mul]; omega
      · have h2 : ¬ k0 < n + 1 := by omega
        simp [h, h1, h2]

theorem sumR_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ k, k < n → f k = g k) → sumR n f = sumR n g
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumR_succ, sumR_succ, sumR_congr fun k hk => h k (by omega), h n (by omega)]

theorem Sn_aset {c : Abs} {s : Sq} {x : Nat} (h : cls (c s) (dk s) = 99) :
    Sn (aset c s x) = Sn c + wg x (dk s) := by
  have e : Sn (aset c s x) =
      sumR 12 fun k => (Nc c k + if cls x (dk s) = k then 1 else 0) * 128 ^ k :=
    sumR_congr fun k hk => by rw [Nc_aset h hk]
  rw [e, sumR_one]
  show _ = Sn c + (bif Nat.blt (cls x (dk s)) 12 then Nat.pow 128 (cls x (dk s)) else 0)
  congr 1
  split
  · rename_i h1; rw [Nat.blt_eq.mpr h1]; rfl
  · rename_i h1
    have : Nat.blt (cls x (dk s)) 12 = false := by
      cases h2 : Nat.blt (cls x (dk s)) 12 with
      | false => rfl
      | true => exact absurd (Nat.blt_eq.mp h2) h1
    rw [this]; rfl

/-- Digit `k` of the state. -/
def dgS (st k : Nat) : Nat := Nat.mod (Nat.div st (Nat.pow 128 k)) 128

theorem dgS_Sn (c : Abs) : ∀ k, k < 12 → dgS (Sn c) k = Nc c k := by
  have hb : ∀ k, Nc c k < 128 := fun k => Nat.lt_of_le_of_lt List.countP_le_length (by decide)
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  have h5 := hb 5; have h6 := hb 6; have h7 := hb 7; have h8 := hb 8; have h9 := hb 9
  have h10 := hb 10; have h11 := hb 11
  -- take the digits off one by one
  have key : ∀ a b k : Nat, a < 128 → (a + b * 128) / 128 ^ (k + 1) = b / 128 ^ k := by
    intro a b k ha
    rw [Nat.pow_succ, Nat.mul_comm (128 ^ k), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt ha, Nat.zero_add]
  have low : ∀ a b : Nat, a < 128 → (a + b * 128) / 128 ^ 0 % 128 = a := by
    intro a b ha; rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have e : Sn c = Nc c 0 + (Nc c 1 + (Nc c 2 + (Nc c 3 + (Nc c 4 + (Nc c 5 + (Nc c 6 + (Nc c 7 +
      (Nc c 8 + (Nc c 9 + (Nc c 10 + (Nc c 11 + 0 * 128) * 128) * 128) * 128) * 128) * 128) * 128) *
      128) * 128) * 128) * 128) * 128 := by
    simp only [Sn, sumR_succ, show ∀ f, sumR 0 f = 0 from fun _ => rfl, Nat.reducePow]; omega
  intro k hk
  show Sn c / 128 ^ k % 128 = _
  rw [e]
  match k, hk with
  | 0, _ => exact low _ _ h0
  | 1, _ => rw [key _ _ _ h0]; exact low _ _ h1
  | 2, _ => rw [key _ _ _ h0, key _ _ _ h1]; exact low _ _ h2
  | 3, _ => rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2]; exact low _ _ h3
  | 4, _ => rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3]; exact low _ _ h4
  | 5, _ => rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3, key _ _ _ h4]; exact low _ _ h5
  | 6, _ =>
    rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3, key _ _ _ h4, key _ _ _ h5]
    exact low _ _ h6
  | 7, _ =>
    rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3, key _ _ _ h4, key _ _ _ h5, key _ _ _ h6]
    exact low _ _ h7
  | 8, _ =>
    rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3, key _ _ _ h4, key _ _ _ h5, key _ _ _ h6,
      key _ _ _ h7]
    exact low _ _ h8
  | 9, _ =>
    rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3, key _ _ _ h4, key _ _ _ h5, key _ _ _ h6,
      key _ _ _ h7, key _ _ _ h8]
    exact low _ _ h9
  | 10, _ =>
    rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3, key _ _ _ h4, key _ _ _ h5, key _ _ _ h6,
      key _ _ _ h7, key _ _ _ h8, key _ _ _ h9]
    exact low _ _ h10
  | 11, _ =>
    rw [key _ _ _ h0, key _ _ _ h1, key _ _ _ h2, key _ _ _ h3, key _ _ _ h4, key _ _ _ h5, key _ _ _ h6,
      key _ _ _ h7, key _ _ _ h8, key _ _ _ h9, key _ _ _ h10]
    exact low _ _ h11
  | n + 12, h => omega

/-! ## The special squares -/

/-- A choice: squares with their coarse contents. -/
abbrev Opt := List (Sq × Nat)

def asets (c : Abs) (o : Opt) : Abs := o.foldr (fun p c => aset c p.1 p.2) c

def incO (o : Opt) : Nat := o.foldr (fun p a => Nat.add (wg p.2 (dk p.1)) a) 0

/-- `H` is the value of a state after all choices. -/
noncomputable def Vs (H : Nat → Nat) (its : List (List Opt)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) H (fun it _ ih st =>
    List.rec (motive := fun _ => Nat) 0 (fun o _ acc => Nat.add acc (force (Nat.add st (incO o)) ih)) it) its

def clash (o o' : Opt) : Bool :=
  o.any fun p => o'.any fun q => p.1 == q.1 && Nat.beq (Nat.land p.2 q.2) 0

/-- The conditions for a list of choices with the squares `qs`. -/
noncomputable def itOK (A0 : Abs) (D qs : List Sq) (it : List Opt) : Bool :=
  decide qs.Nodup && qs.all (fun s => !D.contains s) &&
  it.all (fun o => o.map (·.1) == qs && o.all fun p =>
    Nat.beq (Nat.land p.2 (A0 p.1)) p.2 && (Nat.beq p.2 1 || Nat.blt (cls p.2 (dk p.1)) 12)) &&
  (List.rec (motive := fun _ => Bool) true (fun o os ih => os.all (fun o' => clash o o') && ih) it)

noncomputable def itsOK (A0 : Abs) : List Sq → List (List Sq × List Opt) → Bool
  | _, [] => true
  | D, (qs, it) :: its => itOK A0 D qs it && itsOK A0 (qs ++ D) its

def allD : List Sq → List (List Sq × List Opt) → List Sq
  | D, [] => D
  | D, (qs, _) :: its => allD (qs ++ D) its

/-- The board known in part after the choices on the squares `D`. -/
structure InvS (A0 : Abs) (D : List Sq) (c : Abs) (st : Nat) : Prop where
  out : ∀ s, s ∉ D → c s = A0 s
  inn : ∀ s, s ∈ D → c s = 1 ∨ cls (c s) (dk s) < 12
  sub : ∀ s, SubM (c s) (A0 s)
  st : st = Sn c

/-- The board fits a choice. -/
def FitO (b : Board) (o : Opt) : Prop := ∀ p, p ∈ o → p.2.testBit (cod (b p.1)) = true

theorem asets_out {c : Abs} : ∀ {o : Opt} {s : Sq}, s ∉ o.map (·.1) → asets c o s = c s
  | [], _, _ => rfl
  | p :: o, s, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have e : asets c (p :: o) = aset (asets c o) p.1 p.2 := rfl
    rw [e]; simp only [aset, h.1, ite_false]; exact asets_out h.2

theorem asets_in {c : Abs} : ∀ {o : Opt}, (o.map (·.1)).Nodup → ∀ p, p ∈ o → asets c o p.1 = p.2
  | [], _, _, h => by cases h
  | q :: o, hn, p, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have e : asets c (q :: o) = aset (asets c o) q.1 q.2 := rfl
    rw [e]
    rcases List.mem_cons.mp h with rfl | h
    · simp [aset]
    · have : p.1 ≠ q.1 := fun e => hn.1 (by rw [← e]; exact List.mem_map.mpr ⟨p, h, rfl⟩)
      simp only [aset, this, ite_false]; exact asets_in hn.2 p h

theorem Sn_asets {c : Abs} : ∀ {o : Opt}, (o.map (·.1)).Nodup →
    (∀ s, s ∈ o.map (·.1) → cls (c s) (dk s) = 99) → Sn (asets c o) = Sn c + incO o
  | [], _, _ => (Nat.add_zero _).symm
  | p :: o, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have e : asets c (p :: o) = aset (asets c o) p.1 p.2 := rfl
    rw [e, Sn_aset (by rw [asets_out hn.1]; exact h p.1 (by simp)),
      Sn_asets hn.2 fun s hs => h s (by simp only [List.map_cons, List.mem_cons]; exact .inr hs)]
    show _ = Sn c + (wg p.2 (dk p.1) + incO o)
    omega

theorem specials {A0 : Abs} {H : Nat → Nat} {Q : Board → Prop} (hA : ∀ s, cls (A0 s) (dk s) = 99) :
    ∀ (its : List (List Sq × List Opt)) (D : List Sq) (c : Abs) (st : Nat), itsOK A0 D its = true →
    InvS A0 D c st →
    (∀ c st, InvS A0 (allD D its) c st → Mny (fun b => Mem c b ∧ Q b) (H st)) →
    Mny (fun b => (Mem c b ∧ Q b) ∧ ∀ it, it ∈ its → ∃ o, o ∈ it.2 ∧ FitO b o) (Vs H (its.map (·.2)) st)
  | [], D, c, st, _, hI, h => (h c st hI).mono (Nat.le_refl _) fun b hb => ⟨hb, by simp⟩
  | (qs, it) :: its, D, c, st, hok, hI, h => by
    simp only [itsOK, Bool.and_eq_true] at hok
    obtain ⟨h1, h2⟩ := hok
    simp only [itOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h1
    have hD : ∀ s, s ∈ qs → s ∉ D := fun s hs => by simpa using h4 s hs
    let V := Vs H (its.map (·.2))
    -- one choice
    have one : ∀ o, o ∈ it → Mny (fun b => ((Mem c b ∧ Q b) ∧ ∀ it, it ∈ its → ∃ o, o ∈ it.2 ∧ FitO b o) ∧
        FitO b o) (V (st + incO o)) := by
      intro o ho
      obtain ⟨h7, h8⟩ := h5 o ho
      have hn : (o.map (·.1)).Nodup := by rw [h7]; exact h3
      have hin := asets_in (c := c) hn
      have hmem : ∀ s, s ∈ qs → ∃ p, p ∈ o ∧ p.1 = s := by
        intro s hs; rw [← h7] at hs
        obtain ⟨p, hp, e⟩ := List.mem_map.mp hs; exact ⟨p, hp, e⟩
      have hle : ∀ s, SubM (asets c o s) (c s) := by
        intro s
        by_cases hs : s ∈ qs
        · obtain ⟨p, hp, rfl⟩ := hmem s hs
          rw [hin p hp, hI.out p.1 (hD _ hs)]
          exact SubM.of (Nat.eq_of_beq_eq_true (h8 p hp).1)
        · rw [asets_out (by rw [h7]; exact hs)]; exact fun _ h => h
      have hI' : InvS A0 (qs ++ D) (asets c o) (st + incO o) := by
        refine ⟨fun s hs => ?_, fun s hs => ?_, fun s j hj => hI.sub s j (hle s j hj), ?_⟩
        · simp only [List.mem_append, not_or] at hs
          rw [asets_out (by rw [h7]; exact hs.1)]; exact hI.out s hs.2
        · by_cases hsq : s ∈ qs
          · obtain ⟨p, hp, rfl⟩ := hmem s hsq
            rw [hin p hp]
            have := (h8 p hp).2
            simp only [Bool.or_eq_true] at this
            exact this.imp Nat.eq_of_beq_eq_true fun h => Nat.blt_eq.mp h
          · rw [asets_out (by rw [h7]; exact hsq)]
            exact hI.inn s ((List.mem_append.mp hs).resolve_left hsq)
        · rw [Sn_asets hn fun s hs => ?_, hI.st]
          rw [h7] at hs; rw [hI.out s (hD s hs)]; exact hA s
      refine (specials hA its (qs ++ D) (asets c o) (st + incO o) h2 hI' h).mono (Nat.le_refl _) ?_
      rintro b ⟨⟨h9, h10⟩, h11⟩
      refine ⟨⟨⟨h9.le fun s => hle s, h10⟩, h11⟩, fun p hp => ?_⟩
      have := h9 p.1
      rwa [hin p hp] at this
    -- all choices
    have all : ∀ os : List Opt, (∀ o, o ∈ os → o ∈ it) →
        List.rec (motive := fun _ => Bool) true (fun o os ih => os.all (fun o' => clash o o') && ih) os = true →
        Mny (fun b => ((Mem c b ∧ Q b) ∧ ∀ it, it ∈ its → ∃ o, o ∈ it.2 ∧ FitO b o) ∧
          ∃ o, o ∈ os ∧ FitO b o)
          (List.rec (motive := fun _ => Nat) 0 (fun o _ acc => Nat.add acc (force (Nat.add st (incO o)) V)) os) := by
      intro os
      induction os with
      | nil => intro _ _; exact Mny.zero _
      | cons o os ih =>
        intro hs hc
        simp only [Bool.and_eq_true] at hc
        have k1 := ih (fun o ho => hs o (by simp [ho])) hc.2
        have k2 := one o (hs o (by simp))
        show Mny _ (_ + force (st + incO o) V)
        rw [force_eq]
        refine Mny.add k1 k2 ?_ (fun b hb => ⟨hb.1, hb.2.imp fun o h => ⟨by simp [h.1], h.2⟩⟩)
          fun b hb => ⟨hb.1, o, by simp, hb.2⟩
        rintro b ⟨-, o', ho', h9⟩ ⟨-, h10⟩
        have h11 := List.all_eq_true.mp hc.1 o' ho'
        simp only [clash, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h11
        obtain ⟨p, hp, q, hq, e, h12⟩ := h11
        have h13 := h10 p hp
        have h14 := h9 q hq
        rw [e] at h13
        have h12 : p.2 &&& q.2 = 0 := Nat.eq_of_beq_eq_true h12
        have := congrArg (fun n => n.testBit (cod (b q.1))) h12
        simp [Nat.testBit_and, h13, h14] at this
    refine (all it (fun _ h => h) h6).mono (Nat.le_refl _) ?_
    rintro b ⟨⟨h7, h8⟩, h9⟩
    exact ⟨h7, fun it' hit' => (List.mem_cons.mp hit').elim (fun e => by rw [e]; exact h9) (h8 it')⟩

end Chess.WonRegion
