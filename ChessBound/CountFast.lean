import ChessBound.CountEval
import ChessBound.CountPos
/-!
# Kernel-friendly forms of the tables
-/

namespace Chess.Count

set_option Elab.async false

/-! ## The material table -/

def bwF (N b s : Nat) : Nat :=
  if s = 0 then chF N b - (if b < 2 then 0 else chF (N / 2) b + chF (N - N / 2) b)
  else if b < 2 then 0 else chF (N / 2) b + chF (N - N / 2) b

/-- `WN` as a nested sum that shares common factors. -/
def WF (N : Nat) : Nat :=
  S (List.range 11) fun b => S (if b < 2 then [0] else [0, 1]) fun s => bwF N b s *
    S (List.range 10) fun q => chF (N - b) q *
      S (List.range 11) fun r =>
        if (q - 1) + (r - 2) + (b - 2 + s) ≤ 8 then chF (N - b - q) r *
          S (List.range (11 - ((q - 1) + (r - 2) + (b - 2 + s)))) fun n =>
            chF (N - b - q - r) n * B1 ^ (16 * exk b s q r n + (b + q + r + n))
        else 0

theorem S_ite_range (M n : Nat) (h : n ≤ M) (f : Nat → Nat) :
    S (List.range M) (fun i => if i < n then f i else 0) = S (List.range n) f := by
  have h1 : S (List.range n) f = S (List.range n) (fun i => if i < n then f i else 0) := by
    apply S_congr; intro i hi; rw [List.mem_range] at hi; rw [ite_eq_left hi]
  rw [h1]
  apply Nat.le_antisymm
  · apply S_range_le; intro i hi; exact ite_eq_right (by omega)
  · exact S_range_mono h _

theorem WF_eq (N : Nat) : WF N = WN N := by
  have hok : ∀ x : Kap, x.ok = false → x.ok = false := fun _ h => h
  have h1 : WN N = S kapAll (fun x => if x.ok then x.wF N * B1 ^ x.key else 0) := by
    unfold WN kapL
    rw [S_filter_le kapAll Kap.ok (fun x => if x.ok then x.wF N * B1 ^ x.key else 0)]
    · apply S_congr; intro x hx
      rw [ite_eq_left (List.mem_filter.1 hx).2]
    · intro x hx; simp [hx]
  rw [h1]
  unfold WF kapAll
  simp only [S_flatMap, S_map]
  apply S_congr; intro b _
  have hs : ∀ f : Nat → Nat, (b < 2 → f 1 = 0) →
      S (if b < 2 then [0] else [0, 1]) f = S [0, 1] f := by
    intro f hf; split
    · rename_i h; simp [hf h]
    · rfl
  rw [hs]
  · apply S_congr; intro s hs
    have hs : s ≤ 1 := by simp at hs; omega
    simp only [← S_mul_left]
    apply S_congr; intro q _
    apply S_congr; intro r _
    by_cases hbs : s = 0 ∨ 2 ≤ b
    · split
      · rename_i he
        simp only [← S_mul_left]
        rw [← S_ite_range 11 _ (by omega)]
        apply S_congr; intro n _
        have : (Kap.ok ⟨b, s, q, r, n⟩ = true) ↔
            n < 11 - ((q - 1) + (r - 2) + (b - 2 + s)) := by
          rw [Kap.ok_iff]; simp only [Kap.e, exk]; omega
        by_cases hn : n < 11 - ((q - 1) + (r - 2) + (b - 2 + s))
        · rw [ite_eq_left hn, ite_eq_left (this.2 hn)]
          simp only [Kap.wF, Kap.key, Kap.e, Kap.k, bwF]
          simp only [Nat.mul_assoc]
        · rw [ite_eq_right hn, ite_eq_right (fun h => hn (this.1 h))]
      · rename_i he
        rw [Nat.mul_zero, Nat.mul_zero, S_eq_zero]
        intro n _
        apply ite_eq_right
        rw [Kap.ok_iff]; simp only [Kap.e, exk]; omega
    · have h0 : bwF N b s = 0 := by unfold bwF; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h0, Nat.zero_mul, S_eq_zero]
      intro n _
      apply ite_eq_right
      rw [Kap.ok_iff]; simp only; omega
  · intro hb
    have : bwF N b 1 = 0 := by unfold bwF; rw [ite_eq_right (by omega), ite_eq_left hb]
    rw [this, Nat.zero_mul]

theorem mono_le (n b : Nat) : mono n b ≤ ch n b := by
  unfold mono
  split
  · exact Nat.zero_le _
  · rename_i hb
    have : ∀ x y b, 1 ≤ b → ch x b + ch y b ≤ ch (x + y) b := by
      intro x y b hb
      induction y generalizing b with
      | zero => rw [Nat.add_zero, ch_eq_zero (show 0 < b by omega)]; omega
      | succ y ih =>
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [← Nat.add_assoc, ch_succ, ch_succ]
        have := ih (b + 1) (by omega)
        have := ch_mono b (show y ≤ x + y by omega)
        omega
    have h2 := this (n / 2) (n - n / 2) b (by omega)
    rwa [show n / 2 + (n - n / 2) = n by omega] at h2

/-- A crude bound on the number of placements, independent of `N ≤ 63`. -/
def crude (n : Nat) : Nat :=
  S (List.range 11) (fun b => 2 * ch n b) * (S (List.range 10) (ch n) *
    (S (List.range 11) (ch n) * S (List.range 11) (ch n)))

theorem sum_w_lt {N : Nat} (h : N < 64) (hc : crude 63 < B1) :
    S kapL (fun x => x.wF N) < B1 := by
  refine Nat.lt_of_le_of_lt ?_ hc
  have hm : ∀ {n} k, n ≤ N → ch n k ≤ ch 63 k := fun k h' => ch_mono k (by omega)
  have h1 : S kapL (fun x => x.wF N) ≤ S kapAll (fun x =>
      ch 63 x.b * (ch 63 x.q * (ch 63 x.r * ch 63 x.n))) := by
    have : S kapL (fun x => x.wF N) = S kapAll (fun x => if x.ok then x.wF N else 0) := by
      unfold kapL
      rw [S_filter_le kapAll Kap.ok (fun x => if x.ok then x.wF N else 0)]
      · apply S_congr; intro x hx
        rw [ite_eq_left (List.mem_filter.1 hx).2]
      · intro x hx; simp [hx]
    rw [this]
    apply S_mono; intro x _
    split
    · rw [Kap.wF_eq h]
      unfold Kap.w
      refine Nat.mul_le_mul ?_ (Nat.mul_le_mul (hm _ (by omega)) (Nat.mul_le_mul
        (hm _ (by omega)) (hm _ (by omega))))
      refine Nat.le_trans ?_ (hm x.b (Nat.le_refl N))
      unfold bw; split
      · exact Nat.sub_le _ _
      · exact mono_le _ _
    · exact Nat.zero_le _
  refine Nat.le_trans h1 (Nat.le_of_eq ?_)
  unfold kapAll crude
  simp only [S_flatMap, S_map, S_mul_left, S_mul_right, S_cons, S_nil]
  rw [Nat.add_zero, ← Nat.two_mul]; ac_rfl

/-- Check that a table lists the values `WF N`, `WF (N + 1)`, ... -/
def chkW : Nat → List Nat → Bool
  | _, [] => true
  | N, v :: t => Nat.beq v (WF N) && chkW (N + 1) t

theorem chkW_getD : ∀ (l : List Nat) (N : Nat), chkW N l = true → ∀ i < l.length,
    l.getD i 0 = WF (N + i)
  | [], _, _, i, h => by cases h
  | v :: t, N, h, i, hi => by
    simp only [chkW, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using Nat.eq_of_beq_eq_true h.1
    | succ i =>
      have := chkW_getD t (N + 1) h.2 i (by simpa using hi)
      rw [List.getD_cons_succ, this]; congr 1; omega

theorem tabOK_of_chk {tab : List Nat} (h : chkW 0 tab = true) (hl : tab.length ≤ 64)
    (hc : crude 63 < B1) : tabOK tab := by
  intro N hN
  refine ⟨by omega, ?_, sum_w_lt (by omega) hc⟩
  have := chkW_getD tab 0 h N hN
  rw [this, Nat.zero_add, WF_eq]

/-! ## Shared tables for the final sum -/

theorem getD_map_range (n i _d : Nat) (h : i < n) {α : Type} (f : Nat → α) (e : α) :
    ((List.range n).map f).getD i e = f i := by
  simp [List.getD_eq_getElem?_getD, h]

def pvT (tab : List Nat) (n : Nat) : List (List Nat) :=
  (List.range n).map fun N => (List.range 9).map fun b => PV tab N b

def puT (tab : List Nat) (n : Nat) : List (List (List Nat)) :=
  (List.range n).map fun N => (List.range 9).map fun a => (List.range 16).map fun k =>
    PU tab N a k

def PPF (pu : List (List (List Nat))) (pv : List (List Nat)) (N a b : Nat) : Nat :=
  S (List.range 16) fun k => (((pu.getD N []).getD a []).getD k 0) * ((pv.getD (N - k) []).getD b 0)

theorem PPF_eq (tab : List Nat) (n N a b : Nat) (hN : N < n) (ha : a < 9) (hb : b < 9) :
    PPF (puT tab n) (pvT tab n) N a b = PP tab N a b := by
  unfold PPF PP puT pvT
  apply S_congr; intro k hk
  rw [List.mem_range] at hk
  rw [getD_map_range _ _ 0 hN, getD_map_range _ _ 0 ha, getD_map_range _ _ 0 hk,
    getD_map_range _ _ 0 (show N - k < n by omega), getD_map_range _ _ 0 hb]

/-- Cumulated pawn counts. -/
def cumOK (cc : List (List (List Nat))) (c : Nat → Nat → Nat → Nat) : Prop :=
  ∀ a < 9, ∀ b < 9, ∀ t, ((cc.getD a []).getD b []).getD t 0 =
    S (List.range 9) fun m => if t ≤ m then c a b m else 0

def matF2 (pp : Nat) (l : List Nat) (y : Nat) : Nat :=
  S (List.range 48) fun s => pp / B2 ^ s % B2 * l.getD (y + s - 40) 0

def patF (pu : List (List (List Nat))) (pv : List (List Nat)) (cc : List (List (List Nat)))
    (nf occ kw kb : Nat) : Nat :=
  S (List.range 9) fun a => S (List.range 9) fun b =>
    kingW kw kb (64 - nf - a - b) *
      matF2 (PPF pu pv (64 - nf - a - b - kw - kb) a b) ((cc.getD a []).getD b [])
        (occ + kw + kb + 2 * (a + b))

theorem matF2_eq (tab : List Nat) (l : List Nat) (c : Nat → Nat) (a b x N : Nat)
    (h : ∀ t, l.getD t 0 = S (List.range 9) fun m => if t ≤ m then c m else 0) :
    matF2 (PP tab N a b) l (x + 2 * (a + b)) = matE tab c a b x N := by
  unfold matF2 matE
  generalize PP tab N a b = p
  apply S_congr; intro s _
  have : l.getD (x + 2 * (a + b) + s - 40) 0 = HH c a b x s := by
    rw [h]; unfold HH
    apply S_congr; intro m _
    by_cases h : x + s + 2 * (a + b) ≤ 40 + m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [this]

theorem patF_eq (tab : List Nat) (n : Nat) (cc : List (List (List Nat)))
    (c : Nat → Nat → Nat → Nat) (hc : cumOK cc c) (nf occ kw kb : Nat)
    (hn : 64 - nf - kw - kb < n) :
    patF (puT tab n) (pvT tab n) cc nf occ kw kb = patE tab c nf occ kw kb := by
  unfold patF patE
  apply S_congr; intro a ha
  apply S_congr; intro b hb
  rw [List.mem_range] at ha hb
  rw [PPF_eq _ _ _ _ _ (by omega) ha hb]
  exact congrArg _ (matF2_eq tab _ _ a b _ _ (hc a ha b hb))

/-! ## Pawn polynomials by file type -/

def nx : Sy → Sy | .x => .h | y => y

/-- Packed polynomial of a file with the given alphabets. -/
def colT (As : List (List Sy)) : Nat := S (pi As) fun u => Bp ^ colIdx u

theorem S_pi_map {α : Type u} {β : Type v} (g : α → β) (As : List (List α)) (f : List β → Nat) :
    S (pi (As.map (List.map g))) f = S (pi As) (fun u => f (u.map g)) := by
  induction As generalizing f with
  | nil => simp
  | cons A As ih => simp only [List.map_cons, S_pi_cons, S_map, ih]

theorem colIdx_nx (u : List Sy) : colIdx (u.map nx) = colIdx u := by
  have h1 : ∀ st, (u.map nx).foldl stepS st = u.foldl stepS st := by
    induction u with
    | nil => intro st; rfl
    | cons y u ih =>
      intro st
      simp only [List.map_cons, List.foldl_cons, ih]
      congr 1
      obtain ⟨w, m⟩ := st
      cases y <;> cases w <;> rfl
  have h2 : ∀ y, y = Sy.w ∨ y = Sy.b → (u.map nx).countP (· = y) = u.countP (· = y) := by
    intro y hy
    rw [List.countP_map]; apply List.countP_congr
    intro z _
    rcases hy with rfl | rfl <;> cases z <;> simp [nx]
  unfold colIdx
  rw [h1, h2 _ (Or.inl rfl), h2 _ (Or.inr rfl)]

theorem fileT_eq (P : Pat) (f : Fin 8) :
    fileT P f = colT (((fileSqs f).map P.alph).map (List.map nx)) := by
  unfold fileT colT
  rw [S_pi_map]
  apply S_congr; intro u _; rw [colIdx_nx]

def coefL : List Sy := [.h, .w, .b]
/-- Alphabets of an ordinary file. -/
def L0 : List (List Sy) := [[.h], coefL, coefL, coefL, coefL, coefL, coefL, [.h]]
/-- File with a pawn of color `c` that just advanced two squares. -/
def LE : Color → List (List Sy)
  | .white => [[.h], [.h], [.h], [.w], coefL, coefL, coefL, [.h]]
  | .black => [[.h], coefL, coefL, coefL, [.b], [.h], [.h], [.h]]
/-- File with an opposing pawn beside it. -/
def LD : Color → List (List Sy)
  | .white => [[.h], coefL, coefL, [.b], coefL, coefL, coefL, [.h]]
  | .black => [[.h], coefL, coefL, coefL, [.w], coefL, coefL, [.h]]

/-- Kinds of pawn polynomials: no en passant, or en passant after a move by `c`. -/
def TT : Option Color → Nat
  | none => colT L0 ^ 8
  | some c => colT L0 ^ 6 * (colT (LE c) * colT (LD c))

def Case.cls (k : Case) : Option Color := k.ep.map fun _ => k.turn.opp

/-- Expected type of file `f`. -/
def Case.colA (k : Case) (f : Fin 8) : List (List Sy) :=
  match k.ep with
  | none => L0
  | some (g, u) => if f = g then LE k.turn.opp else
      if f = (if u then g + 1 else g - 1) then LD k.turn.opp else L0

theorem colA_ok : ∀ k ∈ cases, ∀ f : Fin 8,
    ((fileSqs f).map k.pat.alph).map (List.map nx) = k.colA f := by
  apply forall_cases
  intro t a b
  cases t <;> cases a <;> cases b <;> decide +kernel

theorem T_cls (k : Case) (hk : k ∈ cases) :
    prodL ((List.finRange 8).map (fileT k.pat)) = TT k.cls := by
  have h1 : (List.finRange 8).map (fileT k.pat) =
      (List.finRange 8).map fun f => colT (k.colA f) := by
    apply List.map_congr_left; intro f _
    rw [fileT_eq, colA_ok k hk f]
  rw [h1]
  have hep : ∀ e, k.ep = some e → e ∈ epCases := by
    intro e he
    simp only [cases, casesOf, List.mem_flatMap, List.mem_map] at hk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, x, hx, rfl⟩ := hk
    simp only at he; subst he
    simpa using hx
  unfold Case.colA Case.cls
  cases he : k.ep with
  | none =>
    simp only [Option.map_none, TT]
    generalize colT L0 = z
    have : (List.finRange 8).map (fun _ => z) = [z, z, z, z, z, z, z, z] := rfl
    rw [this]; simp [prodL, Nat.pow_succ]; ac_rfl
  | some e =>
    obtain ⟨g, u⟩ := e
    have hm := hep _ he
    simp only [Option.map_some, TT]
    have key : ∀ e ∈ epCases, ∀ z p q : Nat, prodL ((List.finRange 8).map fun f =>
        if f = e.1 then p else if f = (if e.2 then e.1 + 1 else e.1 - 1) then q else z) =
        z ^ 6 * (p * q) := by
      intro e he z p q
      have : ∀ e ∈ epCases, ((List.finRange 8).map fun f : Fin 8 =>
        if f = e.1 then 0 else if f = (if e.2 then e.1 + 1 else e.1 - 1) then 1 else 2).Perm
          [0, 1, 2, 2, 2, 2, 2, 2] := by decide +kernel
      have h2 := this e he
      have h3 : ∀ l l' : List Nat, l.Perm l' → prodL l = prodL l' := by
        intro l l' h
        induction h with
        | nil => rfl
        | cons _ _ ih => simp only [prodL, List.foldr_cons] at ih ⊢; rw [ih]
        | swap x y l => simp only [prodL, List.foldr_cons]; exact Nat.mul_left_comm _ _ _
        | trans _ _ h1 h2 => exact h1.trans h2
      have h4 := h3 _ _ (h2.map fun i => if i = 0 then p else if i = 1 then q else z)
      rw [List.map_map] at h4
      have h5 : ((fun i : Nat => if i = 0 then p else if i = 1 then q else z) ∘ fun f : Fin 8 =>
          if f = e.1 then 0 else if f = (if e.2 then e.1 + 1 else e.1 - 1) then 1 else 2) =
          fun f => if f = e.1 then p else if f = (if e.2 then e.1 + 1 else e.1 - 1) then q else z := by
        funext f; simp only [Function.comp]
        generalize (if e.2 = true then e.1 + 1 else e.1 - 1) = g'
        by_cases h1 : f = e.1
        · simp [h1]
        · by_cases h2 : f = g'
          · simp only [h2, ite_true]
            by_cases h3 : g' = e.1
            · exact (h1 (h2.trans h3)).elim
            · simp [h3]
          · simp [h1, h2]
      rw [h5] at h4
      rw [h4]
      simp [prodL, Nat.pow_succ]; ac_rfl
    rw [← key (g, u) hm]
    congr 1
    apply List.map_congr_left; intro f _
    simp only
    split
    · rfl
    · exact apply_ite colT _ _ _

/-! ## Reading the pawn coefficients -/

theorem coefT_mod (T a b m : Nat) (ha : a < 9) (hb : b < 9) (hm : m < 9) :
    coefT (T % Bp ^ 18432) a b m = coefT T a b m := by
  unfold coefT
  generalize hi : 2048 * a + 32 * b + m = i
  have h1 : 18432 = i + (18432 - i) := by omega
  rw [h1, Nat.pow_add, Nat.mod_mul_right_div_self]
  have h2 : 18432 - i = 1 + (18431 - i) := by omega
  rw [h2, Nat.pow_add, Nat.pow_one, Nat.mod_mul_right_mod]

def getC (c : List (List (List Nat))) (a b m : Nat) : Nat := ((c.getD a []).getD b []).getD m 0

/-- Check a literal table of pawn coefficients against the packed polynomial. -/
def chkC (c : List (List (List Nat))) (T : Nat) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun m =>
    Nat.beq (coefT T a b m) (getC c a b m)

theorem chkC_ok {c : List (List (List Nat))} {T : Nat} (h : chkC c (T % Bp ^ 18432) = true) :
    ∀ a < 9, ∀ b < 9, ∀ m < 9, coefT T a b m = getC c a b m := by
  intro a ha b hb m hm
  simp only [chkC, List.all_eq_true, List.mem_range] at h
  rw [← coefT_mod T a b m ha hb hm]; exact Nat.eq_of_beq_eq_true (h a ha b hb m hm)

/-- Cumulated table. -/
def cumL (c : List (List (List Nat))) : List (List (List Nat)) :=
  (List.range 9).map fun a => (List.range 9).map fun b => (List.range 9).map fun t =>
    S (List.range 9) fun m => if t ≤ m then getC c a b m else 0

theorem cumL_ok (c : List (List (List Nat))) : cumOK (cumL c) (getC c) := by
  intro a ha b hb t
  unfold cumL
  rw [getD_map_range _ _ 0 ha, getD_map_range _ _ 0 hb]
  by_cases ht : t < 9
  · rw [getD_map_range _ _ 0 ht]
  · rw [S_eq_zero]
    · simp [List.getD_eq_getElem?_getD, ht]
    · intro m hm; rw [List.mem_range] at hm; exact ite_eq_right (by omega)

end Chess.Count
