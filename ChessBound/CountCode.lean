import ChessBound.CountSafe
/-!
# Counting boards with a safe king
-/

namespace Chess.Count

/-! ## Letters allowed by the classes -/

def gNe (c : Color) (p : Cls × Sq) : Option Tag :=
  if p.1 = .H then none else some (.m c .N)
def gQe (c : Color) (p : Cls × Sq) : Option Tag :=
  if p.1 = .O ∨ p.1 = .G then none else some (.m c .Q)
def gRe (c : Color) (p : Cls × Sq) : Option Tag :=
  if p.1 = .O then none else some (.m c .R)
def gBe (c : Color) (p : Cls × Sq) : Option Tag :=
  if p.1 = .G then none else some (.m c (if isDark p.2 then .Bd else .Bl))

/-- Letters for the enemy men (restricted by class) and the own men (free); `c` is the color
of the safe king. -/
def G2 (c : Color) : List (Cls × Sq → Option Tag) :=
  gNe c.opp :: gQe c.opp :: gRe c.opp :: gBe c.opp :: sideG (fun p => isDark p.2) c

theorem tag_opts (c : Color) (p : Cls × Sq) (v : Option Piece) (hm : shOf c v = .m)
    (hN : p.1 = .H → v ≠ some ⟨c.opp, .knight⟩)
    (hO : p.1 = .O → v ≠ some ⟨c.opp, .rook⟩ ∧ v ≠ some ⟨c.opp, .queen⟩)
    (hG : p.1 = .G → v ≠ some ⟨c.opp, .bishop⟩ ∧ v ≠ some ⟨c.opp, .queen⟩) :
    tagOf p.2 v ∈ opts (G2 c) p := by
  have hK : ∀ g ∈ G2 c, ∀ t, g p = some t → t ∈ opts (G2 c) p := by
    intro g hg t ht; exact List.mem_filterMap.2 ⟨g, hg, ht⟩
  have hS : ∀ g ∈ sideG (fun p : Cls × Sq => isDark p.2) c, g ∈ G2 c := by
    intro g hg; unfold G2; simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hg)))
  rcases v with _ | ⟨d, k⟩
  · simp [shOf] at hm
  · by_cases hd : d = c
    · subst hd
      cases k
      · cases d <;> simp [shOf] at hm
      · exact hK (gL d .N) (hS _ (by simp only [sideG, List.mem_cons, true_or, or_true])) _ rfl
      · exact hK (gB (fun p => isDark p.2) d) (hS _ (by simp only [sideG, List.mem_cons, true_or]))
          _ rfl
      · exact hK (gL d .R) (hS _ (by simp only [sideG, List.mem_cons, true_or, or_true])) _ rfl
      · exact hK (gL d .Q) (hS _ (by simp only [sideG, List.mem_cons, true_or, or_true])) _ rfl
      · cases d <;> simp [shOf] at hm
    · have hd' : d = c.opp := by cases c <;> cases d <;> simp [Color.opp] at hd ⊢
      subst hd'
      cases k
      · cases c <;> simp [shOf, Color.opp] at hm
      · have : p.1 ≠ .H := fun h => hN h rfl
        exact hK (gNe c.opp) (by simp only [G2, List.mem_cons, true_or]) _ (ite_eq_right this)
      · have : p.1 ≠ .G := fun h => (hG h).1 rfl
        exact hK (gBe c.opp) (by simp only [G2, List.mem_cons, true_or, or_true]) _
          (ite_eq_right this)
      · have : p.1 ≠ .O := fun h => (hO h).1 rfl
        exact hK (gRe c.opp) (by simp only [G2, List.mem_cons, true_or, or_true]) _
          (ite_eq_right this)
      · have : ¬ (p.1 = .O ∨ p.1 = .G) := by
          rintro (h | h)
          · exact (hO h).2 rfl
          · exact (hG h).2 rfl
        exact hK (gQe c.opp) (by simp only [G2, List.mem_cons, true_or, or_true]) _
          (ite_eq_right this)
      · cases c <;> simp [shOf, Color.opp] at hm

section
variable {b : Board} {c : Color} {f r : Fin 8}

/-- A piece behind a run of empty squares is the first man on its ray. -/
theorem first_on_ray (_ : KB b c f r) (d : Int × Int) (i : Nat) (h1 : 1 ≤ i) (h7 : i ≤ 7)
    (G : Nat → Fin 8) (Y : Nat → Nat) (hY : ∀ j, 1 ≤ j → j ≤ i → Y j < 8)
    (hG : ∀ j : Nat, 1 ≤ j → j ≤ i → (f.val : Int) + j * d.1 = (G j).val ∧
      (r.val : Int) + j * d.2 = Y j)
    (he : ∀ j, 1 ≤ j → j < i → b (sqN (G j) (Y j)) = none) (p : Piece)
    (hp : b (sqN (G i) (Y i)) = some p) :
    firstMan b (ray (sqN f r.val) d) = some p := by
  apply firstMan_ray b _ (sqN (G i) (Y i)) d i h1 h7 _ _ p hp
  · intro j hj1 hj2 u hu
    have := shift_sqN f r (G j) (Y j) (hY j hj1 (by omega)) (j * d.1, j * d.2)
      (hG j hj1 (by omega)).1 (hG j hj1 (by omega)).2
    rw [this] at hu
    rw [← Option.some.inj hu]; exact he j hj1 hj2
  · exact shift_sqN f r (G i) (Y i) (hY i h1 (Nat.le_refl _)) _ (hG i h1 (Nat.le_refl _)).1
      (hG i h1 (Nat.le_refl _)).2

theorem nSide_le (f : Fin 8) (δ : Bool) : nSide f.val δ ≤ 7 := by
  unfold nSide; split <;> omega

theorem tag_side (h : KB b c f r) (δ : Bool) (n : Nat) (hn : n ≤ nSide f.val δ) :
    ∀ p ∈ posS c r.val f.val δ (sideB c b f.val δ n), tagOf p.2 (b p.2) ∈ opts (G2 c) p := by
  induction n with
  | zero => intro p hp; cases hp
  | succ n ih =>
    intro p hp
    simp only [sideB, posS, List.mem_append, sideB_length] at hp
    rcases hp with hp | hp
    · obtain ⟨y, hy, rfl⟩ := mem_posAt hp
      rw [Nat.zero_add]
      obtain ⟨hy8, hm⟩ := colB_get' hy
      have hop := run_open c b r.val f.val δ r.isLt n
      simp only at hop
      obtain ⟨o1, o2, o3⟩ := hop
      generalize (run c r.val (sideB c b f.val δ n)).1 = s at *
      have h7 := nSide_le f δ
      have hval : ∀ j, j ≤ n + 1 → ((gAt f.val δ j).val : Int) = f.val + sg δ * j :=
        fun j hj => gAt_val (by omega)
      have hsg : sg δ = 1 ∨ sg δ = -1 := by unfold sg; cases δ <;> simp
      apply tag_opts c _ _ hm.symm
      · intro hc
        simp only at hc ⊢
        have hk : kn r.val (n + 1) y = true := by
          unfold cls at hc
          repeat' split at hc
          all_goals first | (cases hc; done) | assumption
        apply h.un.knight (sg δ * ((n + 1 : Nat) : Int), (y : Int) - r.val)
        · simp only [kn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
          rcases hk with ⟨hn1, hk⟩ | ⟨hn1, hk⟩
          · have : (y : Int) - r.val = 2 ∨ (y : Int) - r.val = -2 := by omega
            rw [hn1]
            rcases this with e | e <;> rw [e] <;> cases δ <;> simp [sg, knightDirs]
          · have : (y : Int) - r.val = 1 ∨ (y : Int) - r.val = -1 := by omega
            rw [hn1]
            rcases this with e | e <;> rw [e] <;> cases δ <;> simp [sg, knightDirs]
        · exact shift_sqN f r _ y hy8 _ (by rw [hval _ (Nat.le_refl _)]) (by simp only; omega)
      · intro hc
        simp only at hc ⊢
        have hk : s.h = true ∧ y = r.val := by
          unfold cls at hc
          repeat' split at hc
          all_goals first | (cases hc; done) | (rename_i hh; simpa using hh)
        obtain ⟨hh, rfl⟩ := hk
        have key : ∀ p, b (sqN (gAt f.val δ (n + 1)) r.val) = some p →
            firstMan b (ray (sqN f r.val) (sg δ, 0)) = some p := by
          intro p hp
          refine first_on_ray h (sg δ, 0) (n + 1) (by omega) (by omega) (gAt f.val δ)
            (fun _ => r.val) (fun _ _ _ => r.isLt) ?_ ?_ p hp
          · intro j _ hj; rw [hval j hj]; simp only [Int.mul_comm]; exact ⟨trivial, by simp⟩
          · intro j hj1 hj2; exact o2 hh j hj1 (by omega)
        have hd : (sg δ, (0 : Int)) ∈ rookDirs := by cases δ <;> simp [sg, rookDirs]
        have hu := h.un.rook _ hd
        exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
      · intro hc
        simp only at hc ⊢
        have hk : (s.u = true ∧ y = r.val + (n + 1)) ∨ (s.d = true ∧ y + (n + 1) = r.val) := by
          unfold cls at hc
          repeat' split at hc
          all_goals first
            | (cases hc; done)
            | (rename_i hh; left; simpa using hh; done)
            | (rename_i hh; right; simpa using hh)
        rcases hk with ⟨hh, rfl⟩ | ⟨hh, hy2⟩
        · have o1' := o1 hh
          have key : ∀ p, b (sqN (gAt f.val δ (n + 1)) (r.val + (n + 1))) = some p →
              firstMan b (ray (sqN f r.val) (sg δ, 1)) = some p := by
            intro p hp
            refine first_on_ray h (sg δ, 1) (n + 1) (by omega) (by omega) (gAt f.val δ)
              (fun j => r.val + j) (fun j _ _ => by omega) ?_ ?_ p hp
            · intro j _ hj; rw [hval j hj]; simp only [Int.mul_comm]; exact ⟨trivial, by simp⟩
            · intro j hj1 hj2; exact o1'.2 j hj1 (by omega)
          have hd : (sg δ, (1 : Int)) ∈ bishopDirs := by cases δ <;> simp [sg, bishopDirs]
          have hu := h.un.bishop _ hd
          exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
        · have o3' := o3 hh
          have hy3 : y = r.val - (n + 1) := by omega
          subst hy3
          have key : ∀ p, b (sqN (gAt f.val δ (n + 1)) (r.val - (n + 1))) = some p →
              firstMan b (ray (sqN f r.val) (sg δ, -1)) = some p := by
            intro p hp
            refine first_on_ray h (sg δ, -1) (n + 1) (by omega) (by omega) (gAt f.val δ)
              (fun j => r.val - j) (fun j _ _ => by omega) ?_ ?_ p hp
            · intro j _ hj; rw [hval j hj]; simp only [Int.mul_comm]; exact ⟨trivial, by omega⟩
            · intro j hj1 hj2; exact o3'.2 j hj1 (by omega)
          have hd : (sg δ, (-1 : Int)) ∈ bishopDirs := by cases δ <;> simp [sg, bishopDirs]
          have hu := h.un.bishop _ hd
          exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
    · exact ih (by omega) p hp

theorem tag_king (h : KB b c f r) :
    ∀ p ∈ posK r.val f (colB c b f), tagOf p.2 (b p.2) ∈ opts (G2 c) p := by
  intro p hp
  unfold posK at hp
  obtain ⟨y, hy, rfl⟩ := mem_posAt hp
  rw [Nat.zero_add]
  obtain ⟨hy8, hm⟩ := colB_get' hy
  obtain ⟨d, hd, hd1, hd2, hd3⟩ := dn_spec r.val (colB c b f)
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := up_spec r.val r.isLt (colB c b f)
  rw [hd, hu]
  apply tag_opts c _ _ hm.symm
  · intro hc; simp only [clK] at hc; split at hc <;> cases hc
  · intro hc
    simp only [clK] at hc ⊢
    have hk : (y < r.val ∧ r.val - y = d + 1) ∨ (r.val < y ∧ y - r.val = u + 1) := by
      split at hc
      · assumption
      · cases hc
    rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have hy3 : y = r.val - (d + 1) := by omega
      subst hy3
      have key : ∀ p, b (sqN f (r.val - (d + 1))) = some p →
          firstMan b (ray (sqN f r.val) (0, -1)) = some p := by
        intro p hp
        refine first_on_ray h (0, -1) (d + 1) (by omega) (by omega) (fun _ => f)
          (fun j => r.val - j) (fun j _ _ => by omega) ?_ ?_ p hp
        · intro j _ hj; exact ⟨by simp, by simp only; omega⟩
        · intro j hj1 hj2
          have := hd3 (j - 1) (by omega)
          rw [show r.val - (j - 1 + 1) = r.val - j by omega] at this
          exact emptyB (by omega) this
      have hu := h.un.rook (0, -1) (by simp [rookDirs])
      exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
    · have hy3 : y = r.val + (u + 1) := by omega
      subst hy3
      have key : ∀ p, b (sqN f (r.val + (u + 1))) = some p →
          firstMan b (ray (sqN f r.val) (0, 1)) = some p := by
        intro p hp
        refine first_on_ray h (0, 1) (u + 1) (by omega) (by omega) (fun _ => f)
          (fun j => r.val + j) (fun j _ _ => by omega) ?_ ?_ p hp
        · intro j _ hj; exact ⟨by simp, by simp only; omega⟩
        · intro j hj1 hj2
          have := hu3 (j - 1) (by omega)
          rw [show r.val + (j - 1) + 1 = r.val + j by omega] at this
          exact emptyB (by omega) this
      have hu := h.un.rook (0, 1) (by simp [rookDirs])
      exact ⟨fun e => hu.1 (key _ e), fun e => hu.2 (key _ e)⟩
  · intro hc; simp only [clK] at hc; split at hc <;> cases hc

end

end Chess.Count
