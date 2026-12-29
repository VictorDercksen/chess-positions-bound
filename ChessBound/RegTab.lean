import ChessBound.RegH

/-! # The value in parts, so that the kernel needs less memory -/

namespace Chess.Reg

/-- A table: states and values. -/
noncomputable def lk (l : List (Nat × Nat)) (s : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih => bif Nat.beq p.1 s then p.2 else ih) l

noncomputable def tabOK (V : Nat → Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun p _ ih => Nat.ble p.2 (V p.1) && ih) l

theorem tabOK_append {V : Nat → Nat} : ∀ {l l' : List (Nat × Nat)}, tabOK V l = true → tabOK V l' = true →
    tabOK V (l ++ l') = true
  | [], _, _, h' => h'
  | p :: l, l', h, h' => by
    have e : ∀ l : List (Nat × Nat), tabOK V (p :: l) = (Nat.ble p.2 (V p.1) && tabOK V l) := fun _ => rfl
    rw [e, Bool.and_eq_true] at h
    rw [List.cons_append, e, h.1, tabOK_append h.2 h']; rfl

theorem lk_le {V : Nat → Nat} : ∀ {l : List (Nat × Nat)}, tabOK V l = true → ∀ s, lk l s ≤ V s
  | [], _, s => Nat.zero_le _
  | p :: l, h, s => by
    have e : tabOK V (p :: l) = (Nat.ble p.2 (V p.1) && tabOK V l) := rfl
    rw [e, Bool.and_eq_true] at h
    have e2 : lk (p :: l) s = bif Nat.beq p.1 s then p.2 else lk l s := rfl
    rw [e2]
    cases hb : Nat.beq p.1 s with
    | true => rw [← Nat.eq_of_beq_eq_true hb]; exact Nat.ble_eq.mp h.1
    | false => exact lk_le h.2 s

theorem Vs_append (H : Nat → Nat) : ∀ (i1 i2 : List (List Opt)) (st : Nat),
    Vs H (i1 ++ i2) st = Vs (Vs H i2) i1 st
  | [], _, _ => rfl
  | it :: i1, i2, st => by
    have e : ∀ (H : Nat → Nat) i, Vs H (it :: i) st = List.rec (motive := fun _ => Nat) 0 (fun o _ acc =>
      Nat.add acc (force (Nat.add st (incO o)) (Vs H i))) it := fun _ _ => rfl
    rw [List.cons_append, e, e]
    have : Vs H (i1 ++ i2) = Vs (Vs H i2) i1 := funext (Vs_append H i1 i2)
    rw [this]

theorem Vs_mono {H H' : Nat → Nat} (h : ∀ s, H s ≤ H' s) : ∀ (its : List (List Opt)) (st : Nat),
    Vs H its st ≤ Vs H' its st
  | [], st => h st
  | it :: its, st => by
    have e : ∀ (H : Nat → Nat), Vs H (it :: its) st = List.rec (motive := fun _ => Nat) 0 (fun o _ acc =>
      Nat.add acc (force (Nat.add st (incO o)) (Vs H its))) it := fun _ => rfl
    rw [e, e]
    induction it with
    | nil => exact Nat.le_refl _
    | cons o os ih =>
      refine Nat.add_le_add (ih fun _ => rfl) ?_
      rw [force_eq, force_eq]; exact Vs_mono h its _

/-- The value from a table for the last choices. -/
theorem value_of {H : Nat → Nat} {i1 i2 i : List (List Opt)} {l : List (Nat × Nat)} {n : Nat}
    (hi : i = i1 ++ i2) (hl : tabOK (Vs H i2) l = true) (hn : Nat.ble n (Vs (lk l) i1 0) = true) :
    Nat.ble n (Vs H i 0) = true := by
  rw [hi, Vs_append, Nat.ble_eq]
  exact Nat.le_trans (Nat.ble_eq.mp hn) (Vs_mono (lk_le hl) i1 0)

end Chess.Reg

namespace Chess.Reg

/-! ## Tables for the factors of the value -/

/-- Entry `k` of a table with 128 bits for each entry and `n` entries. -/
noncomputable def tb (T n k : Nat) : Nat :=
  bif Nat.blt k n then Nat.mod (Nat.shiftRight T (Nat.mul 128 k)) 340282366920938463463374607431768211456 else 0

/-- All entries from `a` on, `n` of them, are at most the values of `f`. -/
noncomputable def tbOK (f : Nat → Nat) (T n a : Nat) (l : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => ih &&
    force (tb T n (Nat.add a k)) fun v => bif Nat.beq v 0 then true else Nat.ble v (f (Nat.add a k))) l

theorem tbOK_sound {f : Nat → Nat} {T n a : Nat} : ∀ {l : Nat}, tbOK f T n a l = true → ∀ k, k < l →
    tb T n (a + k) ≤ f (a + k)
  | 0, _, k, h => by omega
  | l + 1, h, k, hk => by
    have e : tbOK f T n a (l + 1) = (tbOK f T n a l && force (tb T n (a + l)) fun v =>
      bif Nat.beq v 0 then true else Nat.ble v (f (a + l))) := rfl
    rw [e, Bool.and_eq_true, force_eq] at h
    by_cases h1 : k = l
    · subst h1
      cases h2 : Nat.beq (tb T n (a + k)) 0 with
      | true => rw [Nat.eq_of_beq_eq_true h2]; exact Nat.zero_le _
      | false => have := h.2; rw [h2] at this; exact Nat.ble_eq.mp this
    · exact tbOK_sound h.1 k (by omega)

theorem tb_le {f : Nat → Nat} {T n : Nat} (h : ∀ k, k < n → tb T n k ≤ f k) (k : Nat) : tb T n k ≤ f k := by
  by_cases h1 : k < n
  · exact h k h1
  · have : Nat.blt k n = false := by
      cases h2 : Nat.blt k n with
      | false => rfl
      | true => exact absurd (Nat.blt_eq.mp h2) h1
    unfold tb; rw [this]; exact Nat.zero_le _

/-- Parts of a table. -/
theorem tb_part {f : Nat → Nat} {T n a l : Nat} (h0 : ∀ k, k < a → tb T n k ≤ f k)
    (h : tbOK f T n a l = true) : ∀ k, k < a + l → tb T n k ≤ f k := by
  intro k hk
  by_cases h1 : k < a
  · exact h0 k h1
  · have := tbOK_sound h (k - a) (by omega)
    rwa [show a + (k - a) = k by omega] at this

noncomputable def Of (U k : Nat) : Nat := Occ U (Nat.mod k 32) (Nat.div k 32)

/-- The sum over the numbers of occupied squares, with a table for the places. -/
noncomputable def Zo (O : Nat → Nat) (dw db lw lb n : Nat) : Nat := sumR 25 fun i =>
  bif Nat.ble i n then Nat.mul (O (Nat.add i (Nat.mul 32 (Nat.sub n i))))
    (Nat.mul (ch i dw) (Nat.mul (ch (Nat.sub i dw) db) (Nat.mul (ch (Nat.sub n i) lw)
      (ch (Nat.sub (Nat.sub n i) lw) lb)))) else 0

theorem sumR_le {f g : Nat → Nat} : ∀ {n : Nat}, (∀ k, k < n → f k ≤ g k) → sumR n f ≤ sumR n g
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    rw [sumR_succ, sumR_succ]
    exact Nat.add_le_add (sumR_le fun k hk => h k (by omega)) (h n (by omega))

theorem Zo_le {U : Nat} {O : Nat → Nat} (h : ∀ k, O k ≤ Of U k) (dw db lw lb n : Nat) :
    Zo O dw db lw lb n ≤ Zz U dw db lw lb n := by
  refine sumR_le fun i hi => ?_
  simp only [Bool.cond_eq_ite]
  split
  · refine Nat.mul_le_mul ?_ (Nat.le_refl _)
    refine Nat.le_trans (h _) (Nat.le_of_eq ?_)
    show Occ U ((i + 32 * (n - i)) % 32) ((i + 32 * (n - i)) / 32) = Occ U i (n - i)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · exact Nat.le_refl _

noncomputable def Zf (O : Nat → Nat) (k : Nat) : Nat :=
  Zo O (Nat.mod k 4) (Nat.mod (Nat.div k 4) 4) (Nat.mod (Nat.div k 16) 4) (Nat.mod (Nat.div k 64) 4) (Nat.div k 256)

/-- Kinds, for needs `q r n t`; the key has the numbers of fixed rooks and knights. -/
noncomputable def ff (q r n t k : Nat) : Nat :=
  fk (Nat.mod k 8) (Nat.mod (Nat.div k 8) 16) q (Nat.sub r (Nat.mod (Nat.div k 128) 4))
    (Nat.sub n (Nat.div k 512)) (Nat.sub t (Nat.mod (Nat.div k 128) 4))

noncomputable def cf (k : Nat) : Nat := ch (Nat.div k 32) (Nat.mod k 32)

/-- The tables: places, new black and white kinds, colours. -/
structure Tbs where
  z : Nat
  nz : Nat
  w : Nat
  b : Nat
  c : Nat

/-- `tmH` with tables. -/
noncomputable def tmT (p : Pm) (t : Tbs) (st : Nat) (D L : Nat × Nat) : Nat :=
  force (Nat.add (Nat.add (Nat.add (dgS st 0) (dgS st 1)) (Nat.add (dgS st 2) (dgS st 3))) (Nat.add D.1 L.1)) fun sw =>
  force (Nat.add (Nat.add (Nat.add (dgS st 6) (dgS st 7)) (Nat.add (dgS st 8) (dgS st 9))) (Nat.add D.2 L.2)) fun sb =>
  bif Nat.ble (dgS st 4) D.1 && Nat.ble (dgS st 10) D.2 && Nat.ble (dgS st 5) L.1 && Nat.ble (dgS st 11) L.2 &&
      Nat.ble sw p.NW && Nat.ble sb p.NB then
    force (Nat.sub p.NW sw) fun x => force (Nat.sub p.NB sb) fun y =>
    force (Nat.sub D.1 (dgS st 4)) fun dw => force (Nat.sub D.2 (dgS st 10)) fun db =>
    force (Nat.sub L.1 (dgS st 5)) fun lw => force (Nat.sub L.2 (dgS st 11)) fun lb =>
    bif Nat.blt dw 4 && Nat.blt db 4 && Nat.blt lw 4 && Nat.blt lb 4 && Nat.blt (dgS st 0) 8 &&
        Nat.blt (dgS st 6) 8 && Nat.blt (Nat.add (dgS st 3) x) 16 && Nat.blt (Nat.add (dgS st 9) y) 16 &&
        Nat.blt x 32 && Nat.blt (dgS st 2) 4 && Nat.blt (dgS st 8) 4 then
      Nat.mul (tb t.z t.nz (Nat.add (Nat.add dw (Nat.mul 4 db)) (Nat.add (Nat.add (Nat.mul 16 lw) (Nat.mul 64 lb))
          (Nat.mul 256 (Nat.add (Nat.add (Nat.add dw db) (Nat.add lw lb)) (Nat.add x y))))))
        (Nat.mul (tb t.c 1024 (Nat.add x (Nat.mul 32 (Nat.add x y))))
          (Nat.mul (tb t.w 4096 (Nat.add (Nat.add (dgS st 0) (Nat.mul 8 (Nat.add (dgS st 3) x)))
              (Nat.add (Nat.mul 128 (dgS st 2)) (Nat.mul 512 (dgS st 1)))))
            (tb t.b 4096 (Nat.add (Nat.add (dgS st 6) (Nat.mul 8 (Nat.add (dgS st 9) y)))
              (Nat.add (Nat.mul 128 (dgS st 8)) (Nat.mul 512 (dgS st 7)))))))
    else 0
  else 0

noncomputable def Ht (p : Pm) (t : Tbs) (st : Nat) : Nat :=
  (p.prs.map fun D => (p.prs.map fun L => tmT p t st D L).sum).sum

theorem sum_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x, x ∈ l → f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (sum_le fun x hx => h x (by simp [hx]))

theorem Ht_le {p : Pm} {t : Tbs} {O : Nat → Nat} (hO : ∀ k, O k ≤ Of p.U k)
    (hz : ∀ k, tb t.z t.nz k ≤ Zf O k) (hw : ∀ k, tb t.w 4096 k ≤ ff p.d.qw p.d.rw p.d.nw p.d.tw k)
    (hb : ∀ k, tb t.b 4096 k ≤ ff p.d.qb p.d.rb p.d.nb p.d.tb k) (hc : ∀ k, tb t.c 1024 k ≤ cf k) (st : Nat) :
    Ht p t st ≤ Hh p st := by
  refine sum_le fun D _ => sum_le fun L _ => ?_
  simp only [tmT, tmH, force_eq, Bool.cond_eq_ite, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  split
  case isFalse => exact Nat.le_refl _
  split
  case isFalse => exact Nat.zero_le _
  rename_i h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩ := h
  generalize p.NW - _ = x at *
  generalize p.NB - _ = y at *
  generalize D.1 - _ = dw at *
  generalize D.2 - _ = db at *
  generalize L.1 - _ = lw at *
  generalize L.2 - _ = lb at *
  have fkey : ∀ o z q r' n' t r n, o < 8 → z < 16 → r < 4 →
      ff q r' n' t (o + 8 * z + (128 * r + 512 * n)) = fk o z q (r' - r) (n' - n) (t - r) := by
    intro o z q r' n' t r n h1 h2 h3
    show fk ((o + 8 * z + (128 * r + 512 * n)) % 8) ((o + 8 * z + (128 * r + 512 * n)) / 8 % 16) q
      (r' - (o + 8 * z + (128 * r + 512 * n)) / 128 % 4) (n' - (o + 8 * z + (128 * r + 512 * n)) / 512)
      (t - (o + 8 * z + (128 * r + 512 * n)) / 128 % 4) = _
    rw [show (o + 8 * z + (128 * r + 512 * n)) % 8 = o by omega,
      show (o + 8 * z + (128 * r + 512 * n)) / 8 % 16 = z by omega,
      show (o + 8 * z + (128 * r + 512 * n)) / 128 % 4 = r by omega,
      show (o + 8 * z + (128 * r + 512 * n)) / 512 = n by omega]
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_))
  · refine Nat.le_trans (hz _) (Nat.le_trans (Nat.le_of_eq ?_) (Zo_le hO dw db lw lb _))
    generalize dw + db + (lw + lb) + (x + y) = n
    show Zo O ((dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) % 4)
      ((dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 4 % 4)
      ((dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 16 % 4)
      ((dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 64 % 4)
      ((dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 256) = _
    rw [show (dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) % 4 = dw by omega,
      show (dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 4 % 4 = db by omega,
      show (dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 16 % 4 = lw by omega,
      show (dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 64 % 4 = lb by omega,
      show (dw + 4 * db + (16 * lw + 64 * lb + 256 * n)) / 256 = n by omega]
  · refine Nat.le_trans (hc _) (Nat.le_of_eq ?_)
    show ch ((x + 32 * (x + y)) / 32) ((x + 32 * (x + y)) % 32) = _
    rw [show (x + 32 * (x + y)) / 32 = x + y by omega, show (x + 32 * (x + y)) % 32 = x by omega]
  · refine Nat.le_trans (hw _) (Nat.le_of_eq ?_)
    exact fkey _ _ _ _ _ _ _ _ a5 a7 a10
  · refine Nat.le_trans (hb _) (Nat.le_of_eq ?_)
    exact fkey _ _ _ _ _ _ _ _ a6 a8 a11

theorem tabOK_mono {V V' : Nat → Nat} (h : ∀ s, V s ≤ V' s) : ∀ {l : List (Nat × Nat)}, tabOK V l = true →
    tabOK V' l = true
  | [], _ => rfl
  | p :: l, hl => by
    have e : ∀ V, tabOK V (p :: l) = (Nat.ble p.2 (V p.1) && tabOK V l) := fun _ => rfl
    rw [e, Bool.and_eq_true] at hl
    rw [e, tabOK_mono h hl.2, Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp hl.1) (h _))]; rfl

end Chess.Reg
