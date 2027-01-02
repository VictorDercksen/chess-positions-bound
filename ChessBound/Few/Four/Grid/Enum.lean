import ChessBound.Few.Four.Grid.Run
import ChessBound.Few.Four.Layout

/-! The rows of all pairs of men list every four-man position with given rights once. -/
namespace Chess.Few.Four.Grid
open SplitCount

variable {r : Castling} {D E : List Man} {w b : Sq} {t : Color}

def ten : Mat := [(.white,.pawn),(.white,.knight),(.white,.bishop),(.white,.rook),(.white,.queen),
  (.black,.pawn),(.black,.knight),(.black,.bishop),(.black,.rook),(.black,.queen)]

def rankK (q : Color × Kind) : Nat := keyOf ⟨q.1,q.2,0⟩

/-- All unordered pairs of kinds. -/
def mats : List Mat := ten.flatMap fun a => (ten.filter fun b => Nat.ble (rankK a) (rankK b)).map fun b => [a,b]

theorem mats_nodup : mats.Nodup := by decide +kernel

theorem mats_two : ∀ M ∈ mats, M.length = 2 := by decide +kernel

theorem mats_solid : ∀ M ∈ mats, solid M = true := by decide +kernel

theorem mem_mats : ∀ c ∈ [Color.white,.black], ∀ k ∈ [Kind.pawn,.knight,.bishop,.rook,.queen],
    ∀ d ∈ [Color.white,.black], ∀ l ∈ [Kind.pawn,.knight,.bishop,.rook,.queen],
    rankK (c,k) ≤ rankK (d,l) → [(c,k),(d,l)] ∈ mats := by decide +kernel

theorem key_eq (m : Man) : keyOf m = rankK (m.c,m.k) + m.s := by
  obtain ⟨c,k,s⟩ := m
  change 64 * _ + s = 64 * _ + 0 + s
  rfl

theorem rank_mod (q : Color × Kind) : rankK q % 64 = 0 := by
  obtain ⟨c,k⟩ := q
  cases c <;> cases k <;> rfl

/-- Two distinct men with their kings, as a board built cell by cell. -/
theorem lay (c : Color) {x y s d : Sq} {p q : Piece} (sd : s ≠ d) (xy : x ≠ y) :
    setSq (setSq (bare c x y).board s (some p)) d (some q) =
      brd [⟨p.color,p.kind,s.val⟩,⟨q.color,q.kind,d.val⟩] (at' (isW c) x y) (at' (!isW c) x y) := by
  funext i
  have e1 : (s.val == i.val) = decide (i = s) := by
    by_cases h : i = s
    · simp [h]
    · simp [h,show ¬ s.val = i.val from fun e => h (Fin.ext e.symm)]
  have e2 : (d.val == i.val) = decide (i = d) := by
    by_cases h : i = d
    · simp [h]
    · simp [h,show ¬ d.val = i.val from fun e => h (Fin.ext e.symm)]
  unfold setSq brd
  simp only [List.find?_cons,e1,e2,List.find?_nil]
  by_cases h2 : i = d
  · subst h2
    simp [sd.symm,Man.p]
  · by_cases h1 : i = s
    · subst h1
      simp [sd,Man.p]
    · simp only [h1,h2,ite_false,decide_false]
      cases c
      · rfl
      · change (if i = x then _ else if i = y then _ else none) = if i = y then _ else if i = x then _ else none
        by_cases a : i = x
        · rw [ite_eq_left a,ite_eq_right (fun e => xy (a.symm.trans e)),ite_eq_left a]
        · rw [ite_eq_right a,ite_eq_right a]; rfl

theorem okRow_pair (h : okRow r D = true) : ∃ m n, D = [m,n] ∧ keyOf m < keyOf n ∧ m.s ≠ n.s := by
  unfold okRow at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  have h := h.1.1
  match D, h with
  | [m,n], h =>
    rw [Bool.and_eq_true] at h
    refine ⟨m,n,rfl,Nat.le_of_ble_eq_true h.1,?_⟩
    intro e
    have := h.2
    rw [e] at this
    simp at this

theorem ok_wf {M : Mat} {p : Nat} (hM : solid M = true) (h : okRow r (place M p) = true) : WF (place M p) := by
  obtain ⟨m,n,e,_,d⟩ := okRow_pair h
  refine ⟨place_lt,?_,?_⟩
  · rw [e]; simpa [sqs] using d
  · intro a ha
    have : (a.c,a.k) ∈ M := by
      rw [← place_kinds (M := M) (p := p)]
      exact List.mem_map.mpr ⟨a,ha,rfl⟩
    simpa using List.all_eq_true.mp hM _ this

/-- A position with these men has exactly four men. -/
theorem count_four {m n : Man} (h : WF [m,n]) (f : Fit [m,n] w b) : men (brd [m,n] w b) = 4 := by
  have ne : m.s ≠ n.s := by have := h.nd; simpa [sqs] using this
  have go (m n : Man) (h : WF [m,n]) (f : Fit [m,n] w b) (lt : m.s < n.s) : men (brd [m,n] w b) = 4 := by
    have lm := h.lt m (by simp)
    have ln := h.lt n (by simp)
    let l : Layout := ⟨.white,no,w,b,⟨m.s,lm⟩,⟨n.s,ln⟩,m.p,n.p⟩
    have fits : l.Fits := ⟨lt,f.wb,fun e => f.fw m (by simp) (congrArg Fin.val e),
      fun e => f.fb m (by simp) (congrArg Fin.val e),fun e => f.fw n (by simp) (congrArg Fin.val e),
      fun e => f.fb n (by simp) (congrArg Fin.val e),h.nk m (by simp),h.nk n (by simp)⟩
    have e := lay .white (x := w) (y := b) (p := m.p) (q := n.p) (Fin.ne_of_lt fits.order) f.wb
    have c := fits.count
    change men (setSq (setSq (bare .white w b).board ⟨m.s,lm⟩ (some m.p)) ⟨n.s,ln⟩ (some n.p)) = 4 at c
    rw [e] at c
    exact c
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact go m n h f lt
  · have p : [m,n].Perm [n,m] := .swap ..
    rw [brd_perm h (h.perm p) p]
    exact go n m (h.perm p) (f.perm p) lt

/-- Equal boards have the same men. -/
theorem mem_of_brd {w' b' : Sq} (h : WF D) (h' : WF E) (e : brd D w b = brd E w' b') {m : Man}
    (hm : m ∈ D) : m ∈ E := by
  have a := brd_man (w := w) (b := b) h hm (i := ⟨m.s,h.lt m hm⟩) rfl
  rw [e] at a
  have nk := h.nk m hm
  rcases brd_some h' a with ⟨n,hn,s,p⟩|⟨_,p⟩|⟨_,p⟩
  · have : n = m := by
      obtain ⟨c,k,z⟩ := n
      obtain ⟨c',k',z'⟩ := m
      cases p
      cases s
      rfl
    exact this ▸ hn
  · exact (nk (congrArg Piece.kind p)).elim
  · exact (nk (congrArg Piece.kind p)).elim

theorem pair_eq {m n m' n' : Man} (a : keyOf m < keyOf n) (b : keyOf m' < keyOf n')
    (h1 : m ∈ [m',n']) (h2 : n ∈ [m',n']) : [m,n] = [m',n'] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h1 h2
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
  · omega
  · rfl
  · omega
  · omega

theorem index_place {M : Mat} (h : M.length = 2) {p : Nat} (hp : p < 4096) : index (place M p) = p := by
  match M, h with
  | [a,b], _ =>
    change p % 64 + 64 * (p / 64 % 64 + 64 * 0) = p
    omega

abbrev Key := Mat × Nat × Color × Nat

def at2 (r : Castling) (k : Key) : Position :=
  ⟨brd (place k.1 k.2.1) (Fin.ofNat 64 k.2.2.2) (Fin.ofNat 64 (k.2.2.2/64)),k.2.2.1,r,none⟩

open Classical in
noncomputable def cells (r : Castling) (M : Mat) (p : Nat) (t : Color) : List Key :=
  ((List.range 4096).filter fun i => decide (Real r (place M p) t (Fin.ofNat 64 i) (Fin.ofNat 64 (i/64)))).map
    fun i => (M,p,t,i)

noncomputable def keys (r : Castling) : List Key :=
  mats.flatMap fun M => (rowsOf r M).flatMap fun p => cells r M p .white ++ cells r M p .black

theorem mem_cells {M : Mat} {p : Nat} {t : Color} {k : Key} : k ∈ cells r M p t ↔
    k.1 = M ∧ k.2.1 = p ∧ k.2.2.1 = t ∧ k.2.2.2 < 4096 ∧
      Real r (place M p) t (Fin.ofNat 64 k.2.2.2) (Fin.ofNat 64 (k.2.2.2/64)) := by
  obtain ⟨M',p',t',i⟩ := k
  unfold cells
  simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨j,⟨a,b⟩,rfl,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl,a,b⟩
  · rintro ⟨rfl,rfl,rfl,a,b⟩; exact ⟨i,⟨a,b⟩,rfl,rfl,rfl,rfl⟩

theorem mem_keys {k : Key} : k ∈ keys r ↔ k.1 ∈ mats ∧ k.2.1 ∈ rowsOf r k.1 ∧ k.2.2.2 < 4096 ∧
    Real r (place k.1 k.2.1) k.2.2.1 (Fin.ofNat 64 k.2.2.2) (Fin.ofNat 64 (k.2.2.2/64)) := by
  unfold keys
  simp only [List.mem_flatMap,List.mem_append,mem_cells]
  constructor
  · rintro ⟨M,hM,p,hp,⟨rfl,rfl,e,a,b⟩|⟨rfl,rfl,e,a,b⟩⟩ <;> exact ⟨hM,hp,a,e.symm ▸ b⟩
  · rintro ⟨hM,hp,a,b⟩
    refine ⟨_,hM,_,hp,?_⟩
    cases e : k.2.2.1
    · exact .inl ⟨rfl,rfl,rfl,a,e ▸ b⟩
    · exact .inr ⟨rfl,rfl,rfl,a,e ▸ b⟩

theorem nodup_flat {α β γ : Type} {l : List α} {f : α → List β} (g : β → γ) (q : α → γ)
    (inj : ∀ a ∈ l, ∀ b ∈ l, q a = q b → a = b) (nd : l.Nodup)
    (each : ∀ a ∈ l, (f a).Nodup) (tag : ∀ a ∈ l, ∀ x ∈ f a, g x = q a) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.flatMap_cons]
    have nd := List.nodup_cons.mp nd
    refine List.nodup_append.mpr ⟨each a (by simp),ih (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))
      nd.2 (fun x hx => each x (by simp [hx])) (fun x hx => tag x (by simp [hx])),?_⟩
    intro x hx y hy e
    subst e
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    have := inj a (by simp) b (by simp [hb]) ((tag a (by simp) x hx).symm.trans (tag b (by simp [hb]) x hy))
    exact nd.1 (this ▸ hb)

theorem keys_nodup : (keys r).Nodup := by
  refine nodup_flat (fun k => k.1) id (fun _ _ _ _ e => e) mats_nodup ?_ ?_
  · intro M _
    refine nodup_flat (fun k => k.2.1) id (fun _ _ _ _ e => e) (List.nodup_range.filter _) ?_ ?_
    · intro p _
      have one (t : Color) : (cells r M p t).Nodup := by
        unfold cells
        refine List.Pairwise.map _ (fun a b h e => h (by cases e; rfl)) (List.nodup_range.filter _)
      refine List.nodup_append.mpr ⟨one _,one _,?_⟩
      intro x hx y hy e
      subst e
      have a := (mem_cells.mp hx).2.2.1
      have b := (mem_cells.mp hy).2.2.1
      rw [a] at b; cases b
    · intro p _ x hx
      rcases List.mem_append.mp hx with h|h <;> exact (mem_cells.mp h).2.1
  · intro M _ x hx
    obtain ⟨p,_,hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp hx with h|h <;> exact (mem_cells.mp h).1

theorem cells_length {M : Mat} {p : Nat} {t : Color} : (cells r M p t).length = size r (place M p) t := by
  unfold cells size
  rw [List.length_map,List.countP_eq_length_filter]

theorem keys_length {n : Mat → Nat} (h : ∀ M ∈ mats, ((rowsOf r M).map (turns r M)).sum = n M) :
    (keys r).length = (mats.map n).sum := by
  unfold keys
  rw [List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro M hM
  rw [← h M hM,List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro p _
  rw [List.length_append,cells_length,cells_length]
  rfl

theorem rowsOf_mem {M : Mat} {p : Nat} (h : p ∈ rowsOf r M) : p < 4096 ∧ okRow r (place M p) = true := by
  unfold rowsOf at h
  have := List.mem_filter.mp h
  exact ⟨List.mem_range.mp this.1,this.2⟩

theorem code_eq {i j : Nat} (hi : i < 4096) (hj : j < 4096) (a : Fin.ofNat 64 i = Fin.ofNat 64 j)
    (b : Fin.ofNat 64 (i/64) = Fin.ofNat 64 (j/64)) : i = j := by
  have a : i % 64 = j % 64 := congrArg Fin.val a
  have b : i/64 % 64 = j/64 % 64 := congrArg Fin.val b
  omega

theorem at2_inj {k l : Key} (hk : k ∈ keys r) (hl : l ∈ keys r) (e : at2 r k = at2 r l) : k = l := by
  obtain ⟨M,p,t,i⟩ := k
  obtain ⟨N,q,u,j⟩ := l
  obtain ⟨hM,hp,hi,f,_⟩ := mem_keys.mp hk
  obtain ⟨hN,hq,hj,g,_⟩ := mem_keys.mp hl
  simp only at hM hp hi f hN hq hj g
  obtain ⟨lp,op⟩ := rowsOf_mem hp
  obtain ⟨lq,oq⟩ := rowsOf_mem hq
  have wp := ok_wf (mats_solid M hM) op
  have wq := ok_wf (mats_solid N hN) oq
  have tu : t = u := congrArg Position.turn e
  have bd : brd (place M p) (Fin.ofNat 64 i) (Fin.ofNat 64 (i/64)) =
      brd (place N q) (Fin.ofNat 64 j) (Fin.ofNat 64 (j/64)) := congrArg Position.board e
  obtain ⟨m,n,em,km,_⟩ := okRow_pair op
  obtain ⟨m',n',en,kn,_⟩ := okRow_pair oq
  have D : place M p = place N q := by
    have h1 := mem_of_brd wp wq bd (m := m) (by rw [em]; simp)
    have h2 := mem_of_brd wp wq bd (m := n) (by rw [em]; simp)
    rw [en] at h1 h2
    rw [em,en]
    exact pair_eq km kn h1 h2
  have MN : M = N := by
    have := congrArg kinds D
    rwa [place_kinds,place_kinds] at this
  have pq : p = q := by
    have := congrArg index D
    rwa [index_place (mats_two M hM) lp,index_place (mats_two N hN) lq] at this
  have w1 : Fin.ofNat 64 i = Fin.ofNat 64 j := by
    have := f.white
    rw [bd] at this
    exact g.kings wq this
  have b1 : Fin.ofNat 64 (i/64) = Fin.ofNat 64 (j/64) := by
    have := f.black
    rw [bd] at this
    exact g.kings wq this
  rw [MN,pq,tu,code_eq hi hj w1 b1]

theorem opp_case (c : Color) : isW c.opp = !isW c := by cases c <;> rfl

theorem homes_ok (h : WF D) (hr : Reachable ⟨brd D w b,t,r,none⟩) : homes r D = true := by
  have inv := (reachable_inv hr).castling
  have rook (c : Color) (s : Sq) (e : brd D w b s = some ⟨c,.rook⟩) :
      (D.any fun m => same m.c c && m.k == .rook && Nat.beq m.s s.val) = true := by
    rcases brd_some h e with ⟨m,hm,hs,hp⟩|⟨_,hp⟩|⟨_,hp⟩
    · refine List.any_eq_true.mpr ⟨m,hm,?_⟩
      have a : m.c = c := congrArg Piece.color hp
      have b : m.k = .rook := congrArg Piece.kind hp
      rw [a,b,hs,same_iff.mpr rfl]
      simp
    · cases hp
    · cases hp
  unfold homes
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · cases e : r.wk
    · exact .inl rfl
    · exact .inr (rook .white 7 (inv.wk e).2)
  · cases e : r.wq
    · exact .inl rfl
    · exact .inr (rook .white 0 (inv.wq e).2)
  · cases e : r.bk
    · exact .inl rfl
    · exact .inr (rook .black 63 (inv.bk e).2)
  · cases e : r.bq
    · exact .inl rfl
    · exact .inr (rook .black 56 (inv.bq e).2)

theorem pawns_ok (h : WF D) (hr : Reachable ⟨brd D w b,t,r,none⟩) :
    (D.all fun m => !(m.k == .pawn) || (Nat.ble 8 m.s && Nat.ble m.s 55)) = true := by
  rw [List.all_eq_true]
  intro m hm
  by_cases e : m.k = .pawn
  · have lt := h.lt m hm
    have a := brd_man (w := w) (b := b) h hm (i := ⟨m.s,lt⟩) rfl
    have q := (reachable_inv hr).board.pawnRanks ⟨m.s,lt⟩ m.c (by
      change brd D w b _ = _; rw [a]; unfold Man.p; rw [e])
    have q : 1 ≤ m.s / 8 ∧ m.s / 8 ≤ 6 := q
    have a : Nat.ble 8 m.s = true := Nat.ble_eq_true_of_le (by omega)
    have b : Nat.ble m.s 55 = true := Nat.ble_eq_true_of_le (by omega)
    rw [a,b]; simp
  · simp [e]

theorem key_ne {m n : Man} (hm : m.s < 64) (hn : n.s < 64) (e : m.s ≠ n.s) : keyOf m ≠ keyOf n := by
  rw [key_eq,key_eq]
  have a := rank_mod (m.c,m.k)
  have b := rank_mod (n.c,n.k)
  omega

theorem all_kinds {k : Kind} (h : k ≠ .king) : k ∈ [Kind.pawn,.knight,.bishop,.rook,.queen] := by
  cases k <;> first | exact (h rfl).elim | decide

theorem all_colors (c : Color) : c ∈ [Color.white,.black] := by cases c <;> decide

/-- Two men in order give one of the listed keys. -/
theorem found {m n : Man} (h : WF [m,n]) (f : Fit [m,n] w b) (lt : keyOf m < keyOf n)
    (hr : Reachable ⟨brd [m,n] w b,t,r,none⟩) : ∃ k ∈ keys r, at2 r k = ⟨brd [m,n] w b,t,r,none⟩ := by
  have pl : place (kinds [m,n]) (index [m,n]) = [m,n] := place_index h.lt
  have lm := h.lt m (by simp)
  have ln := h.lt n (by simp)
  have ix : index [m,n] < 4096 := by
    change m.s + 64 * (n.s + 64 * 0) < 4096
    omega
  have hM : kinds [m,n] ∈ mats := by
    refine mem_mats m.c (all_colors _) m.k (all_kinds (h.nk m (by simp))) n.c (all_colors _) n.k
      (all_kinds (h.nk n (by simp))) ?_
    rw [key_eq,key_eq] at lt
    have a := rank_mod (m.c,m.k)
    have b := rank_mod (n.c,n.k)
    omega
  have hp : index [m,n] ∈ rowsOf r (kinds [m,n]) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ix,?_⟩
    rw [pl]
    unfold okRow
    rw [pawns_ok h hr,homes_ok h hr]
    have ne : m.s ≠ n.s := by have := h.nd; simpa [sqs] using this
    have l : Nat.ble (Nat.add (keyOf m) 1) (keyOf n) = true := Nat.ble_eq_true_of_le lt
    change ((Nat.ble (Nat.add (keyOf m) 1) (keyOf n) && !Nat.beq m.s n.s) && true && true) = true
    rw [l,show Nat.beq m.s n.s = false from Bool.eq_false_iff.mpr fun e => ne (Nat.eq_of_beq_eq_true e)]
    rfl
  have e1 : Fin.ofNat 64 (64*b.val+w.val) = w := Fin.ext (by change (64*b.val+w.val) % 64 = _; omega)
  have e2 : Fin.ofNat 64 ((64*b.val+w.val)/64) = b := Fin.ext (by change (64*b.val+w.val)/64 % 64 = _; omega)
  refine ⟨(kinds [m,n],index [m,n],t,64*b.val+w.val),mem_keys.mpr ⟨hM,hp,by simp only; omega,?_⟩,?_⟩
  · simp only [pl,e1,e2]; exact ⟨f,hr⟩
  · unfold at2; simp only [pl,e1,e2]

theorem complete {u : Position} (hr : Reachable u) (h : Remaining u) (e : u.castling = r) :
    ∃ k ∈ keys r, at2 r k = u := by
  obtain ⟨l,hf,rfl⟩ := Layout.recover hr h
  obtain ⟨t,r',x,y,s,d,p,q⟩ := l
  have e : r' = r := e
  subst e
  have ne := Fin.ne_of_lt hf.order
  have bd := lay t (x := x) (y := y) (p := p) (q := q) ne hf.xy
  generalize hw : at' (isW t) x y = w at bd
  generalize hb : at' (!isW t) x y = b at bd
  have same : Layout.pos ⟨t,r',x,y,s,d,p,q⟩ =
      ⟨brd [⟨p.color,p.kind,s.val⟩,⟨q.color,q.kind,d.val⟩] w b,t,r',none⟩ := by
    unfold Layout.pos; rw [← bd]
  rw [same] at hr ⊢
  have wf : WF [⟨p.color,p.kind,s.val⟩,⟨q.color,q.kind,d.val⟩] := by
    refine ⟨?_,?_,?_⟩
    · intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl
      · exact s.isLt
      · exact d.isLt
    · simpa [sqs] using fun e => ne (Fin.ext e)
    · intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl
      · exact hf.first
      · exact hf.second
  have off (z : Sq) (a : s ≠ z) (c : d ≠ z) : ∀ m ∈ [(⟨p.color,p.kind,s.val⟩ : Man),⟨q.color,q.kind,d.val⟩],
      m.s ≠ z.val := by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact fun e => a (Fin.ext e)
    · exact fun e => c (Fin.ext e)
  have fit : Fit [⟨p.color,p.kind,s.val⟩,⟨q.color,q.kind,d.val⟩] w b := by
    have pts : (∀ m ∈ [(⟨p.color,p.kind,s.val⟩ : Man),⟨q.color,q.kind,d.val⟩], m.s ≠ w.val) ∧
        (∀ m ∈ [(⟨p.color,p.kind,s.val⟩ : Man),⟨q.color,q.kind,d.val⟩], m.s ≠ b.val) ∧ w ≠ b := by
      subst hw; subst hb
      cases t
      · exact ⟨off x hf.sx hf.dx,off y hf.sy hf.dy,hf.xy⟩
      · exact ⟨off y hf.sy hf.dy,off x hf.sx hf.dx,hf.xy.symm⟩
    refine ⟨?_,pts.1,pts.2.1⟩
    have kw : brd [⟨p.color,p.kind,s.val⟩,⟨q.color,q.kind,d.val⟩] w b w = some ⟨.white,.king⟩ := by
      rw [brd_off pts.1,ite_eq_left rfl]
    have kb : brd [⟨p.color,p.kind,s.val⟩,⟨q.color,q.kind,d.val⟩] w b b = some ⟨.black,.king⟩ := by
      rw [brd_off pts.2.1,ite_eq_right pts.2.2.symm,ite_eq_left rfl]
    have safe := (reachable_inv hr).safe
    cases t
    · exact Three.separate safe kb kw
    · have a := Three.separate safe kw kb
      simp [far] at a ⊢
      omega
  rcases Nat.lt_or_gt_of_ne (key_ne (m := ⟨p.color,p.kind,s.val⟩) (n := ⟨q.color,q.kind,d.val⟩) s.isLt d.isLt
    (fun e => ne (Fin.ext e))) with lt|lt
  · exact found wf fit lt hr
  · have pm := List.Perm.swap (⟨q.color,q.kind,d.val⟩ : Man) ⟨p.color,p.kind,s.val⟩ []
    rw [brd_perm wf (wf.perm pm) pm] at hr ⊢
    exact found (wf.perm pm) (fit.perm pm) lt hr

/-- The sums over all rows count the positions with these rights and no target. -/
theorem exact {n : Mat → Nat} (h : ∀ M ∈ mats, ((rowsOf r M).map (turns r M)).sum = n M) :
    Exact (fun p => Reachable p ∧ Remaining p ∧ p.castling = r) (mats.map n).sum := by
  refine enumerate (l := keys r) (keys_length h) keys_nodup (fun k => ⟨at2 r k.1,?_⟩) ?_ ?_
  · obtain ⟨hM,hp,_,f,hr⟩ := mem_keys.mp k.2
    have ok := (rowsOf_mem hp).2
    have wf := ok_wf (mats_solid _ hM) ok
    obtain ⟨m,n,e,_,_⟩ := okRow_pair ok
    refine ⟨hr,⟨?_,rfl⟩,rfl⟩
    unfold at2
    simp only
    rw [e] at wf f ⊢
    exact count_four wf f
  · intro k l e
    exact Subtype.ext (at2_inj k.2 l.2 (congrArg Subtype.val e))
  · rintro ⟨u,hr,hu,e⟩
    obtain ⟨k,hk,e⟩ := complete hr hu e
    exact ⟨⟨k,hk⟩,Subtype.ext e⟩

theorem no_rows {M : Mat} (h : rowsOf r M = []) : ((rowsOf r M).map (turns r M)).sum = 0 := by
  rw [h,List.map_nil,List.sum_nil]

/-- The same count from a list of all pairs of kinds with their totals. -/
theorem exact_table {T : List (Mat × Nat)} {m : Nat} (e : T.map (·.1) = mats) (s : (T.map (·.2)).sum = m)
    (h : ∀ q ∈ T, ((rowsOf r q.1).map (turns r q.1)).sum = q.2) :
    Exact (fun p => Reachable p ∧ Remaining p ∧ p.castling = r) m := by
  have a := exact (r := r) (n := fun M => ((rowsOf r M).map (turns r M)).sum) (fun M _ => Eq.refl ((rowsOf r M).map (turns r M)).sum)
  have b : (mats.map fun M => ((rowsOf r M).map (turns r M)).sum) = T.map (·.2) := by
    rw [← e,List.map_map]
    apply List.map_congr_left
    intro q hq
    rw [Function.comp_apply]
    exact h q hq
  rw [b,s] at a
  exact a

end Chess.Few.Four.Grid
