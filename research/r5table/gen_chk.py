# writes ChessBound/R5TablePD.lean, R5TableC<m>.lean, R5TableChk.lean
import collections
exec(open('stat.py').read().split('# P2')[0])
WT='/home/claude/wt-r5t/ChessBound/'
nz={}
for v in range(225):
    for w,i,s in ent(v):
        for F in range(16):
            for E in range(9):
                if cm[F,i][E]: nz.setdefault((v,E),set()).add((s,F))
def cost(m,v): return sum(1 for E in range(9) for (s,F) in nz.get((v,E),()) if 0<=s+m-F<=31)
vsl=lambda p:[v for v in range(225) if sz[v]==p]
print([len(vsl(p)) for p in range(17)])
hdr='''set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false
'''
LIM=7000   # products per theorem
tot=0
prev='R5TablePD'
tl=[]
for m in range(31):
    ps=[(p,k) for p in range(min(16,30-m)+1) for k in range(5) if vsl(p)[5*k:5*k+5]]
    gs=[];c=1e9
    for (p,k) in ps:
        w=sum(cost(m,v) for v in vsl(p)[5*k:5*k+5])
        if c+w>LIM: gs.append([]);c=0
        gs[-1].append((p,k));c+=w
    tot+=len(gs)
    o='import ChessBound.%s\n/-! Check of the constants for %d officers without a class at `D`\'s king (generated). -/\n\nnamespace Chess.R5.T\n\n%s\n'%(prev,m,hdr)
    o+='mkX %d\n'%m
    xs=['[0,1,2,3,4,5]','[6,7,8,9,10,11]','[12,13,14,15,16]']
    for i,x in enumerate(xs): o+='theorem x%d_%d : %s.all (chkX PDt XL%d %d) = true := by decide +kernel\n'%(m,i,x,m,m)
    o+='\ntheorem X%d_ok : XOk XL%d %d := X_all (by decide) x%d_0 x%d_1 x%d_2\n\n'%(m,m,m,m,m,m)
    for i,g in enumerate(gs): o+='theorem c%d_%d : chkG XL%d %d %s = true := by decide +kernel\n'%(m,i,m,m,str(g).replace(' ',''))
    al=' ++ ('.join(str(g).replace(' ','') for g in gs)+')'*(len(gs)-1)
    pr='c%d_%d'%(m,len(gs)-1)
    for i in range(len(gs)-2,-1,-1): pr='chkG_app c%d_%d (%s)'%(m,i,pr)
    o+='\ntheorem row%d : ∀ v < 225, %d + sz v ≤ 30 → chkV XL%d %d (sz v) v = true :=\n  chkG_ok (qs := %s) (%s) (by decide +kernel)\n\nend Chess.R5.T\n'%(m,m,m,m,al,pr)
    open(WT+'R5TableC%d.lean'%m,'w').write(o); prev='R5TableC%d'%m
    tl.append(len(gs))
print('theorems',tot,tl)
# PD
parts=['[0,1,2,3,4,5]','[6,7]','[8]','[9]','[10]','[11]','[12]','[13]','[14]','[15,16]']
for q in range(8):
    o='import ChessBound.%s\n/-! # The table `PDt` meets its specification (generated list of kernel checks) -/\n\nnamespace Chess.R5.T\n\n%s\n'%('R5TableGen' if q==0 else 'R5TablePD%d'%(q-1),hdr)
    if q==0: o+='theorem pd0 : chkPD0 PDt = true := by decide +kernel\n'
    for F in range(2*q,2*q+2):
        for j,a in enumerate(parts): o+='theorem pd%d_%d : %s.all (chkPD PDt %d) = true := by decide +kernel\n'%(F,j,a,F)
    open(WT+'R5TablePD%d.lean'%q,'w').write(o+'\nend Chess.R5.T\n')
o='''import ChessBound.R5TablePD7
/-! # The table `PDt` meets its specification, groups of checks -/

namespace Chess.R5.T
open Count

%s'''%hdr
o+='''
theorem pd_all {F : Nat} (h0 : [0,1,2,3,4,5].all (chkPD PDt F) = true) (h1 : [6,7].all (chkPD PDt F) = true)
    (h2 : [8].all (chkPD PDt F) = true) (h3 : [9].all (chkPD PDt F) = true) (h4 : [10].all (chkPD PDt F) = true)
    (h5 : [11].all (chkPD PDt F) = true) (h6 : [12].all (chkPD PDt F) = true) (h7 : [13].all (chkPD PDt F) = true)
    (h8 : [14].all (chkPD PDt F) = true) (h9 : [15,16].all (chkPD PDt F) = true) :
    ∀ u < 17, chkPD PDt F u = true := by
  intro u hu
  have h : (List.range 17).all (chkPD PDt F) = true := by
    rw [show List.range 17 = [0,1,2,3,4,5] ++ ([6,7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ [15,16])))))))) by decide]
    simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; rfl
  exact List.all_eq_true.1 h u (List.mem_range.2 hu)

theorem PDt_ok : PDok PDt := PDok_of pd0 fun F hF => by
  match F, hF with
'''
for F in range(16): o+='  | %d, _ => exact pd_all pd%d_0 pd%d_1 pd%d_2 pd%d_3 pd%d_4 pd%d_5 pd%d_6 pd%d_7 pd%d_8 pd%d_9\n'%(F,F,F,F,F,F,F,F,F,F,F)
o+='  | n + 16, h => exact absurd h (by omega)\n'
o+='''
theorem wdP_len' : wdP.length = 16 := by decide +kernel
theorem PDt_len : PDt.length ≤ 32 := Nat.le_of_ble_eq_true (by decide +kernel)

theorem X_all {X : List (List Nat)} {m : Nat} (hm : m ≤ 30) (h0 : [0,1,2,3,4,5].all (chkX PDt X m) = true)
    (h1 : [6,7,8,9,10,11].all (chkX PDt X m) = true) (h2 : [12,13,14,15,16].all (chkX PDt X m) = true) : XOk X m := by
  apply XOk_of PDt_ok PDt_len wdP_len' hm
  intro s hs
  have h : (List.range 17).all (chkX PDt X m) = true := by
    rw [show List.range 17 = [0,1,2,3,4,5] ++ ([6,7,8,9,10,11] ++ [12,13,14,15,16]) by decide, List.all_append,
      List.all_append, h0, h1, h2]; rfl
  exact List.all_eq_true.1 h s (List.mem_range.2 hs)

/-! ## Groups of vectors -/

/-- Five vectors with `q.1` classes. -/
def vch (q : Nat × Nat) : List Nat := ((vsl q.1).drop (5 * q.2)).take 5

noncomputable def chkG (X : List (List Nat)) (m : Nat) (qs : List (Nat × Nat)) : Bool := qs.all fun q => (vch q).all (chkV X m q.1)

theorem chkG_app {X : List (List Nat)} {m : Nat} {q r : List (Nat × Nat)} (h : chkG X m q = true) (h' : chkG X m r = true) : chkG X m (q ++ r) = true := by
  unfold chkG at *; rw [List.all_append, h, h']; rfl

/-- Every vector occurs. -/
def cover (m : Nat) (qs : List (Nat × Nat)) : Bool :=
  (List.range 225).all fun v => !(Nat.ble (m + sz v) 30) || qs.any fun q => Nat.beq q.1 (sz v) && (vch q).any (Nat.beq v)

theorem chkG_ok {X : List (List Nat)} {m : Nat} {qs : List (Nat × Nat)} (h : chkG X m qs = true) (hc : cover m qs = true) :
    ∀ v < 225, m + sz v ≤ 30 → chkV X m (sz v) v = true := by
  intro v hv hm
  have h1 := List.all_eq_true.1 hc v (List.mem_range.2 hv)
  rw [Nat.ble_eq_true_of_le hm] at h1
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff] at h1
  obtain ⟨q, hq, e1, w, hw, rfl⟩ := h1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h q hq) v hw
  rwa [e1] at h2

end Chess.R5.T
'''
open(WT+'R5TablePD.lean','w').write(o)
