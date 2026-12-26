# mklean.py n a b cap pc OUT : Lean file with the full comparison  Nbar(v',v) * den <= c * num  for one tuple, all 50625 class vectors, grouped by p = |v'|
import sys,subprocess
from math import comb
from collections import defaultdict
n,a,b,cap,pc=map(int,sys.argv[1:6]); BITS=224; B=1<<BITS
c=next(int(l.split()[4]) for l in open('tabA.txt') if l.split()[:4]==[str(x) for x in (n,a,b,cap)])
sz=[v//45+v//9%5+v%9 for v in range(225)]; cl=[(v//45+v//9%5,v%9) for v in range(225)]
lamD=[4**l*8**h*3**(8-l)*7**(8-h) for l,h in cl]; lamM=[32**l*64**h*29**(8-l)*61**(8-h) for l,h in cl]; L=c*3**8*7**8*29**8*61**8*(7 if pc else 1); 
QM=defaultdict(int);QD=defaultdict(int)
for l in subprocess.run(['./dumpq',str(n)],capture_output=True,text=True).stdout.splitlines():
    s=l.split(); k,x,y,e=map(int,s[1:5])
    if s[0]=='D': QD[k,x,y,e]=int(s[5])
    elif s[0]=='M%d'%pc: QM[k,x,y,e]=int(s[5])
rows=defaultdict(list)
for v in range(225): rows[sz[v]].append(v)
es=[(e,min(8-a,cap-e)) for e in range(min(8-b,cap)+1)]
out=['set_option maxRecDepth 1000000','set_option exponentiation.threshold 100000000','''def dot : List Nat → List Nat → Nat → Nat := fun l => List.rec (fun _ s => s) (fun h _ f m s => List.rec s (fun x t _ => f t (Nat.add s (Nat.mul x h))) m) l
def allb : List (List Nat) → (List Nat → Bool) → Bool := fun l p => List.rec true (fun h _ r => and (p h) r) l
def cmp (x L o : Nat) : Bool := and (Nat.blt L (2^223)) (Nat.beq (Nat.land (Nat.add x (Nat.mul (Nat.sub (Nat.sub (2^223) 1) L) o)) (Nat.shiftLeft o 223)) 0)''']
np=0;by=0;mx=0;dat=[]
for p in range(0,min(n,16)+1):
    R=rows[p]; Ds=[];Ms=[[] for _ in R]
    for k in range(max(0,n-15),min(15,n)+1):
        for s in range(0,min(p,k)+1):
            for e,E in es:
                M=[QM.get((k,v,s,E),0)*lamM[v]*(8 if pc else 1) for v in R]
                if not any(M): continue
                D=sum(sum(comb(n-p-sz[v],k-s-r)*QD.get((n-k,v,r,e),0) for r in range(sz[v]+1) if k-s-r>=0)*lamD[v]<<(BITS*v) for v in range(225) if n-p-sz[v]>=0)
                if D:
                    Ds.append(D)
                    for z,m in zip(Ms,M): z.append(m)
    for z in Ms:
        tot=sum(m*D for m,D in zip(z,Ds)); dg=[(tot>>(BITS*i))&(B-1) for i in range(225)]; assert max(dg)<=L<1<<223; mx=max(mx,max(dg)/L); np+=len(Ds)
    by+=sum(D.bit_length() for D in Ds)//8
    dat.append(['D%d'%p]+[Ds]);dat.append(['M%d'%p]+Ms); continue
    out.append('def D%d : List Nat := [%s]'%(p,', '.join('0x%x'%t for t in Ds))); out.append('def M%d : List (List Nat) := [%s]'%(p,', '.join('['+', '.join('0x%x'%m for m in z)+']' for z in Ms)))
    out.append('theorem t%d : allb M%d (fun m => cmp (dot D%d m 0) 0x%x (Nat.div (Nat.sub (2^%d) 1) (Nat.sub (2^224) 1))) = true := by decide +kernel'%(p,p,p,L,BITS*225))
def hx(z):
    h='%x'%z; h='0'*(-len(h)%14)+h; return '.'.join(h[i:i+14] for i in range(0,len(h),14))
with open(sys.argv[6]+'.dat','w') as f:
    for d in dat: f.write(d[0]+'\n'); [f.write(' '.join(hx(z) for z in l)+'\n') for l in d[1:]]; f.write('end\n')
hdr='''import Lean
open Lean Meta Elab Command
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
def hexv (s : String) : Nat := s.foldl (fun a c => 16*a + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0
def big (s : String) : Nat := (s.splitOn ".").foldl (fun a t => (a <<< 56) + hexv t) 0
def mkL (l : List Nat) : Expr := l.foldr (fun x e => mkApp3 (.const ``List.cons [0]) (.const ``Nat []) (mkRawNatLit x) e) (.app (.const ``List.nil [0]) (.const ``Nat []))
def LN : Expr := .app (.const ``List [0]) (.const ``Nat [])
def mkLL (l : List (List Nat)) : Expr := l.foldr (fun x e => mkApp3 (.const ``List.cons [0]) LN (mkL x) e) (.app (.const ``List.nil [0]) LN)
elab "loadnum " f:str : command => do
  let ls ← IO.FS.lines f.getString
  let mut i := 0
  while i < ls.size do
    let nm := ls[i]!; i := i + 1
    let mut rows : Array (List Nat) := #[]
    while ls[i]! != "end" do
      rows := rows.push (((ls[i]!.splitOn " ").filter (· != "")).map big); i := i + 1
    i := i + 1
    let (ty, v) := if nm.startsWith "D" then (LN, mkL rows[0]!) else (.app (.const ``List [0]) LN, mkLL rows.toList)
    liftCoreM <| addDecl (.defnDecl { name := .mkSimple nm, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe })
noncomputable def dot : List Nat → List Nat → Nat → Nat := fun l => List.rec (fun _ s => s) (fun h _ f m s => List.rec s (fun x t _ => f t (Nat.add s (Nat.mul x h))) m) l
noncomputable def allb : List (List Nat) → (List Nat → Bool) → Bool := fun l p => List.rec true (fun h _ r => and (p h) r) l
def cmp (x L o : Nat) : Bool := and (Nat.blt L (2^223)) (Nat.beq (Nat.land (Nat.add x (Nat.mul (Nat.sub (Nat.sub (2^223) 1) L) o)) (Nat.shiftLeft o 223)) 0)
'''
th=['theorem t%d : allb M%d (fun m => cmp (dot D%d m 0) 0x%x (Nat.div (Nat.sub (2^50400) 1) (Nat.sub (2^224) 1))) = true := by decide +kernel'%(p,p,p,L) for p in range(0,min(n,16)+1)]
open(sys.argv[6]+'.lean','w').write(hdr+'loadnum "%s.dat"\n'%sys.argv[6].split('/')[-1]+'\n'.join(th)+'\n')
print('products',np,'numbers %.1f MB'%(by/1e6),'largest digit / L %.6f'%mx, 'L bits',L.bit_length())
