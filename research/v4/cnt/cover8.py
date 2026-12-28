"""allowed material for every set H of home pawns: lines  k w p : list of  nw,dw,db,lw,lb   (w, p: bit masks of the home pawns).  from sched1.pkl (one pawn) and sched2.pkl (two pawns), with exchange of colours"""
import pickle,sys
F='abcdefgh'
have={}
def bit(c,f): return 1<<((1 if c=='W' else 6)*8+F.index(f))
def addcase(C,home):
    P=[0,0,0,0]  # promotions of any kind: white dark, white light, black dark, black light
    x=0
    for p in C:
        om,be,WD,r=p[:4];pk=p[4] if len(p)>4 else (2 if r else 1);x+=bool(WD)
        dark=(F.index(om)+7)%2==0
        nw,nb=(2,1) if WD else (1,2)
        if r=='W': nw-=1
        if r=='B': nb-=1
        if pk==1: P[0 if dark else 1]+=nw;P[2 if dark else 3]+=nb
    for swap in (0,1):
        H=[(('B' if c=='W' else 'W') if swap else c,f) for c,f in home];Q=P if not swap else [P[3],P[2],P[1],P[0]];X=4-x if swap else x
        w=sum(bit(c,f) for c,f in H if c=='W');b=sum(bit(c,f) for c,f in H if c=='B')
        S=have.setdefault((w,b),set())
        for wd in range(3):
            for bd in range(3-wd):
                for wl in range(3):
                    for bl in range(3-wl):
                        if wd<=Q[0] and wl<=Q[1] and bd<=Q[2] and bl<=Q[3]: S.add((12+X,1+wd,1+bd,1+wl,1+bl))
out,bad=pickle.load(open('../sched/sched1.pkl','rb'))
for C in out: addcase(C,[(r[3],r[0] if r[3]=='W' else r[1]) for r in C if r[3]])
try: o2=pickle.load(open('../sched/sched2.pkl','rb'))
except Exception: o2={}
for (H,WD),v in o2.items():
    if v: addcase(v[0],[(c,f) for p,c,f in H])
o=open('cover8.txt','w')
import collections
st=collections.Counter()
for (w,b),S in sorted(have.items()):
    k=bin(w).count('1')+bin(b).count('1');st[k]+=1;o.write('%d %x %x %d'%(k,w,b,len(S))+''.join(' %d %d %d %d %d'%t for t in sorted(S))+'\n')
o.close();print(dict(st),{k:sum(len(S) for (w,b),S in have.items() if bin(w|b).count('1')==k)/max(1,st[k]) for k in st},'of',5*36)
