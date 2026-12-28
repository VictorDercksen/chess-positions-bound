"""allowed material for every set H of home pawns: lines  k w p : list of  nw,dw,db,lw,lb.  From sched1.pkl, sched2.pkl and sched3.pkl (kinds fixed per colour), each also with exchanged colours -> ../cnt/cover8.txt"""
import sys,os,pickle,itertools,collections
sys.path.insert(0,'/home/claude/r3/tracks/v4/sched');os.chdir('/home/claude/r3/tracks/v4/sched')
from run3 import cover,F
from check5 import load
have={}
for fn in ('sched1.pkl','sched2.pkl','sched3.pkl'):
    if not os.path.exists(fn): continue
    for rec in load(fn):
        C=tuple(tuple(p)+((2 if p[3] else 1,) if len(p)==4 else ()) for p in rec[0]);x=sum(bool(p[2]) for p in C);home=[(p[3],p[0] if p[3]=='W' else p[1]) for p in C if p[3]];S=cover(C)  # (wd, bd, wl, bl)
        for fl in (0,1):
            bit=lambda c,f:1<<((1 if c=='W' else 6)*8+F.index(f));H=[(('B' if c=='W' else 'W') if fl else c,f) for c,f in home]
            w=sum(bit(c,f) for c,f in H if c=='W');b=sum(bit(c,f) for c,f in H if c=='B');A=have.setdefault((w,b),set())
            for wd,bd,wl,bl in S:
                if fl: A.add((12+4-x,1+bl,1+wl,1+bd,1+wd))  # colours exchanged, ranks turned: dark and light squares change too
                else: A.add((12+x,1+wd,1+bd,1+wl,1+bl))
st=collections.Counter();o=open('../cnt/cover8.tmp','w')
for (w,b),S in sorted(have.items()):
    S={t for t in S if t[1]+t[2]<=4 and t[3]+t[4]<=4 and max(t[1:])<=3};k=bin(w|b).count('1');st[k]+=1;o.write('%d %x %x %d'%(k,w,b,len(S))+''.join(' %d %d %d %d %d'%t for t in sorted(S))+'\n')
o.close();print(dict(st))
