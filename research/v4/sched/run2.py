"""schedules with two home pawns.  case = 4 pairs (om, be, WD, r, pk); pk 1: promoted men of the pair may be of any kind, 2: only Q R N.  restartable: sched2.pkl  key (H, WD) -> (C, ops, board, tempo)
H = ((pair, colour, file), (pair, colour, file)); sets with white a or black b are obtained by exchange of colours (cover2.py)"""
import random,pickle,itertools,sys,time,os
from sched4 import *
OR=[('b','a'),('c','d'),('f','e'),('g','h')]
FN='sched2.pkl';out={}
if os.path.exists(FN): out=pickle.load(open(FN,'rb'))
def cases():
    for i,j in itertools.combinations(range(4),2):
        for ci,fi in itertools.product('WB',(0,1)):
            for cj,fj in itertools.product('WB',(0,1)):
                fa,fb='abcdefgh'[2*i+fi],'abcdefgh'[2*j+fj]
                if i==0 and (ci,fa) in (('W','a'),('B','b')): continue
                H=((i,ci,fa),(j,cj,fb))
                # representatives under exchange of colours when the first pair holds no pawn
                if i>0:
                    H2=tuple((p,'B' if c=='W' else 'W',f) for p,c,f in H)
                    if H2<H: continue
                for WD in itertools.product((0,1),repeat=4): yield H,WD
def build(H,WD,modes,rng):
    C=[]
    hp={p:(c,f) for p,c,f in H};m=list(modes)
    for j,(o,b) in enumerate(OR):
        if j in hp:
            c,f=hp[j]
            if (c=='W')!=(o==f): o,b=b,o
            C.append((o,b,bool(WD[j]),c,m.pop(0)))
        else:
            if j and rng.random()<.5: o,b=b,o
            C.append((o,b,bool(WD[j]),'',1))
    return tuple(C)
if __name__=='__main__':
    L=list(cases());print(len(L),'cases');t0=time.time();part,parts=int(sys.argv[1]),int(sys.argv[2])
    todo=[c for n,c in enumerate(L) if n%parts==part and c not in out]
    for n,(H,WD) in enumerate(todo):
        got=None;msg=''
        for modes in ((1,1),(1,2),(2,1),(2,2)):
            for seed in range(4):
                rng=random.Random(seed*17+3)
                try:
                    C=build(H,WD,modes,rng);S=schedule(C,rng,tries=30,total=120 if modes!=(2,2) else 250);got=(C,S.ops,S.b,S.T);break
                except (Fail,StopIteration,IndexError) as e: msg=str(e)[:80]
            if got: break
        out[(H,WD)]=got
        if n%10==9 or n==len(todo)-1:
            pickle.dump(out,open(FN+'.tmp','wb'));os.rename(FN+'.tmp',FN);v=list(out.values());print(len(out),'done, failed',sum(x is None for x in v),'modes',{m:sum(1 for x in v if x and tuple(p[4] for p in x[0] if p[3])==m) for m in ((1,1),(1,2),(2,1),(2,2))},round(time.time()-t0),flush=True)
