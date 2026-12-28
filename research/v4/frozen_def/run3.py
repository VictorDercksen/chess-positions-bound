"""missing materials for two home pawns: for every set H, number x of white captures and distribution of promoted bishops that no schedule covers, schedules with kinds fixed per colour (1 any, 2 Q R N, 3 bishop) for the pairs with a home pawn.  restartable -> sched3.pkl"""
import random,pickle,itertools,sys,time,os
from sched6 import *
from run2 import cases,OR
F='abcdefgh'
def men(p):
    om,be,WD,r=p[:4];nw,nb=(2,1) if WD else (1,2)
    return nw-(r=='W'),nb-(r=='B'),(F.index(om)+7)%2==0
def cover(C):
    """set of (wd, bd, wl, bl) of promoted bishops"""
    lo=[0]*4;hi=[0]*4
    for p in C:
        nw,nb,dark=men(p);pk=p[4] if isinstance(p[4],tuple) else (p[4],p[4])
        for c,n in ((0,nw),(1,nb)):
            i=c if dark else 2+c
            if pk[c]==1: hi[i]+=n
            if pk[c]==3: lo[i]+=n;hi[i]+=n
    return {t for t in itertools.product(range(3),repeat=4) if t[0]+t[1]<=2 and t[2]+t[3]<=2 and all(lo[i]<=t[i]<=hi[i] for i in range(4))}
def build(H,WD,md,rng):
    C=[];hp={p:(c,f) for p,c,f in H};m=list(md)
    for j,(o,b) in enumerate(OR):
        if j in hp:
            c,f=hp[j]
            if (c=='W')!=(o==f): o,b=b,o
            C.append((o,b,bool(WD[j]),c,m.pop(0)))
        else:
            if j and rng.random()<.5: o,b=b,o
            C.append((o,b,bool(WD[j]),'',1))
    return tuple(C)
def allp(H,WD):
    tot=[0,0]
    for j in range(4):
        nw,nb=(2,1) if WD[j] else (1,2)
        for p,c,f in H:
            if p==j:
                if c=='W': nw-=1
                else: nb-=1
        tot[0]+=nw;tot[1]+=nb
    return {t for t in itertools.product(range(3),repeat=4) if t[0]+t[1]<=2 and t[2]+t[3]<=2 and t[0]+t[2]<=tot[0] and t[1]+t[3]<=tot[1]}
if __name__=='__main__':
    lim=float(sys.argv[1]) if len(sys.argv)>1 else 1e9
    s2=pickle.load(open('sched2.pkl','rb'));FN='sched3.pkl';new=pickle.load(open(FN,'rb')) if os.path.exists(FN) else {'S':[],'done':{}}
    by={}
    for H,WD in cases(): by.setdefault((H,sum(WD)),[]).append(WD)
    have={}
    for (H,WD),v in s2.items():
        if v: have.setdefault((H,sum(WD)),set()).update(cover(v[0]))
    for H,x,C,*_ in new['S']: have.setdefault((H,x),set()).update(cover(C))
    # common materials first: few promoted bishops
    todo=[]
    for (H,x),W in by.items():
        A=set().union(*(allp(H,w) for w in W))
        for t in A-have.get((H,x),set()): todo.append((abs(x-2)+abs(sum(t)-2),H,x,t))
    todo.sort();print('missing patterns',len(todo),flush=True);t0=time.time();n=0
    MD=[(a,b) for a in (1,3,2) for b in (1,3,2)]
    for _,H,x,t in todo:
        if time.time()-t0>lim: break
        n+=1
        if t in have.get((H,x),set()) or (H,x,t) in new['done']: continue
        opts=[]
        for WD in by[(H,x)]:
            for md in itertools.product(MD,repeat=2):
                C=build(H,WD,md,random.Random(0))
                if t in cover(C): opts.append((sum(3 if q==1 else 1 if q==2 else 0 for m in md for q in m)-.05*len(cover(C)),WD,md))
        opts.sort();ok=False
        for _,WD,md in opts[:24]:
            for seed in range(2):
                rng=random.Random(seed*31+5)
                try:
                    C=build(H,WD,md,rng);S=schedule(C,rng,tries=25,total=80);new['S'].append((H,x,C,S.ops,S.b,S.T));have.setdefault((H,x),set()).update(cover(C));ok=t in have[(H,x)];break
                except (Fail,StopIteration,IndexError): pass
            if ok: break
        new['done'][(H,x,t)]=ok
        if n%20==0:
            pickle.dump(new,open(FN+'.tmp','wb'));os.rename(FN+'.tmp',FN);print(n,'schedules',len(new['S']),'open',sum(not v for v in new['done'].values()),round(time.time()-t0),flush=True)
    pickle.dump(new,open(FN+'.tmp','wb'));os.rename(FN+'.tmp',FN);print('end',n,len(new['S']),sum(not v for v in new['done'].values()),flush=True)
