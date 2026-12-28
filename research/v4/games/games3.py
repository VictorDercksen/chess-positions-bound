"""Explicit games from the initial position to members of V3a.  usage: games3.py targets seed lo hi out.  First quiet play from the member (as in tracks/v2/games2.py), then the builder, then the quiet play reversed."""
import sys,random,time
from v1testb import *
import rules_own as RU
def quiet_moves(b,t):
    for s in range(64):
        x=b[s]
        if not x or x[0]!=t or x[1] in 'KP': continue
        if x[1]=='N': T=[q for q in kn(s) if not b[q]]
        else:
            T=[]
            for d in {'B':R.BI,'R':R.RO,'Q':R.KD}[x[1]]:
                for q in R.RAYS[s,d]:
                    if b[q]: break
                    T.append(q)
        for q in T: yield s,q
def after(b,s,q): n=list(b);n[q]=n[s];n[s]=None;return tuple(n)
def quiet(b): k=kings(b);return not R.attacked(b,1,k[0]) and not R.attacked(b,0,k[1])
def phi(b):
    k=kings(b);v=0
    for c in (0,1):
        gd=False
        for d in KDIR:
            r=R.RAYS[k[c],d]
            if not r: continue
            f=next((i for i,z in enumerate(r) if b[z]),None)
            if f is None: v+=2 if len(r)<2 else 4+len(r);continue
            m=b[r[f]]
            if m[1]=='P': v+=f;continue
            lp=m[0]==c and m[1] in ('QR' if 0 in d else 'QB');v+=f*(1 if lp else 3)+(0 if m[0]==c else 1.5)
            if lp and len(r)>1 and (f>0 or not b[r[1]]): gd=True
        if not gd: v+=6
        for z in kn(k[c]):
            if b[z]==(1-c,'N'): v+=50
    return v
def prep(tb,turn,rng,n,noise):
    b=tb;t=1-turn;mv=[];seen={b}
    for i in range(n):
        L=[]
        for s,q in quiet_moves(b,t):
            c=after(b,s,q)
            if quiet(c): L.append((phi(c)+rng.random()*noise+(8 if c in seen else 0),s,q,c))
        if not L: return None
        _,s,q,c=min(L);mv.append((s,q));b=c;t=1-t;seen.add(b)
        if i>3 and None not in [gadget_ray(b,kings(b)[c2],c2) for c2 in(0,1)] and phi(b)<14 and rng.random()<.5: break
    return b,t,mv
def build(tb,turn,rng,tries,tmax):
    H=Counter();t0=time.time()
    for a in range(tries):
        if time.time()-t0>tmax: break
        r=prep(tb,turn,rng,rng.choice([6,12,20,30,44]),rng.choice([.5,1.5,3]))
        if not r: continue
        b,t,mv=r
        try: g=solve1(b,1-t,rng,2)
        except (Stuck,StopIteration) as e: H[str(e)[:70]]+=1;continue
        try:
            for s,q in reversed(mv): g.raw((q,s,None))
        except (Stuck,AssertionError) as e: H['back '+str(e)[:30]]+=1;continue
        if g.p[:2]==(tb,turn): return g
        H['end']+=1
    raise Stuck(str(H.most_common(3)))
def replay(fen,mv):
    """independent rules, from the initial position"""
    p=RU.initial()
    for a,b,x in mv:
        p=RU.legal(p,a,b,x)
        if p is None: return False
    b,t,_,_=R.from_fen(fen);return tuple(p.b)==b and p.t==t and not any(p.cr) and p.ep is None
if __name__=='__main__':
    f,seed,lo,hi,outn=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5];tmax=float(sys.argv[6]) if len(sys.argv)>6 else 60
    L=[l.strip() for l in open(f)][lo:hi];ok=0
    for i,l in enumerate(L):
        rng=random.Random(seed*100003+lo+i);tb,turn,_,_=R.from_fen(l);t0=time.time()
        try: g=build(tb,turn,rng,30,tmax)
        except Stuck as e: print(lo+i,'FAIL',l,str(e)[:200],'%.0fs'%(time.time()-t0),flush=True);continue
        if replay(l,g.mv): ok+=1;open(outn,'a').write(l+' ; '+' '.join(nm(a)+nm(b)+(x or '') for a,b,x in g.mv)+'\n');print(lo+i,'ok',len(g.mv),'%.0fs'%(time.time()-t0),flush=True)
        else: print(lo+i,'BAD',l,flush=True)
    print('verified',ok,'of',len(L))
