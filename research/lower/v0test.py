from game import *
import time
W1=[sq(a+b) for a in 'fgh' for b in '1234'];W2=[sq(a+b) for a in 'fgh' for b in '5678'];W3=[sq(a+b) for a in 'cde' for b in '3456']
dark=lambda s:(s%8+s//8)%2==0
CAPA=[(sq('b1'),sq('c1'),1),(sq('a2'),sq('a3'),1),(sq('b2'),sq('c3'),0)];CAPB=[(sq('b8'),sq('c8'),1),(sq('a7'),sq('a6'),1),(sq('b7'),sq('c6'),0)]
def gadget(b,c):
    for n,m,o in (CAPA if c==0 else CAPB):
        if b[n] and b[n][0]==c and b[n][1] in ('QR' if o else 'QB') and not b[m]: return n,m
def member(b):
    if b[0]!=(0,'K') or b[56]!=(1,'K') or sum(1 for x in b if x)!=28 or any(x and x[1]=='P' for x in b): return False
    for c,cap in ((0,CAPA),(1,CAPB)):
        for n,m,o in cap:
            x=b[n]
            if not x or not(x[0]==c or x[1]=='N' or x[1]==('B' if o else 'R')): return False
        if not gadget(b,c): return False
    if any(b[sq(s)]==(1,'N') for s in('b3','c2')) or any(b[sq(s)]==(0,'N') for s in('b6','c7')): return False
    nw=sum(1 for x in b if x and x[0]==0)
    if not 12<=nw<=16: return False
    for c in (0,1):
        k=Counter(x[1] if x[1]!='B' else ('d' if dark(s) else 'l') for s,x in enumerate(b) if x and x[0]==c)
        if k['Q']<1 or k['R']<2 or k['N']<2 or k['d']<1 or k['l']<1: return False
    for d in (True,False):
        if sum(1 for s,x in enumerate(b) if x and x[1]=='B' and dark(s)==d)>4: return False
    def sp(W):
        z=[(s,b[s]) for s in W if b[s]];return len(z)<=5 and sum(1 for s,x in z if x[1]=='B' and dark(s))<=3 and sum(1 for s,x in z if x[1]=='B' and not dark(s))<=3
    return any(map(sp,(W1,W2)))
def rand_member(rng):
    while True:
        b=[None]*64;b[0]=(0,'K');b[56]=(1,'K');caps=[n for c in(CAPA,CAPB) for n,_,_ in c];fr=[s for s in range(64) if s not in caps and s not in(0,56)]
        nw=rng.randint(12,16);men=[0]*(nw-1)+[1]*(27-nw);rng.shuffle(men);sqs=caps+rng.sample(fr,20)
        for s,c in zip(sqs,men): b[s]=(c,rng.choice('QRBN'))
        if member(b): return tuple(b)
def solve(tb,turn,rng):
    """game that ends in board tb with `turn` to move"""
    cnt=[Counter(),Counter()]
    for s,x in enumerate(tb):
        if x and x[1]!='K': cnt[x[0]]['dl'[(s%8+s//8)%2] if x[1]=='B' else x[1]]+=1
    pro=[]
    for c in(0,1):
        l=[]
        for k,m in (('Q',1),('R',2),('N',2),('d',1),('l',1)): l+=[k]*(cnt[c][k]-m)
        rng.shuffle(l);pro.append(l)
    x=sum(1 for z in tb if z and z[0]==0)-12
    for attempt in range(40):
        try:
            g=opening(pro[0],pro[1],x,rng);parity=(attempt+attempt//10)%2
            caps=[n for n,_,_ in CAPA+CAPB];ga,gb=gadget(tb,0),gadget(tb,1);g.hard=set(caps)|{0,56}
            if parity: # lose one tempo: a line piece goes round a triangle / along a line in three moves
                done=False
                for s in range(64):
                    if done: break
                    if g.b[s] and g.b[s][1] in 'QR' and s not in caps and s not in g.res():
                        for d in R.RO:
                            r=R.RAYS[s,d][:2]
                            if len(r)==2 and not any(g.b[z] for z in r) and not(set(r)&g.res()) and g.safe_at(g.b,s,r[0]) and g.safe_at(g.b,s,r[1]):
                                c=g.b[s][0];g.do(c,s,r[0]);g.do(c,r[0],r[1]);g.do(c,r[1],s);done=True;break
                if not done: raise Stuck('triangle')
            frozen={0,56}
            def place(t,rest):
                want=tb[t];
                if g.b[t]==want: return
                same=lambda s: want[1]!='B' or (s%8+s//8)%2==(t%8+t//8)%2
                C=[s for s in range(64) if g.b[s]==want and same(s) and s not in frozen and s not in g.res()]
                best=None
                for s in C:
                    try: L=g.path(s,t,(frozen|g.res()))
                    except Stuck: continue
                    w=sum(1+6*sum(1 for z in pp+(q,) if g.b[z]) for _,pp,q in L)
                    if best is None or w<best[0]: best=(w,s)
                if best is None: raise Stuck('nobody for %s'%nm(t))
                g.bring(best[1],t,frozen,rng)
            # 1. capsules, one square at a time (old man out, new man in)
            co=caps[:]
            if attempt: rng.shuffle(co)
            def openup(t):
                g.hard=(set(caps)|{0,56})-{t}
                kq,kc=(0,0) if t in (1,8,9) else (56,1);d=(t%8-kq%8,t//8-kq//8);beyond=set(R.RAYS[kq,d][1:])
                for _ in range(12): # no hostile line piece may look at the king through the open square
                    f=[z for z in R.RAYS[kq,d][1:] if g.b[z]]
                    if f and g.b[f[0]][0]!=kc and g.b[f[0]][1] in ('QR' if 0 in d else 'QB'):
                        if f[0] not in caps: g.evac(f[0],beyond,0,rng)
                        else: # hostile man of the other capsule: put an own man in between
                            btw=[z for z in R.RAYS[kq,d][1:] if z not in caps and not g.b[z]];btw=btw[1:-1] or btw;z=rng.choice(btw)
                            c=[s for s in range(64) if g.b[s] and g.b[s][0]==kc and g.b[s][1] in 'QRN' and s not in caps and s not in g.res() and s not in(0,56)]
                            g.bring(rng.choice(c),z,set(caps)|{0,56},rng)
                    else: break
                if g.b[t]: g.evac(t,{t}|{m for _,m,_ in CAPA+CAPB},0,rng)
                g.hard=set(caps)|{0,56}
            good=lambda s,t: g.b[s]==tb[t] and (tb[t][1]!='B' or (s%8+s//8)%2==(t%8+t//8)%2)
            co=[ga[0],gb[0]]+[t for t in co if t not in(ga[0],gb[0])]
            for ti,t in enumerate(co):
                if ti==2: # tempo men next to the kings take over; the tempo rooks become free
                    frozen=set(caps)|{0,56}
                    for m in (ga[1],gb[1]):
                        if g.b[m]: g.evac(m,{ga[1],gb[1]},0,rng)
                    g.settle(0);g.settle(1)
                    if g.b[ga[1]] or g.b[gb[1]]: raise Stuck('m')
                    g.T=[ga,gb]
                if g.b[t]!=tb[t]:
                    if not any(good(s,t) for s in range(64) if s not in caps and s not in g.res()):
                        c=[s for s in caps if s!=t and good(s,t) and g.b[s]!=tb[s] and s not in g.res()]
                        if c: # the wanted man stands on another square of a capsule: replace it there by any other own man
                            openup(c[0]);kc=0 if c[0] in (1,8,9) else 1;fz=(set(caps)|{0,56})-{c[0]};done=False
                            L=[s for s in range(64) if g.b[s] and g.b[s][0]==kc and s not in fz and s not in g.res() and g.b[s]!=tb[t] and (g.b[s][1]!='B' or (s%8+s//8)%2==(c[0]%8+c[0]//8)%2)];rng.shuffle(L)
                            for s in L[:6]:
                                try: g.bring(s,c[0],fz,rng);done=True;break
                                except Stuck: pass
                            if not done: raise Stuck('filler')
                    openup(t);frozen=(set(caps)|{0,56})-{t};place(t,None)
            frozen=set(caps)|{0,56}
            # 3. the rest: squares with few neighbours first, holes at the end
            tg=[s for s in range(64) if tb[s] and s not in frozen];key=lambda s:(sum(1 for d in R.KD if R.STEP[s,d] is not None and R.STEP[s,d] not in frozen),rng.random())
            md=attempt%5
            if md in(0,1): tg.sort(key=key)
            elif md==2: tg.sort(key=lambda s:(s%8,rng.random()))
            elif md==3: tg.sort(key=lambda s:(s//8,s%8))
            else: tg.sort(key=lambda s:(7-s//8,s%8))
            def span(t,k,fz):
                seen={t};q=[t]
                for u in q:
                    for z,_ in g.steps(g.b,u,k,fz):
                        if z not in seen and z not in fz: seen.add(z);q.append(z)
                return seen
            left=list(tg);res=g.res()
            while left:
                pick=None
                for t in left:
                    f2=frozen|res|{t};free=64-len(f2)
                    # every open target (for its man) and every unplaced man must still see a large part of the free squares
                    if all(len(span(z,tb[z][1],f2))>=min(8,free//(4 if tb[z][1]=='B' else 2)) for z in left if z!=t):
                        pick=t;break
                if pick is None: pick=left[0]
                left.remove(pick);place(pick,None);frozen=frozen|{pick}
                if left and attempt%5==4: rng.shuffle(left)
            g.settle(0);g.settle(1)
            for i in range(3):
                if g.p[0]==tb and g.p[1]==turn: return g
                g.tempo(g.p[1])
            if g.p[0]==tb and g.p[1]==turn: return g
        except (Stuck,AssertionError,RecursionError,TypeError) as e: last=e;continue
    raise Stuck('failed '+str(last))
if __name__=='__main__':
    seed=int(sys.argv[1]);n=int(sys.argv[2]);rng=random.Random(seed);out=open('games_v0_%d.txt'%seed,'w');t0=time.time();ok=0
    for i in range(n):
        tb=rand_member(rng);turn=rng.randint(0,1)
        try: g=solve(tb,turn,rng)
        except Stuck as e: print('FAIL',R.fen((tb,turn)),e,flush=True);continue
        p=R.INIT
        for m in g.mv:
            if not R.is_legal(p,m): print('ILLEGAL',R.fen(p),m);break
            p=R.apply(p,m)
        else:
            if p==(tb,turn,frozenset(),None): ok+=1;out.write(R.fen(p)+' ; '+' '.join(nm(a)+nm(b)+(x or '') for a,b,x in g.mv)+'\n');out.flush()
            else: print('WRONG END')
        if i<3 or i%20==0: print(i,'moves',len(g.mv),'%.1fs'%(time.time()-t0),flush=True)
    print('verified',ok,'of',n)
