"""Explicit proof games for random members of V1 (kings anywhere on the edge).  p -> contraction, fillings -> p' is played from p and reversed; the schedule, a king walk
and a placement phase lead from the initial position to p'."""
from game import *
import time,subprocess
from collections import defaultdict
KDIR=R.KD
nb=lambda k:[R.STEP[k,d] for d in KDIR if R.STEP[k,d] is not None]
kn=lambda k:[R.STEP[k,d] for d in R.KNI if R.STEP[k,d] is not None]
cheb=lambda a,b:max(abs(a%8-b%8),abs(a//8-b//8))
sealed=lambda k,c: set(nb(c))<=set(nb(k))|{k}
def kings(b): return next(s for s in range(64) if b[s]==(0,'K')),next(s for s in range(64) if b[s]==(1,'K'))
col=lambda s:(s%8+s//8)%2
def line(k,n):
    d=(n%8-k%8,n//8-k//8);return d,R.RAYS[k,d]
def openup(g,n,k,c,frozen,rng,avoid=()):
    """remove the man on n (next to king k of colour c)"""
    d,ry=line(k,n);beyond=ry[1:];caps=set(nb(kings(g.b)[0]))|set(nb(kings(g.b)[1]))
    for _ in range(12):
        f=[z for z in beyond if g.b[z]]
        if f and g.b[f[0]][0]!=c and g.b[f[0]][1] in ('QR' if 0 in d else 'QB'):
            if f[0] not in caps and f[0] not in g.res() and f[0] not in frozen: g.evac(f[0],set(beyond),0,rng)
            else:
                btw=[z for z in beyond[:beyond.index(f[0])] if z not in g.res() and z not in caps];btw=btw[1:] or btw
                if not btw: raise Stuck('no shield square')
                z=rng.choice(btw);C=[s for s in range(64) if g.b[s] and g.b[s][0]==c and g.b[s][1] in 'QRN' and s not in caps and s not in g.res() and s not in frozen and s!=n]
                if not C: raise Stuck('no shield man')
                g.bring(rng.choice(C),z,frozen,rng)
        else: break
    h=g.hard;g.hard=(set(frozen)|caps)-{n};fb=g.forbid;g.forbid=fb&{0,7,56,63}
    try:
        if g.b[n]: g.evac(n,{n}|set(avoid),0,rng)
    finally: g.hard=h;g.forbid=fb
def fillsq(g,t,want,frozen,rng,caps):
    """bring a man satisfying want(square) to t"""
    C=[s for s in range(64) if g.b[s] and g.b[s][1]!='P' and want(s) and s not in frozen and s not in g.res() and s!=t and (g.b[s][1]!='B' or col(s)==col(t))];L=[]
    for s in C:
        try: P=g.path(s,t,(set(frozen)|g.res())-{t})
        except Stuck: continue
        L.append((sum(1+6*sum(1 for z in pp+(q,) if g.b[z]) for _,pp,q in P),rng.random(),s))
    L.sort()
    for _,_,s in L[:4]:
        try: g.bring(s,t,(set(frozen))-{t},rng);return
        except Stuck: continue
    raise Stuck('nobody for %s'%nm(t))
def gadget_ray(b,k,c):
    for d in [(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]:
        r=R.RAYS[k,d]
        if len(r)<2: continue
        f=next((z for z in r if b[z]),None)
        if f is None or b[f][0]!=c or b[f][1] not in ('QR' if 0 in d else 'QB'): continue
        if f!=r[0] or not b[r[1]]: return f,r[0],r[1]
    return None
def contract(tb,turn,rng):
    """play from (tb, other side to move) to a position with both kings enclosed; returns the game object"""
    g=G();g.p=(tb,1-turn,frozenset(),None);g.hard=set();k=kings(tb);gd=[gadget_ray(tb,k[c],c) for c in(0,1)]
    if None in gd: raise Stuck('no tempo line')
    todo=[gd[c][0]!=gd[c][1] for c in(0,1)]
    for c in(0,1):
        if not todo[c]: g.T[c]=(gd[c][1],gd[c][2])
    while any(todo):
        c=g.p[1]
        if todo[c]: g.raw((gd[c][0],gd[c][1],None));g.T[c]=(gd[c][1],gd[c][2]);todo[c]=False
        else: g.tempo(c)
    for c in(0,1):
        for d in KDIR:
            r=R.RAYS[k[c],d];f=next((z for z in r if g.b[z]),None)
            if f is None or f==r[0] or r[0] in g.T[c]: continue
            if g.b[f][0]==c and g.b[f][1] in ('QR' if 0 in d else 'QB'): g.do(c,f,r[0])
    for c in(0,1):
        while True:
            opn=[R.RAYS[k[c],d] for d in KDIR if R.RAYS[k[c],d] and not g.b[R.RAYS[k[c],d][0]] and R.RAYS[k[c],d][0] not in g.T[c]];opn=[r for r in opn if not sealed(k[c],r[0])]
            if not opn: break
            frozen=set(k)|{n for q in k for n in nb(q) if g.b[n]}
            for q in k: # shields of open lines stay
                for d in KDIR:
                    r=R.RAYS[q,d];f=next((z for z in r if g.b[z]),None)
                    if f is not None: frozen.add(f)
            g.hard=set(frozen);ok=False;rng.shuffle(opn)
            for r in opn:
                try: fillsq(g,r[0],lambda s:g.b[s][0]==c and g.b[s][1] in 'QRNB',frozen,rng,None);ok=True;break
                except Stuck: continue
            if not ok: raise Stuck('filling')
    g.settle(0);g.settle(1);return g
# ---- king walk
E=[s for s in range(64) if s%8 in(0,7) or s//8 in(0,7)]
def walkpath(src,dst,b=None):
    bad=set()
    for s in range(64):
        if b and b[s] and b[s][1]=='P': bad|={(0,s),(1,s)}|{(1-b[s][0],R.STEP[s,d]) for d in ([(1,1),(-1,1)] if b[s][0]==0 else [(1,-1),(-1,-1)]) if R.STEP[s,d] is not None}
    pre={src:None};q=deque([src])
    while q:
        u=q.popleft()
        if u==dst: break
        for i in(0,1):
            for d in R.RO:
                t=R.STEP[u[i],d]
                if t is None or t not in E or (i,t) in bad: continue
                v=(t,u[1]) if i==0 else (u[0],t)
                if cheb(*v)>=3 and v not in pre and not (cheb(*v)==3 and v!=dst): pre[v]=u;q.append(v)
    if dst not in pre: raise Stuck('walk')
    P=[dst]
    while pre[P[-1]]: P.append(pre[P[-1]])
    return P[::-1]
def settempo(g,c,ks,rng,opp=()):
    """tempo man (rook or queen) of colour c far from the squares ks"""
    u,v=g.T[c];
    quiet=lambda x: all(x%8!=k%8 and x//8!=k//8 for k in opp)  # never on a line with the hostile king
    if all(cheb(x,k)>=3 for x in(u,v) for k in ks) and quiet(u) and quiet(v): return
    caps=set(nb(kings(g.b)[0]))|set(nb(kings(g.b)[1]))|set(kings(g.b))|g.keep;dom=[]
    for s in range(64):
        for d in R.RO:
            t=R.STEP[s,d]
            if t is not None and all(cheb(x,k)>=3 for x in(s,t) for k in ks) and quiet(s) and quiet(t) and not {s,t}&(caps|set(g.T[1-c])|set(g.T[c])): dom.append((sum(1 for x in(s,t) if g.b[x]),sum(1 for x in (s,t) for e in KDIR if R.STEP[x,e] is not None),rng.random(),s,t))
    dom.sort()
    for _,_,_,s,t in dom[:6]:
        try:
            g.settle(c);g.hard=set(caps)
            for x in(s,t):
                if g.b[x]: g.evac(x,{s,t},0,rng)
            for _ in range(15): # clear the way first, then the tempo man walks without help from the other side
                g.settle(c);P=g.path(g.T[c][0],s,(set(caps)|set(g.T[1-c])));on={x for w,pp,z in P for x in pp+(z,)}
                bl=[x for x in on if g.b[x] and x!=g.T[c][0]]
                if not bl: break
                g.evac(bl[0],on|{s,t},0,rng)
            else: raise Stuck('way')
            g.settle(c)
            if g.b[t] or any(g.b[x] for x in on if x!=g.T[c][0]): raise Stuck('way')
            g.T[c]=None
            for w,pp,z in P: g.do(c,w,z)
            g.T[c]=(s,t)
            if g.b[t]: raise Stuck('tempo square')
            return
        except Stuck: continue
    raise Stuck('tempo')
def clearzone(g,ks,capk,rng):
    """move all free men away from the squares within distance 2 of ks and from the corners"""
    caps=set(capk)
    for k in capk: caps|=set(nb(k))
    caps|=g.keep
    zone={s for s in range(64) if any(cheb(s,k)<=2 for k in ks)}|{0,7,56,63};zone-=caps;g.forbid=set(zone);g.hard=set(caps)
    for rnd in range(3):
        L=[s for s in zone if g.b[s] and s not in g.res()]
        if not L: break
        L.sort(key=lambda s:(-min(cheb(s,k) for k in ks),rng.random()))
        for s in L:
            if g.b[s] and s in zone:
                try: g.evac(s,zone,0,rng)
                except Stuck: pass
def kstep(g,c,a,a2,rng,tb=None):
    """tb: target board when a2 is the final square of the king (then an enclosed corner gets its final man at once)"""
    b=kings(g.b)[1-c]
    for i in(0,1): settempo(g,i,(a,a2,b),rng,(b,) if i==c else (a,a2))
    clearzone(g,(a,a2),(a,b),rng)
    A,A2,B=set(nb(a)),set(nb(a2)),set(nb(b));own=lambda s:g.b[s][0]==c
    base={a,b}|A|B|g.keep
    def attack2(s): # does the man on s attack a2?
        x=g.b[s];
        if not x or x[0]==c: return False
        if x[1]=='N': return s in kn(a2)
        if s in A2: return x[1]=='Q' or x[1]==('R' if s%8==a2%8 or s//8==a2//8 else 'B')
        return False
    for t in sorted(A):
        if t!=a2 and attack2(t): openup(g,t,a,c,base-{t},rng);fillsq(g,t,own,base-{t},rng,None)
    for t in sorted(B):
        if attack2(t): openup(g,t,b,1-c,base-{t},rng);fillsq(g,t,lambda s:g.b[s][0]==1-c and g.b[s][1]!='N',base-{t},rng,None)
    if sealed(a,a2):
        if g.b[a2]: openup(g,a2,a,c,base-{a2},rng)
    elif g.b[a2]!=(c,'N'): # a knight on a2 can always jump out
        openup(g,a2,a,c,base-{a2},rng);fillsq(g,a2,lambda s:g.b[s]==(c,'N'),base-{a2},rng,None)
    done=set()
    for t in sorted(A2-A-{a}-g.keep,key=lambda t:-sealed(a2,t)):
        g.hard=base|done
        if g.b[t] and own(t) and not sealed(a2,t) and not(g.b[t][1]=='N' and t in kn(b)): done.add(t);continue
        if g.b[t]: g.evac(t,{t}|A2,0,rng)
        if not sealed(a2,t): fillsq(g,t,lambda s:own(s) and g.b[s][1]!='N',base|done,rng,None);done.add(t)
        elif tb and tb[t]: fillsq(g,t,lambda s:g.b[s]==tb[t],base|done,rng,None);done.add(t)
    if g.b[a2]: openup(g,a2,a,c,(base|done)-{a2},rng,avoid=set(kn(b)))
    g.hard=base|done
    for z in kn(a2):
        if g.b[z]==(1-c,'N'): g.evac(z,set(kn(a2))|{a2}|A2,0,rng)
    if g.b[a2]: raise Stuck('a2')
    g.do(c,a,a2)
    g.hard={a2,b}|A2|B
    if sealed(a2,a):
        if tb and tb[a]: fillsq(g,a,lambda s:g.b[s]==tb[a],({a2,b}|A2|B)-{a},rng,None)
    else: fillsq(g,a,lambda s:g.b[s][0]==c,({a2,b}|A2|B)-{a},rng,None)
def arrange(g,tb,gd,rng,md):
    k=kings(tb);caps=[(n,k[c],c) for c in(0,1) for n in nb(k[c])];cs={n for n,_,_ in caps}|set(k);reserved={gd[0][1],gd[1][1]}
    co=sorted(caps,key=lambda z:(z[0] not in (gd[0][0],gd[1][0]),rng.random()));cnt=0
    good=lambda s,t:g.b[s]==tb[t] and (tb[t][1]!='B' or col(s)==col(t))
    def swapto():
        nonlocal cnt
        g.hard=set(cs)
        for m in reserved:
            if m in g.T[0] or m in g.T[1]: continue
            if g.b[m]: g.evac(m,reserved,0,rng)
        g.settle(0);g.settle(1)
        for c in(0,1): g.T[c]=tuple(gd[c])
        if g.b[gd[0][1]] or g.b[gd[1][1]]: raise Stuck('m')
    for i in(0,1): settempo(g,i,k,rng,(k[1-i],))
    clearzone(g,k,k,rng)
    for i,(n,kk,c) in enumerate(co):
        if i==2: swapto()
        if g.b[n]==tb[n]: continue
        fz=cs-{n}
        if tb[n] is None: openup(g,n,kk,c,fz,rng);continue
        if not any(good(s,n) for s in range(64) if s not in cs and s not in g.res()):
            q=[z for z in caps if z[0]!=n and good(z[0],n) and g.b[z[0]]!=tb[z[0]] and z[0] not in g.res()]
            if q:
                z=q[0];openup(g,z[0],z[1],z[2],cs-{z[0]},rng)
                if not sealed(z[1],z[0]): fillsq(g,z[0],lambda s:g.b[s][0]==z[2] and g.b[s]!=tb[n],cs-{z[0]},rng,None)
        openup(g,n,kk,c,fz,rng);fillsq(g,n,lambda s:good(s,n),fz,rng,None)
    g.settle(0);g.settle(1)
    g.forbid=set()
    for n,_,_ in caps:
        if g.b[n]!=tb[n]: raise Stuck('capsule changed')
    frozen=set(cs)|g.pawns();tg=[s for s in range(64) if tb[s] and s not in frozen];g.hard=set(cs)
    key=lambda s:(sum(1 for d in KDIR if R.STEP[s,d] is not None and R.STEP[s,d] not in frozen),rng.random())
    if md%5 in(0,1): tg.sort(key=key)
    elif md%5==2: tg.sort(key=lambda s:(s%8,rng.random()))
    elif md%5==3: tg.sort(key=lambda s:(s//8,s%8))
    else: tg.sort(key=lambda s:(7-s//8,s%8))
    def span(t,kd,fz):
        seen={t};q=[t]
        for u in q:
            for z,_ in g.steps(g.b,u,kd,fz):
                if z not in seen and z not in fz: seen.add(z);q.append(z)
        return seen
    res=g.res()
    while tg:
        pick=None
        for t in tg:
            f2=frozen|res|{t};fr=64-len(f2)
            if all(len(span(z,tb[z][1],f2))>=min(8,fr//(4 if tb[z][1]=='B' else 2)) for z in tg if z!=t): pick=t;break
        if pick is None: pick=tg[0]
        tg.remove(pick)
        if g.b[pick]!=tb[pick]: fillsq(g,pick,lambda s:good(s,pick),frozen,rng,None)
        frozen=frozen|{pick};g.hard=set(frozen)
    g.settle(0);g.settle(1)
def start(pc,f,x,pro,rng):
    """opening with the home pawn (colour pc, file f) and x white captures that has room for the promoted bishops"""
    flip=(pc==0 and f==0) or (pc==1 and f==1);ph,xx=(1-pc,4-x) if flip else (pc,x);L=[]
    for C in SCH:
        r=next(p for p in C if p[3]);h=(0 if r[3]=='W' else 1,ord(r[0] if r[3]=='W' else r[1])-97)
        if h==(ph,f) and sum(p[2] for p in C)==xx: L.append(C)
    rng.shuffle(L)
    for C in L:
        try: return opening(C,flip,pro[0],pro[1],rng)
        except Stuck: continue
    raise Stuck('no schedule')
def pushpawn(g,c,to,rng):
    """the home pawn goes to its final square, single steps"""
    d=8 if c==0 else -8
    while True:
        s=next(z for z in g.pawns() if g.b[z][0]==c)
        if s==to: return
        k=kings(g.b);caps=set(k)|set(nb(k[0]))|set(nb(k[1]));path=set(range(s+d,to+d,d));g.hard=set(caps);own=[i for i in(0,1) if s in nb(k[i])]
        for i in(0,1):
            if set(g.T[i])&path: settempo2(g,i,path,rng)
        if g.b[s+d]:
            if s+d in caps: i=next(i for i in(0,1) if s+d in nb(k[i]));openup(g,s+d,k[i],i,caps-{s+d},rng)
            else: g.evac(s+d,path,0,rng)
        if g.b[s+d]: raise Stuck('push')
        g.do(c,s,s+d)
        for i in own: fillsq(g,s,lambda z:g.b[z][0]==i and g.b[z][1]!='P',caps-{s},rng,None)
def settempo2(g,c,path,rng):
    k=kings(g.b);g.keep=getattr(g,'keep',set())|set(path)
    try: settempo(g,c,k,rng,(k[1-c],))
    finally: g.keep=g.keep-set(path)
    if set(g.T[c])&set(path): raise Stuck('tempo on the way')
def solve1(tb,turn,rng,tries=10):
    last=None;H=Counter()
    for att in range(tries):
        try:
            pre=contract(tb,turn,rng);mid,mt=pre.p[0],1-pre.p[1]     # needed: position (mid, mt)
            cnt=[Counter(),Counter()];pw=next(s for s in range(64) if tb[s] and tb[s][1]=='P');pc=tb[pw][0]
            for s,x in enumerate(tb):
                if x and x[1] not in 'KP': cnt[x[0]]['dl'[col(s)] if x[1]=='B' else x[1]]+=1
            pro=[]
            for c in(0,1):
                l=[]
                for kk,m in (('Q',1),('R',2),('N',2),('d',1),('l',1)): l+=[kk]*(cnt[c][kk]-m)
                rng.shuffle(l);pro.append(l)
            g=start(pc,pw%8,sum(1 for z in tb if z and z[0]==0)-12,pro,rng);g.hard=set();g.keep=set();early=rng.random()<.6
            if early: pushpawn(g,pc,pw,rng)
            if (att+att//10)%2:
                caps=set(nb(0))|set(nb(56));done=False
                for s in range(64):
                    if done: break
                    if g.b[s] and g.b[s][1] in 'QR' and s not in caps and s not in g.res():
                        for d in R.RO:
                            r=R.RAYS[s,d][:2]
                            if len(r)==2 and not any(g.b[z] for z in r) and not(set(r)&g.res()) and g.safe_at(g.b,s,r[0]) and g.safe_at(g.b,s,r[1]):
                                c=g.b[s][0];g.do(c,s,r[0]);g.do(c,r[0],r[1]);g.do(c,r[1],s);done=True;break
                if not done: raise Stuck('triangle')
            P=walkpath((0,56),kings(tb),g.b);g.forbid={0,7,56,63}
            need=[q for c in(0,1) for q in(0,7,56,63) if sealed(kings(tb)[c],q) and q in nb(kings(tb)[c]) and mid[q]]
            for u,v in zip(P,P[1:]):
                for q in list(need):
                    if q not in g.keep and cheb(u[0],q)>=4 and cheb(u[1],q)>=4 and q not in g.res():
                        fz=set(u)|set(nb(u[0]))|set(nb(u[1]))|g.keep;g.hard=set(fz);want=mid[q]
                        if g.b[q] and g.b[q]!=want: g.evac(q,{q},0,rng)
                        if g.b[q]!=want: fillsq(g,q,lambda s:g.b[s]==want,fz,rng,None)
                        g.keep.add(q)
                c=0 if u[0]!=v[0] else 1;kstep(g,c,u[c],v[c],rng,mid if v[c]==kings(tb)[c] else None)
            g.forbid=set();g.keep=set()
            if not early: pushpawn(g,pc,pw,rng)
            arrange(g,mid,[pre.T[0],pre.T[1]],rng,att)
            for i in range(3):
                if g.p[0]==mid and g.p[1]==mt: break
                g.tempo(g.p[1])
            if not(g.p[0]==mid and g.p[1]==mt): raise Stuck('parity')
            for m in reversed(pre.mv): g.raw((m[1],m[0],None))
            if g.p[:2]!=(tb,turn): raise Stuck('end')
            return g
        except (Stuck,AssertionError,RecursionError,TypeError) as e: H[str(e)[:40]]+=1;continue
    raise Stuck(str(H.most_common(4)))
if __name__=='__main__':
    f=sys.argv[1];n=int(sys.argv[2]);seed=int(sys.argv[3]);rng=random.Random(seed);out=open('games_v1_%d.txt'%seed,'w');ok=0;t0=time.time();L=[l.strip() for l in open(f)][:n]
    for i,l in enumerate(L):
        tb,turn,_,_=R.from_fen(l);turn=rng.randint(0,1)
        try: g=solve1(tb,turn,rng)
        except Stuck as e: print('FAIL',R.fen((tb,turn)),e,flush=True);continue
        p=R.INIT;good=True
        for m in g.mv:
            if not R.is_legal(p,m): good=False;print('ILLEGAL',R.fen(p),m);break
            p=R.apply(p,m)
        if good and p==(tb,turn,frozenset(),None): ok+=1;out.write(R.fen(p)+' ; '+' '.join(nm(a)+nm(b)+(x or '') for a,b,x in g.mv)+'\n');out.flush();print(i,'ok',len(g.mv),'%.0fs'%(time.time()-t0),flush=True)
    print('verified',ok,'of',len(L))
