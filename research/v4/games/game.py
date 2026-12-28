"""Explicit proof games for random members of V0: schedule (sched*.pkl) with actual kinds, then quiet moves to the target.
All games are replayed with rules.py (transcription of Rules.lean)."""
import pickle,random,sys,heapq
import rules as R
from collections import deque,Counter
sq=lambda s:(int(s[1])-1)*8+ord(s[0])-97
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
DS={'Q':R.KD,'R':R.RO,'B':R.BI,'N':R.KNI}
class Stuck(Exception): pass
SCH=pickle.load(open('../sched/sched1.pkl','rb'))[0]
class G:
    def __init__(g): g.forbid=set();g.p=R.INIT;g.mv=[];g.T=[None,None]
    @property
    def b(g): return g.p[0]
    def raw(g,m):
        assert g.p[0][m[0]] and g.p[0][m[0]][0]==g.p[1]
        q=R.apply(g.p,m);assert R.king_safe(q[0],0) and R.king_safe(q[0],1),('check',nm(m[0]),nm(m[1]))
        g.p=q;g.mv.append(m)
    def tempo(g,c):
        u,v=g.T[c];s=u if g.b[u] else v;t=v if s==u else u;g.raw((s,t,None))
    def do(g,c,fr,to,promo=None):
        if g.p[1]!=c: g.tempo(1-c)
        g.raw((fr,to,promo))
    def settle(g,c):
        u,v=g.T[c]
        if not g.b[u]: g.do(c,v,u)
    def pawns(g): return {s for s in range(64) if g.b[s] and g.b[s][1]=='P'}
    def res(g):
        r=set()
        for t in g.T:
            if t: r|=set(t)
        return r
    # ---- single moves
    def steps(g,b,s,k,block):
        for d in DS[k]:
            if k=='N':
                q=R.STEP[s,d]
                if q is not None: yield q,()
            else:
                pas=[]
                for q in R.RAYS[s,d]:
                    if q in block: break
                    yield q,tuple(pas)
                    pas.append(q)
    def safe_at(g,b,fr,to):
        n=list(b);n[to]=n[fr];n[fr]=None;return R.king_safe(n,0) and R.king_safe(n,1)
    def path(g,s,t,frozen):
        frozen=set(frozen)|g.pawns()
        """cheapest path s->t for the man on s; occupied squares cost 6 each; returns first segment"""
        k=g.b[s][1];b=g.b;D={s:0};pre={};h=[(0,s)]
        while h:
            c,u=heapq.heappop(h)
            if c>D[u]: continue
            if u==t: break
            for q,pas in g.steps(b,u,k,frozen):
                if q in frozen: continue
                w=c+1+6*sum(1 for x in pas+(q,) if b[x] and x!=s)
                if w<D.get(q,1e9):
                    n=list(b);n[q]=n[s];
                    if q!=s: n[s]=None
                    if not(R.king_safe(n,0) and R.king_safe(n,1)): continue
                    D[q]=w;pre[q]=(u,pas);heapq.heappush(h,(w,q))
        if t not in D: raise Stuck('no path')
        q=t;segs=[]
        while q!=s: u,pas=pre[q];segs.append((u,pas,q));q=u
        return segs[::-1]
    def evac(g,o,avoid,depth,rng):
        """move the man on o to some empty square outside avoid"""
        if depth>5: raise Stuck('depth')
        if g.b[o][1] in 'PK': raise Stuck('pawn')
        k=g.b[o][1];b=g.b;block={s for s in range(64) if b[s] and s!=o}|g.res();seen={o:None};q=deque([o]);goal=None
        while q and goal is None:
            u=q.popleft();L=list(g.steps(b,u,k,block));rng.shuffle(L)
            for t,_ in L:
                if t in seen or t in block or not g.safe_at(b,o,t): continue
                seen[t]=u;q.append(t)
                if t not in avoid and t not in g.forbid: goal=t;break
        if goal is not None:
            P=[goal]
            while seen[P[-1]] is not None: P.append(seen[P[-1]])
            P=P[::-1]
            for x,y in zip(P,P[1:]): g.do(b[o][0],x,y)
            return
        # move a neighbour away first
        L=[]
        for t,pas in g.steps(b,o,k,set(g.hard)|g.res()|g.pawns()):
            blk=[x for x in pas+(t,) if b[x]]
            if blk and t not in g.hard and t not in g.res() and all(x not in avoid or x==t for x in blk): L.append((len(blk),rng.random(),t,blk))
        L.sort()
        for n,_,t,blk in L[:6]:
            try:
                for x in blk:
                    if g.b[x]: g.evac(x,avoid|{o,t}|set(blk),depth+1,rng)
                return g.evac(o,avoid,depth+1,rng)
            except Stuck: continue
        raise Stuck('evac')
    def bring(g,s,t,frozen,rng):
        for it in range(60):
            if s==t: return
            segs=g.path(s,t,frozen|g.res());u,pas,q=segs[0];onpath={x for a,pp,z in segs for x in pp+(z,)}|{s}
            blk=[x for x in pas+(q,) if g.b[x]]
            if blk:
                h=g.hard;g.hard=h|{s}|frozen
                try: g.evac(blk[-1] if rng.random()<.5 else blk[0],onpath|frozen,0,rng)
                finally: g.hard=h
                continue
            g.do(g.b[s][0],s,q);s=q
        raise Stuck('bring')
def opening(case,flip,kindsW,kindsB,rng):
    """schedule `case` (sched1.pkl) with the promoted kinds given as lists; flip: exchange of colours and ranks"""
    ops,bfin,T=SCH[case]
    if flip:
        F=lambda s:s^56 if s is not None and s>=0 else s
        ops=[(o[0],1-o[1],F(o[2]),F(o[3]))+tuple(o[4:]) if len(o)>=4 else (o[0],1-o[1])+tuple(o[2:]) for o in ops];T=[tuple(F(x) for x in T[1]),tuple(F(x) for x in T[0])]
    g=G();g.T=[(sq('g1'),sq('f3')),(sq('g8'),sq('f6'))];g.hard=set()
    pro=[[],[]]
    for i,o in enumerate(ops):
        if o[0]=='m' and o[4]: pro[o[1]].append((i,(o[3]%8+o[3]//8)%2,o[4]))
    kind={}
    for c,ks in ((0,list(kindsW)),(1,list(kindsB))):
        slots=pro[c][:]
        if len(slots)!=len(ks): raise Stuck('slots')
        for col in (0,1):
            for k in [k for k in ks if k==('d' if col==0 else 'l')]:
                j=next((j for j,z in enumerate(slots) if z[1]==col and z[2]==1),None)
                if j is None: raise Stuck('bishop slot')
                kind[slots.pop(j)[0]]='B'
        rest=[k for k in ks if k in 'QRN']
        for z,k in zip(slots,rest): kind[z[0]]=k
    for i,o in enumerate(ops):
        if o[0]=='m': g.do(o[1],o[2],o[3],kind[i] if o[4] else None)
        elif o[0]=='settle': g.settle(o[1])
        elif o[0]=='tempo': g.T[o[1]]=(o[2],o[3])
        else:
            _,c,s,t,_k=o;k=g.b[s][1];b=g.b;own=g.T[c];block={z for z in range(64) if b[z] and z!=s}|g.res()-({s} if own and own[0]==s else set())
            # the squares of the own old tempo pair are free once the man leaves for good
            if own and own[0]==s: block-=set(own);g.T[c]=None
            seen={s:None};q=deque([s])
            while q and t not in seen:
                u=q.popleft()
                for z,_ in g.steps(b,u,k,block):
                    if z not in seen and z not in block and g.safe_at(b,s,z): seen[z]=u;q.append(z)
            P=[t]
            while seen[P[-1]] is not None: P.append(seen[P[-1]])
            P=P[::-1]
            for a,z in zip(P,P[1:]): g.do(c,a,z)
    g.T=[tuple(T[0]),tuple(T[1])];return g
