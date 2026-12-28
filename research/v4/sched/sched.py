"""Explicit schedule: initial position -> kings a1,a8, no pawns, 28 men, 12 promoted men of UNKNOWN kinds (W), for every number x of white captures.
Every step is checked for all four kinds of the moved unknown man, and all other unknown men are treated as queen+knight when attacks on kings are tested.
Tempo men: a man that toggles between u and v; both squares count as blocked for moves, as possibly empty for lines, and as possible origin of attacks."""
import random,sys,pickle
def sq(s): return (int(s[1])-1)*8+ord(s[0])-97
def nm(s): return 'abcdefgh'[s%8]+str(s//8+1)
ORT=[(1,0),(-1,0),(0,1),(0,-1)];DIA=[(1,1),(1,-1),(-1,1),(-1,-1)];KN=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def ray(s,d):
    x,y=s%8,s//8;r=[]
    while True:
        x+=d[0];y+=d[1]
        if not(0<=x<8 and 0<=y<8): return r
        r.append(y*8+x)
RAY={(s,d):ray(s,d) for s in range(64) for d in ORT+DIA}
KNT=[[ (s//8+dy)*8+s%8+dx for dx,dy in KN if 0<=s%8+dx<8 and 0<=s//8+dy<8] for s in range(64)]
KG=[[ (s//8+dy)*8+s%8+dx for dx,dy in ORT+DIA if 0<=s%8+dx<8 and 0<=s//8+dy<8] for s in range(64)]
class Fail(Exception): pass
class St:
    def __init__(S,rng):
        S.b={};S.rng=rng
        for i,k in enumerate('RNBQKBNR'): S.b[i]=(0,k);S.b[56+i]=(1,k);S.b[8+i]=(0,'P');S.b[48+i]=(1,'P')
        S.T=[(sq('g1'),sq('f3')),(sq('g8'),sq('f6'))]  # (u,v), the man is listed on u in S.b
        S.ops=[];S.n=0
    def copy(S):
        R=St.__new__(St);R.b=dict(S.b);R.T=list(S.T);R.ops=list(S.ops);R.rng=S.rng;return R
    def K(S,c): return next(s for s,m in S.b.items() if m==(c,'K'))
    def attacked(S,t,by,b=None):
        """can square t be attacked by colour `by` in some state of the tempo men / for some kinds of W?"""
        b=S.b if b is None else b; soft={S.T[0][0],S.T[0][1],S.T[1][0],S.T[1][1]}; extra={S.T[c][1]:b[S.T[c][0]] for c in (0,1) if S.T[c][0] in b}
        def man(s): return b.get(s) or extra.get(s)
        for s in KNT[t]:
            m=man(s)
            if m and m[0]==by and m[1] in 'NWV': return True
        for s in KG[t]:
            m=man(s)
            if m and m==(by,'K'): return True
        for dx in (-1,1):
            x,y=t%8+dx,t//8+(-1 if by==0 else 1)
            if 0<=x<8 and 0<=y<8 and b.get(y*8+x)==(by,'P'): return True
        for D,ks in ((ORT,'RQWV'),(DIA,'BQWV')):
            for d in D:
                for s in RAY[t,d]:
                    m=man(s)
                    if not m: continue
                    if m[0]==by and m[1] in ks: return True
                    if s in soft: continue
                    break
        return False
    def safe(S,b): return not S.attacked(next(s for s,m in b.items() if m==(0,'K')),1,b) and not S.attacked(next(s for s,m in b.items() if m==(1,'K')),0,b)
    def blocked(S,s): return s in S.b or s in S.T[0] or s in S.T[1]
    def m(S,fr,to,promo=None):
        fr,to=sq(fr) if isinstance(fr,str) else fr,sq(to) if isinstance(to,str) else to
        c,k=S.b[fr]
        if k=='P':
            f=1 if c==0 else -1
            if to%8==fr%8:
                p=[fr+8*f] if to==fr+8*f else [fr+8*f,fr+16*f]
                if to not in(fr+8*f,fr+16*f) or (len(p)==2 and fr//8!=(1 if c==0 else 6)): raise Fail('pawn geometry')
                if any(S.blocked(q) for q in p): raise Fail('pawn blocked %s-%s'%(nm(fr),nm(to)))
            else:
                if to not in(fr+8*f+1,fr+8*f-1) or S.b.get(to)!=(1-c,'P'): raise Fail('pawn capture')
            if (to//8 in(0,7))!=bool(promo): raise Fail('promotion')
        else:
            if S.blocked(to): raise Fail('occupied')
            if k=='K':
                if to not in KG[fr]: raise Fail('king step')
            else: raise Fail('use go')
        nb=dict(S.b);del nb[fr];nb[to]=(c,('V' if promo==2 else 'W') if promo else k)
        if not S.safe(nb): raise Fail('check after %s-%s'%(nm(fr),nm(to)))
        S.b=nb;S.ops.append(('m',c,fr,to,(2 if promo==2 else 1) if promo else 0))
    def reach(S,s,kind):
        """squares reachable by single safe moves with all other men fixed; returns predecessor map"""
        c=S.b[s][0];base=dict(S.b);del base[s];pre={s:None};q=[s]
        for u in q:
            nxt=[]
            if kind=='N': nxt=[t for t in KNT[u]]
            for D,ks in ((ORT,'RQ'),(DIA,'BQ')):
                if kind in ks:
                    for d in D:
                        for t in RAY[u,d]:
                            if t in base or t in S.T[0] or t in S.T[1]: break
                            nxt.append(t)
            for t in nxt:
                if t in pre or t in base or t in S.T[0] or t in S.T[1]: continue
                base[t]=(c,kind);ok=S.safe(base);del base[t]
                if ok: pre[t]=u;q.append(t)
        return pre
    def go(S,s,targets):
        """move the man on s (known kind, or W with every kind) to one of the targets"""
        s=sq(s) if isinstance(s,str) else s;c,k=S.b[s]
        own=[i for i in (0,1) if S.T[i]==(s,s)]
        if own: S.T[own[0]]=(-1,-1)
        if s in targets: return s
        targets=[t for t in targets if not S.blocked(t)]
        if k in 'WV': P={x:S.reach(s,x) for x in ('QRBN' if k=='W' else 'QRN')}; good=[t for t in targets if (t%8+t//8)%2==(s%8+s//8)%2 and all(t in P[x] for x in P)]
        else: P={k:S.reach(s,k)};good=[t for t in targets if t in P[k]]
        S.rng.shuffle(good) if not isinstance(targets,tuple) else None
        for t in good:
            nb=dict(S.b);del nb[s];nb[t]=(c,k)
            if S.safe(nb):
                S.b=nb;S.ops.append(('g',c,s,t,k));return t
        raise Fail('no target for %s %s'%(k,nm(s)))
    def change(S,c,old,u,v,targets):
        """New tempo pair (u,v) for colour c. Only c makes useful moves here, the other side toggles.
        old given: the old tempo man goes to `targets` and the man on u takes over. old None: the old tempo man itself goes to u."""
        o=S.T[c][0];S.ops.append(('settle',c)+S.T[c]);S.T[c]=(o,o)
        if old is None: S.go(o,(u,))
        else: S.T[c]=(u,u);S.go(o,targets)
        if S.b[u]!=(c,'R') or v not in KG[u] or S.blocked(v): raise Fail('tempo man')
        S.T[c]=(u,v)
        if not S.safe(S.b): raise Fail('tempo check')
        S.ops.append(('tempo',c,u,v))
F=lambda fs,rs:[ (r-1)*8+ord(f)-97 for f in fs for r in rs]
def show(S):
    r='\n'
    for y in range(7,-1,-1):
        for x in range(8):
            m=S.b.get(y*8+x);r+='.' if not m else (m[1] if m[0]==0 else m[1].lower())
        r+='\n'
    return r
def pair(S,om,be,WD,store,hook=None):
    o,b=om,be
    S.m(b+'2',b+'4');S.m(o+'7',o+'5')
    if WD:
        S.m(b+'4',o+'5');S.m(o+'2',o+'4');S.m(b+'7',b+'5');hook and hook()
        for r in (5,4,3): S.m(b+str(r),b+str(r-1))
        S.m(b+'2',b+'1',1);S.go(b+'1',store())
        S.m(o+'5',o+'6');S.m(o+'6',o+'7');S.m(o+'7',o+'8',1);S.go(o+'8',store())
        for r in (4,5,6): S.m(o+str(r),o+str(r+1))
        S.m(o+'7',o+'8',1);S.go(o+'8',store())
    else:
        S.m(o+'5',b+'4');S.m(b+'7',b+'5');hook and hook();S.m(o+'2',o+'4')
        for r in (4,5,6): S.m(o+str(r),o+str(r+1))
        S.m(o+'7',o+'8',1);S.go(o+'8',store())
        for r in (4,3): S.m(b+str(r),b+str(r-1))
        S.m(b+'2',b+'1',1);S.go(b+'1',store())
        for r in (5,4,3): S.m(b+str(r),b+str(r-1))
        S.m(b+'2',b+'1',1);S.go(b+'1',store())
mid=F('cdefgh',(3,4,5,6));allst=lambda files: F(files,(3,4,5,6))
def st1(): return [t for t in mid if t not in (sq('f3'),sq('f6'))]
def find(S,c,k,ex=()): return [s for s,m in S.b.items() if m==(c,k) and s not in ex and s not in S.T[c]]
def clear(S,files,ranks,to):
    for t in F(files,ranks):
        if t in S.b and S.b[t][1] not in 'PK' and t not in S.T[0]+S.T[1]: S.go(t,to())
def ph1(S,WD):
    """pair 1: files a (black goes down), b (white goes up); kings at home behind their own men"""
    S.go('b8',st1());S.m('a2','a4');S.go('a1',[sq('a3')]);S.go('a3',st1());S.m('b7','b5')
    if WD[0]:
        S.m('a4','b5');S.m('b2','b4');S.m('a7','a5')
        for r in (5,4,3): S.m('a%d'%r,'a%d'%(r-1))
        S.m('a2','a1',1);S.go('a1',st1());S.m('b5','b6');S.m('b6','b7');S.m('b7','b8',1);S.go('b8',st1())
        for r in (4,5,6): S.m('b%d'%r,'b%d'%(r+1))
        S.m('b7','b8',1);S.go('b8',st1())
    else:
        S.m('b5','a4');S.m('a7','a5');S.m('b2','b4')
        for r in (4,5,6): S.m('b%d'%r,'b%d'%(r+1))
        S.m('b7','b8',1);S.go('b8',st1())
        for r in (4,3): S.m('a%d'%r,'a%d'%(r-1))
        S.m('a2','a1',1);S.go('a1',st1())
        for r in (5,4,3): S.m('a%d'%r,'a%d'%(r-1))
        S.m('a2','a1',1);S.go('a1',st1())
def ph2(S,WD):
    """queens and bishops c1, c8 out, kings walk to a1 and a8 and are enclosed"""
    ab=allst('ab');S.go('c1',[sq('a3')]);S.go('d1',st1()+F('ab',(4,5)));S.go('a3',[sq('b2')])
    r=[s for s in find(S,0,'R') if s!=sq('h1')][0];S.go(r,[sq('a2')]);S.go('b1',st1()+ab)
    S.go('c8',[sq('a6')]);S.go('d8',st1()+F('ab',(4,5)));S.go('a6',[sq('b7')]);S.go('a8',[sq('a7')])
    for p in ('e1','d1'),('d1','c1'),('c1','b1'),('b1','a1'): S.m(*p)
    for p in ('e8','d8'),('d8','c8'),('c8','b8'),('b8','a8'): S.m(*p)
    n=find(S,0,'N')[0];S.go(n,[sq('b1')]);n=find(S,1,'N')[0];S.go(n,[sq('b8')])
def ph3(S,WD):
    """new tempo men: rooks h1/g1 and h8/g8; pair 2: c up, d down"""
    for c,o,u,v in ((0,'g1','h1','g1'),(1,'g8','h8','g8')): S.change(c,sq(o),sq(u),sq(v),allst('ab')+allst('efgh'))
    keep=lambda: allst('ab')+allst('efgh')
    clear(S,'cd',(1,3,4,5,6,8),keep);pair(S,'c','d',WD[1],keep)
def ph4(S,WD):
    """pair 3: f up, e down; the bishops f1, f8 leave"""
    keep3=lambda: allst('abcd')+F('cd',(1,2,7,8))+allst('gh')
    clear(S,'ef',(3,4,5,6),keep3)
    pair(S,'f','e',WD[2],keep3,hook=lambda: (S.go('f8',keep3()),S.go('f1',keep3())))
def ph5(S,WD):
    """tempo men to d1/c1, d8/c8; pair 4: g up, h down; tempo men back to h1/g1, h8/g8"""
    keep4=lambda: allst('abcdef')+F('cdef',(2,7))+F('ef',(1,8))
    clear(S,'cd',(1,8),keep4);clear(S,'gh',(3,4,5,6),keep4)
    for c,u,v in ((0,'d1','c1'),(1,'d8','c8')): S.change(c,None,sq(u),sq(v),None)
    pair(S,'g','h',WD[3],keep4)
    fin=lambda: allst('cdef')+F('cdef',(2,7))
    clear(S,'gh',(1,8),fin)
    for c,u,v in ((0,'h1','g1'),(1,'h8','g8')): S.change(c,None,sq(u),sq(v),None)
def schedule(x,rng,tries=400,verbose=True):
    import copy
    S=St(rng);WD=[i<x for i in range(4)];ph=[ph1,ph2,ph3,ph4,ph5];saved=[S.copy()];cnt=[0]*5;i=0;H={}
    while i<5:
        S=saved[i].copy();S.rng=rng
        try: ph[i](S,WD);saved=saved[:i+1]+[S];cnt[i]=0;i+=1
        except Fail as e:
            H[(i,str(e))]=H.get((i,str(e)),0)+1;cnt[i]+=1
            if cnt[i]>=tries:
                cnt[i]=0;i=max(0,i-1)
                if sum(H.values())>20000: raise Fail(str(sorted(H.items(),key=lambda z:-z[1])[:8]))
    return saved[-1],WD
if __name__=='__main__':
    for x in range(5):
        S,WD=schedule(x,random.Random(x));print(x,len(S.ops),show(S));pickle.dump((x,S.ops,S.b,S.T),open('sched%d.pkl'%x,'wb'))
