# Find a game from the initial position to the base position of a configuration.
import sys, random, collections
from gen import parse, sources, KN, CN, N,B,R,Q,P
K=5; DBG=0
ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)];RD=[(1,0),(-1,0),(0,1),(0,-1)];BD=[(1,1),(1,-1),(-1,1),(-1,-1)];AD=RD+BD
def sh(s,d):
    x,y=s%8+d[0],s//8+d[1]
    return 8*y+x if 0<=x<8 and 0<=y<8 else None
def attacked(b,c,t):
    for d in ND:
        s=sh(t,d)
        if s is not None and b.get(s)==(c,N): return True
    for d in AD:
        s=sh(t,d)
        if s is not None and b.get(s)==(c,K): return True
        while s is not None and s not in b: s=sh(s,d)
        if s is not None and b[s][0]==c and b[s][1] in ((Q,R) if d in RD else (Q,B)): return True
    f=-1 if c==0 else 1
    for dx in (1,-1):
        s=sh(t,(dx,f))
        if s is not None and b.get(s)==(c,P): return True
    return False
def calm(b):
    for s,(c,k) in b.items():
        if k==K and attacked(b,1-c,s): return False
    return True
def quiet(b,s):
    c,k=b[s]
    if k==P:
        t=sh(s,(0,1 if c==0 else -1)); return [t] if t not in b else []
    out=[]
    for d in (ND if k==N else RD if k==R else BD if k==B else AD):
        t=sh(s,d)
        while t is not None and t not in b:
            out.append(t)
            if k in (N,K): break
            t=sh(t,d)
    return out
def initial():
    b={}
    for x,k in enumerate([R,N,B,Q,K,B,N,R]): b[x]=(0,k);b[56+x]=(1,k);b[8+x]=(0,P);b[48+x]=(1,P)
    return b
def show(b):
    for y in range(7,-1,-1): print(''.join('.' if 8*y+x not in b else ('NBRQPK' if b[8*y+x][0]==0 else 'nbrqpk')[b[8*y+x][1]] for x in range(8)))
def sq(n): return 'abcdefgh'.index(n[0])+8*(int(n[1])-1)
class G:
    def __init__(s): s.b=initial(); s.turn=0; s.ms=[]; s.lock=set()
    def do(s,x,y,pr=None):
        c,k=s.b[x]; assert c==s.turn; del s.b[x]; s.b[y]=(c,k if pr is None else pr); s.ms.append((x,y,pr)); s.turn^=1
    def tempo(s,rng,avoid,free=False):
        # a quiet move of the side to move by a man (no pawn, no king) that does not disturb `avoid`
        opts=[]
        for x,(c,k) in list(s.b.items()):
            if c!=s.turn or k in (P,K) : continue
            if x in s.lock and x not in s.tm[c]: continue
            for y in quiet(s.b,x):
                if y in avoid: continue
                if x in s.lock and y not in s.tm[c]: continue
                b=dict(s.b); b[y]=b.pop(x)
                if calm(b): opts.append((0 if free or x in s.tm[c] and y in s.tm[c] else 1 if k==N else 2,rng.random(),x,y))
        if not opts: return False
        _,_,x,y=min(opts)
        if x in s.lock: s.lock.discard(x); s.lock.add(y)
        s.do(x,y); return True
    def path(s,x,goal,avoid,prk):
        # search with the other men fixed; every position on the way has no attacked king
        c=s.b[x][0]; base=dict(s.b); k0=s.b[x][1]; del base[x]; pr={(x,k0):None}; q=collections.deque([(x,k0)])
        while q:
            u=q.popleft()
            if u[0] in goal and (k0!=P or prk is None or u[1]!=P):
                p=[]
                while pr[u] is not None: p.append(u); u=pr[u]
                return p[::-1]
            b=dict(base); b[u[0]]=(c,u[1])
            for y in quiet(b,u[0]):
                if y in avoid: continue
                kk=u[1]
                if kk==P and y//8 in (0,7):
                    if prk is None: continue
                    kk=prk
                if (y,kk) in pr: continue
                b2=dict(base); b2[y]=(c,kk)
                if calm(b2): pr[(y,kk)]=u; q.append((y,kk))
        return None
    def go(s,x,goal,rng,avoid=frozenset(),prk=None):
        """bring the man on x to one of the squares goal"""
        for _ in range(60):
            if x in goal and (prk is None or s.b[x][1]!=P): return x
            p=s.path(x,goal,avoid,prk)
            if p is None: return None
            y,k=p[0]; c=s.b[x][0]
            if s.turn!=c:
                if not s.tempo(rng,set(u for u,_ in p)|{x}|set(goal)): return None
                continue
            s.do(x,y,k if k!=s.b[x][1] else None); x=y
        return None
def attempt(c,seed):
    rng=random.Random(seed); S,Z=sources(c); g=G(); g.tm=[set(c['tw']),set(c['tb'])]
    wf=collections.Counter(s%8 for s in c['wo']); bf=collections.Counter(s%8 for s in c['bo'])
    caps=[]; fr={}
    for a in (0,2,4,6):
        w2=[f for f in (a,a+1) if wf.get(f)==2]
        if w2: f=w2[0]; caps.append((0,(a+a+1)-f,f)) # white pawn from the other file takes on f
        else: f=[f for f in (a,a+1) if bf.get(f)==2][0]; caps.append((1,(a+a+1)-f,f))
    w=[x for x in caps if x[0]==0]; bl=[x for x in caps if x[0]==1]; rng.shuffle(w); rng.shuffle(bl)
    (_,a1,f1),(_,a2,f2)=w; (_,a3,f3),(_,a4,f4)=bl
    seq=[(8+a1,24+a1),(48+f1,32+f1),(24+a1,32+f1),(48+f2,32+f2),(8+a2,24+a2),(48+a3,32+a3),(24+a2,32+f2),(48+a4,32+a4),(8+f3,24+f3),(32+a3,24+f3),(8+f4,24+f4),(32+a4,24+f4)]
    for x,y in seq:
        g.do(x,y)
        if not calm(g.b): return None
    # early promotions
    pb=(0,1) if c['bk']%8<4 else (6,7); pw=(0,1) if c['wk']%8<4 else (6,7); we=[f for f in pb if f not in bf][0]; be=[f for f in pw if f not in wf][0]
    # targets
    need=[[],[]] # (kind,square)
    for (s,col,k,_,_,_) in S:
        if k!=P: need[col].append((k,s))
    # tempo rooks first
    allt={s[0] for s in S}|c['near']|g.tm[0]|g.tm[1]
    def place(x,goal,prk=None,avoid=frozenset()):
        y=g.go(x,goal,rng,avoid,prk)
        if y is None: return False
        g.lock.add(y); return True
    def men(col,k): return [x for x,v in g.b.items() if v==(col,k) and x not in g.lock]
    def scram(n):
        for _ in range(n): g.tempo(rng,g.tm[0]|g.tm[1],True)
    def push():
        col=g.turn; T=c['wo'] if col==0 else c['bo']; o=[]
        for x in men(col,P):
            tg=[t for t in T if t%8==x%8]; y=x+(8 if col==0 else -8)
            if not tg or y in g.b: continue
            same=sorted(z for z in men(col,P) if z%8==x%8)
            front=(max(tg) if col==0 else min(tg)) if x==(same[-1] if col==0 else same[0]) else (min(tg) if col==0 else max(tg))
            if (x>=front if col==0 else x<=front): continue
            if pri2 and y//8 in (1,6): continue
            b=dict(g.b); b[y]=b.pop(x)
            if calm(b): o.append((x,y))
        if o: g.do(*rng.choice(o))
    pri2=True
    # tasks: kings, box men, stock
    tasks=[(0,K,c['wk']),(1,K,c['bk'])]
    tasks+=[(0,-1,we),(1,-1,be)]+[(col,k,s) for col in (0,1) for k,s in need[col]]
    tasks+=[(0,P,s) for s in c['wo']]+[(1,P,s) for s in c['bo']]
    tasks+=[(0,'t',0),(1,'t',0)]
    def light(s): return (s%8+s//8)%2
    pri=lambda t:(0 if t[1]==-1 else 10 if t[1]==K else 30)
    todo=sorted(tasks,key=lambda t:pri(t)+rng.random()*5)
    for rnd in range(400):
        if not todo: break
        if len(g.ms)>700: break
        st=min(pri(t) for t in todo); cand=[t for t in todo if pri(t)==st]; tk=rng.choice(cand); todo.remove(tk); col,k,s=tk; ok=False
        if k=='t':
            for x in men(col,R):
                if any(y in g.b for y in g.tm[col] if y!=x): break
                if place(x,g.tm[col]): ok=True;break
            if not ok:
                for y in g.tm[col]:
                    if y in g.b and y not in g.lock and g.b[y][1] not in (P,K): g.go(y,set(range(64))-allt,rng)
        elif k==-1:
            x=[x for x,v in g.b.items() if v==(col,P) and x%8==s]
            if not x: continue
            x=x[0]
            free=set(range(64))-allt
            ok=g.go(x,free,rng,frozenset(),Q) is not None
        else:
            occ=g.b.get(s)
            if k==P:
                al=sorted((x for x,v in g.b.items() if v==(col,P) and x%8==s%8),reverse=(col==0)); tg=sorted((t for t in (c['wo'] if col==0 else c['bo']) if t%8==s%8),reverse=(col==0))
                good=al[tg.index(s)]==s
            else: good=True
            if occ==(col,k) and s not in g.lock and good: g.lock.add(s); ok=True
            elif occ is not None:
                if occ[1] not in (P,) and s not in g.lock: g.go(s,set(range(64))-allt,rng)
            else:
                xs=men(col,k)
                if k==P:
                    al=sorted((x for x,v in g.b.items() if v==(col,P) and x%8==s%8),reverse=(col==0)); tg=sorted((t for t in (c['wo'] if col==0 else c['bo']) if t%8==s%8),reverse=(col==0))
                    xs=[x for x in xs if x==al[tg.index(s)]]
                if k==B: xs=[x for x in xs if light(x)==light(s)]
                if k==P: xs=xs[:1]
                else: rng.shuffle(xs)
                for x in xs:
                    if place(x,{s}): ok=True;break
        if not ok: todo.insert(min(len(todo),rng.randrange(1,9)),tk); 
        if not ok and rng.random()<.6: scram(1); push()
    if todo:
        if DBG and len(todo)<9: (print("left",todo,len(g.ms)),show(g.b))
        return None
    return g
def target(c):
    S,Z=sources(c); b={s[0]:(s[1],s[2]) for s in S}
    b.update({c['wk']:(0,K),c['bk']:(1,K)}); return b
def find(c,n=400):
    best=None
    for seed in range(n):
        g=attempt(c,seed)
        if g is None: continue
        b=dict(g.b); wt=[x for x in c['tw'] if b.get(x)==(0,R)]; tb=[x for x in c['tb'] if b.get(x)==(1,R)]
        if len(wt)!=1 or len(tb)!=1: continue
        del b[wt[0]]; del b[tb[0]]
        if b!=target(c): continue
        if best is None or len(g.ms)<len(best[0]): best=(g.ms,wt[0],tb[0],g.turn); print(seed,len(g.ms),flush=True)
    return best
def image(c,f,r):
    """the configuration of an image: f reflects left and right, r reverses the ranks and exchanges the colours"""
    sq=lambda z:8*((7-z//8) if r else z//8)+((7-z%8) if f else z%8)
    w={'tw':tuple(map(sq,c['tw'])),'tb':tuple(map(sq,c['tb'])),'wo':[sq(x) for x in c['wo']],'bo':[sq(x) for x in c['bo']]}
    if r: w['tw'],w['tb'],w['wo'],w['bo']=w['tb'],w['tw'],w['bo'],w['wo']
    w['orig']=[((1-a) if r else a,[(k,sq(s)) for k,s in ch]) for a,ch in c['orig']]
    wk,bk=sq(7),sq(56)
    if r: wk,bk=bk,wk
    w['wk'],w['bk']=wk,bk; w['near']={sq(z) for z in (6,7,14,15,48,49,56,57)}; w['sq']=sq
    return w

if __name__=='__main__':
    lines=[l for f in sys.argv[2:] for l in open(f)]; line=max(lines,key=lambda l:float(l.split()[0])); c=parse(line)
    for f in (0,1):
        for r in (0,1): print(f,r,(find(image(c,f,r),int(sys.argv[1])) or [None])[1:])
