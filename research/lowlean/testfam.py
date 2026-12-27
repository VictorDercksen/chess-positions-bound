# Random members of the proved family, read from the generated Lean files: explicit games from the
# initial position, replayed with the independent rules of tracks/lower/rules.py.   testfam.py N seed
import sys, re, glob, random
sys.path.insert(0,'/home/claude/r3/tracks/lower'); import rules
D='/home/claude/wt-low/ChessBound/'
A='0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+-'; AI={c:i for i,c in enumerate(A)}
def num(s):
    s=s.strip()
    m=re.match(r'b64% "(.*)"',s)
    if m:
        b=''.join(format(AI[c],'06b') for c in m.group(1)); return int(b,2)
    m=re.match(r'(\d+) \+ (\d+) <<< 32',s)
    if m: return int(m.group(1))+(int(m.group(2))<<32)
    m=re.match(r'(\d+) <<< 32',s)
    return int(m.group(1))<<32 if m else int(s)
KN={'knight':'N','bishop':'B','rook':'R','queen':'Q','pawn':'P','king':'K'}; CN={'white':0,'black':1}
data=open(D+'LowData.lean').read(); T=list(map(int,re.search(r'def T : Tmp := ⟨(.*?)⟩',data).group(1).split(',')))
K={}
for m in re.finditer(r'def K(\d+) : List Tok := \[(.*?)\]\n',data,re.S):
    K[int(m.group(1))]={int(a):(int(b),(CN[c],KN[k])) for a,b,c,k in re.findall(r'⟨(\d+), (\d+), ⟨\.(\w+), \.(\w+)⟩⟩',m.group(2))}
order={int(a):int(b) for a,b in re.findall(r'def l(\d+) : List Sq := (\d+) :: ',data)}; L=len(order)
G='\n'.join(open(f).read() for f in glob.glob(D+'LowG[0-9]*.lean'))
V={int(a):num(b) for a,b in re.findall(r'def V(\d+) : Nat :=\s+(.*)\n',G)}; E={int(a):num(b) for a,b in re.findall(r'def E(\d+) : Nat :=\s+(.*)\n',G)}
def hops(t): return [(int(a),int(b),int(c),list(map(int,p.split(',')))) for a,b,c,p in re.findall(r'⟨(\d+), (\d+), (\d+), \[([\d, ]+)\]⟩',t)]
gs={}
for m in re.finditer(r'def g(\d+) : List \(Piece × List Hop\) := \[(.*?)\]\n\n',G,re.S):
    parts=re.split(r'\(⟨\.(\w+), \.(\w+)⟩, \[',m.group(2)); gs[int(m.group(1))]=[((CN[parts[i]],KN[parts[i+1]]),hops(parts[i+2])) for i in range(1,len(parts),3)]
mv={int(m.group(1)):hops(m.group(2)) for m in re.finditer(r'def m(\d+) : List Hop := \[(.*?)\]\n\n',G,re.S)}
lev={}
for i in range(L):
    b=re.search(r'theorem r%d : .*?r%d\'?(?: \(by decide \+kernel\))?\n'%(i,i+1),G,re.S).group(0)
    f=lambda n: int(re.search(r'\(%s := (\d+)\)'%n,b).group(1))
    k0=int(re.search(r'T K(\d+) l',b).group(1)); k1=re.search(r"K' := K(\d+)",b)
    lev[i]=dict(M=f('M'),ow=f('ow'),n=f('n'),K=k0,K1=int(k1.group(1)) if k1 else k0,r=f('r') if k1 else None)
B=lambda x,w,p:(x>>(w*p))&((1<<w)-1)
def sq(f,r,z): return 8*((7-z//8) if r else z//8)+((7-z%8) if f else z%8)
op={}
for h,(f,r) in zip('ABCD',((0,0),(0,1),(1,0),(1,1))):
    t=open(D+'LowOpen%s.lean'%h).read(); ms=[]
    for s in re.findall(r'\(l := \[(.*?)\]\)',t,re.S): ms+= [(int(a),int(b),None if p=='none' else KN[p.split('.')[1]]) for a,b,p in re.findall(r'⟨(\d+), (\d+), (none|some \.\w+)⟩',s)]
    op[h]=(f,r,ms)
b=[None]*64
for x,k in enumerate('RNBQKBNR'): b[x]=(0,k);b[56+x]=(1,k);b[8+x]=(0,'P');b[48+x]=(1,'P')
P0=(tuple(b),0,frozenset({('k',0),('q',0),('k',1),('q',1)}),None)
def go(p,x,y,k):
    m=(x,y,k); assert m in set(rules.pseudo(p)),(m,p); q=rules.apply(p,m); assert rules.king_safe(q[0],p[1]); return q
rng=random.Random(int(sys.argv[2])); N=int(sys.argv[1]); seen=set(); plies=[]; dist={}
print('levels',L,'number at the root',B(V[0],144,0)>>32,'times 4')
for trial in range(N):
    h=rng.choice('ABCD'); f,r,ms=op[h]; S=lambda z:sq(f,r,z); C=lambda c:c^r
    p=P0; cnt=0
    for x,y,k in ms: p=go(p,x,y,k); cnt+=1
    tw=[S(T[0]),S(T[1])]; tb=[S(T[2]),S(T[3])]
    def man(p,c,x,y,k):
        global cnt
        if p[1]!=c:
            t=tw if p[1]==C(0) else tb; a=[z for z in t if p[0][z]==(p[1],'R')][0]; p=go(p,a,[z for z in t if z!=a][0],None); cnt+=1
        cnt+=1; return go(p,x,y,k)
    def path(p,c,x,pa,K_):
        for y in pa:
            k=p[0][S(x)][1]; last=k=='P' and S(y)//8 in (0,7); p=man(p,C(c),S(x),S(y),K_ if last else None); x=y
        return p
    ix=0; want={}
    for i in range(L):
        d=lev[i]; e=B(V[i],144,ix); U=e&0xffffffff; v=e>>32; gg=gs[i]; we=12+18*len(gg); ed=B(E[i],we,ix); nx=V.get(i+1,8<<32); t=order[i]
        look=lambda q,key:(lambda z:(z>>32) if z&0xffffffff==key else 0)(B(nx,144,q))
        box=t in (6,14,15,48,49,57); opts=[]; moved=None; K1=K[d['K1']]
        if U&d['ow']:
            if d['r'] is not None:
                for hp in mv[i]:
                    if U&(hp[1]|1<<d['r'])==1<<d['r']: moved=hp;break
            if moved is None: key=(U&~d['ow'])&d['M']; opts=[(look(ed&4095,key),ed&4095,None)]
        if not opts:
            if not box: opts=[(look(ed&4095,U&d['M']),ed&4095,None)]
            x=ed>>12
            for a,hs in gg:
                c=x&0x3ffff; x>>=18
                if c:
                    hp=hs[c%64-1]
                    if U&(hp[1]|hp[2]|1<<hp[0])==hp[2]|1<<hp[0]: opts.append((look(c>>6,(U^(1<<hp[0]))&d['M']),c>>6,(a,hp)))
        tot=sum(o[0] for o in opts); assert v<=tot; u=rng.randrange(tot)
        for o in opts:
            if u<o[0]: break
            u-=o[0]
        if moved: pos,mn=K[d['K']][d['r']]; p=path(p,mn[0],pos,moved[3],None); assert p[0][S(t)] is None
        if o[2]: a,hp=o[2]; pos,mn=K1[hp[0]]; p=path(p,mn[0],pos,hp[3],a[1]); assert p[0][S(t)]==(C(a[0]),a[1])
        want[S(t)]=p[0][S(t)]; ix=o[1]
    # any of the eight end states
    for _ in range(rng.randrange(4)):
        t=tw if p[1]==C(0) else tb; a=[z for z in t if p[0][z]==(p[1],'R')][0]; p=go(p,a,[z for z in t if z!=a][0],None); cnt+=1
    assert all(p[0][z]==w for z,w in want.items()) and not p[2] and p[3] is None and sum(x is not None for x in p[0])==28
    seen.add(p); plies.append(cnt); dist[h]=dist.get(h,0)+1
print('members',N,'distinct',len(seen),'plies',min(plies),max(plies),'images',dist)
print('\n'.join(''.join('.' if not x else (x[1] if x[0]==0 else x[1].lower()) for x in p[0][8*y:8*y+8]) for y in range(7,-1,-1)))
