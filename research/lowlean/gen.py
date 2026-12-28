# From a line of opt output: check it, choose supply orders, exact count, Lean data.
import sys, collections
N,B,R,Q,P=range(5); KN=['knight','bishop','rook','queen','pawn']; CN=['white','black']
BOX={6,7,14,15,48,49,56,57}; FORB=[{50,41},{13,22}]
def parse(line):
    w=line.split(); i=1; c={}
    assert w[1]=='tw'; c['tw']=(int(w[2]),int(w[3])); assert w[4]=='tb'; c['tb']=(int(w[5]),int(w[6]))
    c['wo']=list(map(int,w[8:13])); c['bo']=list(map(int,w[14:19])); assert w[19]=='orig'; n=int(w[20]); i=21; c['orig']=[]
    for _ in range(n):
        col,m=int(w[i]),int(w[i+1]); i+=2; ch=[]
        for _ in range(m): ch.append((int(w[i]),int(w[i+1]))); i+=2
        c['orig'].append((col,ch))
    assert w[i]=='order'; m=int(w[i+1]); c['order']=list(map(int,w[i+2:i+2+m])); return c
def sources(c):
    S=[];rad=[6,6]+[len(ch)+1 for _,ch in c['orig']];wt=[];z=1
    for r in rad: wt.append(z); z*=r
    for m,s in enumerate(c['wo']): S.append((s,0,P,wt[0],6,m))
    for m,s in enumerate(c['bo']): S.append((s,1,P,wt[1],6,m))
    for h,(col,ch) in enumerate(c['orig']):
        for m,(k,s) in enumerate(ch): S.append((s,col,k,wt[h+2],rad[h+2],m))
    return S,z
def slide(s,E,dirs):
    out=[]
    for dx,dy in dirs:
        x,y=s%8,s//8
        while True:
            x+=dx;y+=dy
            if not(0<=x<8 and 0<=y<8) or 8*y+x not in E: break
            out.append(8*y+x)
    return out
RD=[(1,0),(-1,0),(0,1),(0,-1)];BD=[(1,1),(1,-1),(-1,1),(-1,-1)];ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def moves(k,col,s,E):
    if k==N:
        r=[]
        for dx,dy in ND:
            x,y=s%8+dx,s//8+dy
            if 0<=x<8 and 0<=y<8 and 8*y+x in E and 8*y+x not in FORB[col]: r.append(8*y+x)
        return r
    return slide(s,E,RD if k==R else BD if k==B else RD+BD)
def bfs(k,col,s,t,E):
    pr={s:None};q=collections.deque([s])
    while q:
        x=q.popleft()
        if x==t:
            p=[]
            while pr[x] is not None: p.append(x); x=pr[x]
            return p[::-1]
        for y in moves(k,col,x,E):
            if y not in pr: pr[y]=x;q.append(y)
    return None
def build(c):
    S,Z=sources(c); srcsq={s[0] for s in S}; assert len(srcsq)==len(S)
    res=BOX|set(c['tw'])|set(c['tb']); assert len(res)==12 and not res&srcsq
    assert sorted(c['order'])==sorted(set(range(64))-res)
    V=[8]*Z; ents=[]; rem=set()
    dig=lambda s,q:q//s[3]%s[4]
    for t in reversed(c['order']):
        E0=(rem-srcsq)|{t}; alts=collections.defaultdict(list)
        for j,s in enumerate(S):
            pos,col,k,w,r,m=s
            if pos not in rem: continue
            E=E0|{s2[0] for s2 in S if s2[3]==w and s2[5]<m and s2[0] in rem}
            if k==P:
                d=-8 if col else 8; x=pos; pre=[]; ok=True
                while True:
                    x+=d
                    if x not in E: ok=False;break
                    pre.append(x)
                    if x//8==(0 if col else 7): break
                if not ok: continue
                for kk in (N,B,R,Q):
                    if kk==N and x in FORB[col]: continue
                    p=bfs(kk,col,x,t,E)
                    if p is not None: alts[(col,kk)].append((j,pre+p))
            else:
                p=bfs(k,col,pos,t,E)
                if p: alts[(col,k)].append((j,p))
        own=[j for j,s in enumerate(S) if s[0]==t]; own=own[0] if own else None
        # supply order: original men first or pawns first, whichever counts more
        gs=[]
        W=[0]*Z; act=[own is None or dig(S[own],q)>S[own][5] for q in range(Z)]
        for q in range(Z): W[q]=V[q]
        for a,ps in sorted(alts.items()):
            best=None
            for rev in (0,1):
                o=sorted(ps,key=lambda p:(S[p[0]][2]==P)!=bool(rev)); con=[0]*Z
                for q in range(Z):
                    if not act[q]: continue
                    for j,p in o:
                        s=S[j]
                        if dig(s,q)==s[5]: con[q]=V[q+s[3]]; break
                if best is None or sum(con)>sum(best[0]): best=(con,o)
                if len({S[p[0]][2]==P for p in ps})<2: break
            gs.append((a,best[1])); 
            for q in range(Z): W[q]+=best[0][q]
        V=W; ents.append((t,own,gs)); rem.add(t)
    ents.reverse(); return S,Z,ents,V
def lean(c,S,Z,ents,V,name):
    o=[]
    o.append('def T : Tmp := ⟨%d, %d, %d, %d⟩\n'%(*c['tw'],*c['tb']))
    for j,s in enumerate(S): o.append('def s%d : Src := ⟨%d, .%s, .%s, %d, %d, %d⟩'%(j,s[0],CN[s[1]],KN[s[2]],s[3],s[4],s[5]))
    o.append('def S : List Src := ['+', '.join('s%d'%j for j in range(len(S)))+']\n')
    o.append('def Q : Nat := %d\n'%Z)
    for i,(t,own,gs) in enumerate(ents):
        g=[]
        for (col,k),ps in gs:
            ws=[]
            for j,p in ps:
                if S[j][3] not in ws: ws.append(S[j][3])
            g.append('  (⟨.%s, .%s⟩, [%s])'%(CN[col],KN[k],',\n   '.join('(%d, [%s])'%(w,',\n    '.join('(%d, %s)'%(j,p) for j,p in ps if S[j][3]==w)) for w in ws)))
        o.append('def e%d : Ent := ⟨%d, %s, [\n%s]⟩'%(i,t,'none' if own is None else 'some s%d'%own,',\n'.join(g)))
    o.append('\ndef L : List Ent := ['+', '.join('e%d'%i for i in range(len(ents)))+']')
    return '\n'.join(o)
if __name__=='__main__':
    lines=[l for f in sys.argv[2:] for l in open(f)]; line=max(lines,key=lambda l:float(l.split()[0]))
    c=parse(line); S,Z,ents,V=build(c); print('states',Z,'count',V[0],'%.4e'%V[0],'opt says (times 8)',8*float(line.split()[0]))
    print('alternatives',sum(len(ps) for e in ents for _,ps in e[2]),'steps',sum(len(p) for e in ents for _,ps in e[2] for _,p in ps),'max total field %.3e'%max(V))
    if sys.argv[1]!='-':
        open(sys.argv[1],'w').write('import ChessBound.LowCert\n\n/-! Data of the decision graph, made by a search program; everything is checked in the kernel. -/\n\nnamespace Chess.Low\n\n'+lean(c,S,Z,ents,V,'')+'\n\nend Chess.Low\n')
