# First positions of families: design(frame, captures, seed, early kinds) -> configuration for opengame.py, genopen.py, gencount.py
import random,re,sys,itertools
N,B,R,Q,P=range(5); K=5
sys.path.insert(0,'/home/claude/wt-low2/research/low2')
ROOT='/home/claude/wt-low2/ChessBound/'
dk=lambda s:(s//8+s%8)%2==0
cells=lambda o:[o+8*j+i for j in range(4) for i in range(4)]
SYM={'A':lambda s:s,'B':lambda s:8*(s//8)+7-s%8,'C':lambda s:8*(7-s//8)+s%8,'D':lambda s:63-s,'E':lambda s:8*(s%8)+s//8,
 'F':lambda s:8*(s%8)+7-s//8,'G':lambda s:8*(7-s%8)+s//8,'H':lambda s:8*(7-s%8)+7-s//8}
RD=[(1,0),(-1,0),(0,1),(0,-1)];BD=[(1,1),(1,-1),(-1,1),(-1,-1)];ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def rays(s,ds,occ,once=False):
    o=[]
    for dx,dy in ds:
        x,y=s%8+dx,s//8+dy
        while 0<=x<8 and 0<=y<8 and 8*y+x not in occ:
            o.append(8*y+x)
            if once: break
            x+=dx;y+=dy
    return o
def mv(k,s,occ): return rays(s,ND,occ,True) if k==N else rays(s,RD if k=='O' else BD,occ)
def design(fr,caps,seed,early_kinds=None):
    rng=random.Random(seed); g=SYM[fr]
    w1,w1_,w2,w2_,wd,b1,b1_,b2,b2_,bd,wk,bk=map(g,(1,2,8,16,9,57,58,48,40,49,0,56))
    ex=list(map(g,[2,10,17,25,33,41,50,58,16,24,32,40])); reg=[g(s) for s in range(64) if s%8>=3 or (s%8==2 and 2<=s//8<=5)]
    nkw,nkb=[g(10),g(17)],[g(50),g(41)]     # no black knight, no white knight
    nb=[w1,w2,wd,b1,b2,bd,wk,bk]
    # pawns
    files=[[],[]]
    for col,a,f in caps: files[col]+=[f,f]; files[1-col].append(a)
    opts=[]
    for Tw in ((w1,w1_),(w2,w2_)):
        for Tb in ((b1,b1_),(b2,b2_)):
            T=Tw+Tb; res=set(nb)|set(T); early=[];wait=[[],[]];ok=True
            for col in (0,1):
                r7,r6,r8=(6,5,7) if col==0 else (1,2,0)
                for f in sorted(set(files[col])):
                    n=files[col].count(f); sq=[8*r7+f]+([8*r6+f] if n==2 else [])
                    if any(s in res for s in sq+[8*r8+f]): early+=[(col,f)]*n
                    else: wait[col]+=sq
            opts.append((len(early),rng.random(),T,early,wait))
    _,_,T,early,wait=min(opts)
    pawns=wait[0]+wait[1]; res=set(nb)|set(T)
    prom=[(col,s) for col in (0,1) for s in wait[col]]
    # others
    ek=early_kinds or [Q]*len(early)
    need=[[(R,w1 if T[0]!=w1 else w2),(B,wd)],[(R,b1 if T[2]!=b1 else b2),(B,bd)]]
    rest=[]
    for a,sd in ((0,wd),(1,bd)):
        rest+=[(a,Q,None),(a,N,None),(a,N,None),(a,B,not dk(sd))]
    rest+=[(col,k,None) for (col,f),k in zip(early,ek)]
    p8=[8*(7 if col==0 else 0)+s%8 for col,s in prom]
    # ways of the first of two pawns
    double=[(col,f) for col in (0,1) for f in set(s%8 for s in wait[col]) if sum(1 for s in wait[col] if s%8==f)==2]
    for tr in range(4000):
        free=[s for s in ex+reg if s not in res and s not in pawns and s not in p8 and not any(s==8*r+f for c,f in double for r in ((6,7) if c==0 else (0,1)))]
        rng.shuffle(free); men=[[],[]]; used=set(); bad=False
        for a,k,c in rest:
            z=next((s for s in free if s not in used and (c is None or dk(s)==c) and not (k==N and s in (nkb if a==0 else nkw))),None)
            if z is None: bad=True;break
            used.add(z); men[a].append((k,z))
        if bad: continue
        # play the promotions in the order White, Black; find ways
        occ=set(nb)|set(T)|used|set(pawns); pros=[]; bad=False; may={s:{(9,)} for s in occ}
        cnt={s for s in occ}      # squares that may be occupied at the end
        order=[]
        for col in (0,1):
            for f in sorted(set(s%8 for s in wait[col])):
                r7,r6,r8=(6,5,7) if col==0 else (1,2,0); y=8*r8+f; x=8*r7+f; n=sum(1 for s in wait[col] if s%8==f)
                occ.discard(x)
                if n==2:
                    way=[]
                    for k in (N,B,'O'):
                        best=None; oc=occ|{y}
                        bl={y,x,8*r6+f}
                        lim=lambda z:z in bl or (k==N and z in (nkb if col==0 else nkw)) or z in p8 or z in res
                        h1=[z for z in mv(k,y,occ) ]
                        c1=[(1,rng.random(),[z]) for z in h1 if not lim(z)]
                        if c1: best=min(c1)[2]
                        else:
                            c2=[(2,rng.random(),[z,w]) for z in h1 if z not in res and not (k==N and z in (nkb if col==0 else nkw)) for w in mv(k,z,occ|{y}) if not lim(w)]
                            if c2: best=min(c2)[2]
                        if best is None: bad=True;break
                        way.append(best)
                    if bad: break
                    pros.append((col,None,x,y,*way)); occ|={w[-1] for w in way}; occ.discard(8*r6+f)
                    pros.append((col,8*r6+f,x,y,[],[],[])); occ.add(y)
                else: pros.append((col,None,x,y,[],[],[])); occ.add(y)
            if bad: break
        if bad: continue
        W=(cells(g(4) if fr=='A' else min(g(s) for s in cells(4))),cells(min(g(s) for s in cells(36))))
        o1,o2=W[0][0],W[1][0]
        allw=[min(g(s) for s in cells(o)) for o in (4,12,20,28,36,3,11,19,27,35,18)]
        if min(sum(s in occ for s in cells(o)) for o in allw)>6: continue
        need2=[need[a]+men[a] for a in (0,1)]
        return {'tw':T[:2],'tb':T[2:],'caps':caps,'early':early,'ek':ek,'wo':wait[0],'bo':wait[1],'wk':wk,'bk':bk,'near':set(nb),'need':need2,
          'frame':fr,'wins':(o1,o2),'T':T,'Tl':f'⟨{T[0]}, {T[1]}, .rook, {T[2]}, {T[3]}, .rook⟩','pros':pros}
    return None
def show(c):
    b={}
    for a in (0,1):
        for k,s in c['need'][a]: b[s]='NBRQP'[k] if a==0 else 'nbrqp'[k]
    for s in c['wo']: b[s]='P'
    for s in c['bo']: b[s]='p'
    b[c['wk']]='K';b[c['bk']]='k'; b[c['T'][0]]='R'; b[c['T'][2]]='r'
    for y in range(7,-1,-1): print(''.join(b.get(8*y+x,'.') for x in range(8)))
if __name__=='__main__':
    for fr,caps in (('A',[(0,0,1),(0,2,3),(1,4,5),(1,6,7)]),('E',[(0,0,1),(1,2,3),(1,5,4),(0,7,6)])):
        c=design(fr,caps,1); show(c); print(c['early'],c['pros'],c['wins'])
