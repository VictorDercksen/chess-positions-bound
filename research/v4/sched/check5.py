"""replays schedules from the initial position with rules_own.py (independent rules) for random kinds of the promoted men, also with colours exchanged, and checks the final position (E1 to E4).  usage: check5.py file.pkl from step [games per schedule]"""
import pickle,random,sys,time
import sched5 as Q
import rules_own as RU
sq=Q.sq;nm=Q.nm
def load(fn):
    d=pickle.load(open(fn,'rb'))
    if fn.endswith('sched1.pkl'): return [(C,)+tuple(v[-3:]) if isinstance(v,tuple) else (C,)+tuple(v) for C,v in d[0].items()]
    if fn.endswith('sched2.pkl'): return [v for v in d.values() if v]
    return [(v[2],)+tuple(v[3:]) for v in d['S']]
def play(ops,rng,flip):
    fl=(lambda s:s^56) if flip else (lambda s:s);cc=(lambda c:1-c) if flip else (lambda c:c)
    S=Q.St(rng);b=dict(S.b)
    T=[[sq('g1'),sq('f3')],[sq('g8'),sq('f6')]];at=[T[0][0],T[1][0]] # tempo men and where they stand
    p=RU.initial();turn=0;n=0
    def mv(a,z,x=None):
        nonlocal p,turn,n
        p=RU.legal(p,a,z,x)
        assert p is not None,('illegal',nm(a),nm(z),x,n)
        m=b.pop(a);b[z]=(m[0],x or m[1]);turn=1-turn;n+=1
    def tog(c):
        a=at[c];z=T[c][1] if a==T[c][0] else T[c][0];assert z!=a;mv(a,z);at[c]=z
    def bring(c):
        if turn!=c: tog(1-c)
    for o in ops:
        if o[0]=='m':
            c,a,z=cc(o[1]),fl(o[2]),fl(o[3]);x=None
            if o[4]: x=rng.choice('QRBN' if o[4]==1 else 'QRN' if o[4]==2 else 'B')
            bring(c);mv(a,z,x)
        elif o[0]=='g':
            c,a,z=cc(o[1]),fl(o[2]),fl(o[3]);k=b[a][1]
            if at[c]==a: T[c]=[a,a]
            # breadth first search for this man; the other men of tempo may stand on either square
            R=Q.St.__new__(Q.St);R.b=dict(b);R.rng=rng;R.T=[tuple(T[0]),tuple(T[1])]
            for i in (0,1):
                if T[i][0]!=T[i][1] and at[i]!=T[i][0]: del R.b[at[i]];R.b[T[i][0]]=b[at[i]]
            if T[c][0]==a==T[c][1]: R.T[c]=(-1,-1)
            pre=R.reach(a,k);assert z in pre,('no path',k,nm(a),nm(z))
            path=[z]
            while pre[path[-1]] is not None: path.append(pre[path[-1]])
            path=path[::-1]
            for u,v in zip(path,path[1:]): bring(c);mv(u,v)
            if T[c][0]==a==T[c][1] : T[c]=[z,z];at[c]=z
        elif o[0]=='settle':
            c=cc(o[1])
            if at[c]!=T[c][0]: bring(c);tog(c)
            T[c]=[T[c][0]]*2
        else:
            c=cc(o[1]);u,v=fl(o[2]),fl(o[3]);assert b.get(u)==(c,'R');T[c]=[u,v];at[c]=u
    return p,b,T,n
def final(b,T,home):
    g=lambda s:b.get(sq(s))
    ok=g('a1')==(0,'K') and g('a8')==(1,'K') and g('a2') in((0,'R'),(0,'P'),(1,'P')) and g('b1')==(0,'N') and g('a7') in((1,'R'),(1,'P'),(0,'P')) and g('b8')==(1,'N') and g('b2') in((0,'B'),(0,'P'),(1,'P')) and g('b7') in((1,'B'),(1,'P'),(0,'P')) and len(b)==28
    P={(m[0],s) for s,m in b.items() if m[1]=='P'};ok&=P==home and all(s//8==(1 if c==0 else 6) for c,s in P)
    pw={s for c,s in P}
    for s,m in b.items():
        if m[1]=='B':
            d=[(s//8+y)*8+s%8+x for x in(-1,1) for y in(-1,1) if 0<=s%8+x<8 and 0<=s//8+y<8]
            if all(z in pw for z in d): ok=False
    return ok
if __name__=='__main__':
    L=load(sys.argv[1]);st=int(sys.argv[3]);G=int(sys.argv[4]) if len(sys.argv)>4 else 1;t0=time.time();good=bad=0
    for i in range(int(sys.argv[2]),len(L),st):
        C,ops=L[i][0],L[i][1]
        for flip in (0,1):
            home=set()
            for p in C:
                if p[3]:
                    c=0 if p[3]=='W' else 1;f='abcdefgh'.index(p[0] if c==0 else p[1]);home.add(((1-c) if flip else c,(1 if (c==0)!=bool(flip) else 6)*8+f))
            for q in range(G):
                rng=random.Random(i*1000+q*10+flip)
                try:
                    p,b,T,n=play(ops,rng,flip);ok=final(b,T,home)
                    if not ok: print('final position wrong',i,flip,C)
                except AssertionError as e: ok=False;print('fails',i,flip,C,e)
                good+=ok;bad+=not ok
    print(sys.argv[1],len(L),'schedules; games legal with the right final position',good,'others',bad,'%.0f s'%(time.time()-t0),flush=True)
