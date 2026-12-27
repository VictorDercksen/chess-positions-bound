# own checker of the five schedules. Unknown men 'W': attack like Q+N; every transfer of W checked for Q,R,N,B.
import pickle,sys,random
F=lambda s:s%8; R=lambda s:s//8
DR=[(1,0),(-1,0),(0,1),(0,-1)];DB=[(1,1),(1,-1),(-1,1),(-1,-1)];KN=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def sh(s,d,k=1):
    f=F(s)+k*d[0];r=R(s)+k*d[1]
    return 8*r+f if 0<=f<8 and 0<=r<8 else None
def attacked(b,c,t):
    for d in KN:
        s=sh(t,d)
        if s is not None and s in b and b[s][0]==c and b[s][1] in 'NW':return True
    for d in DR+DB:
        s=sh(t,d)
        if s is not None and b.get(s)==(c,'K'):return True
    fw=1 if c==0 else -1
    for x in(1,-1):
        s=sh(t,(x,-fw))
        if s is not None and b.get(s)==(c,'P'):return True
    for D,k in((DR,'R'),(DB,'B')):
        for d in D:
            for i in range(1,8):
                s=sh(t,d,i)
                if s is None:break
                if s in b:
                    if b[s][0]==c and b[s][1] in k+'QW':return True
                    break
    return False
def quietcheck(b):
    for s,(c,k) in b.items():
        if k=='K' and attacked(b,1-c,s):return False
    return True
def steps(b,s,k):
    """squares reachable by one quiet move of kind k, b without the man on s"""
    o=[]
    if k in'NK':
        for d in (KN if k=='N' else DR+DB):
            t=sh(s,d)
            if t is not None and t not in b:o.append(t)
        return o
    for d in {'Q':DR+DB,'R':DR,'B':DB}[k]:
        for i in range(1,8):
            t=sh(s,d,i)
            if t is None or t in b:break
            o.append(t)
    return o
def start():
    b={}
    for f,k in enumerate('RNBQKBNR'):b[f]=(0,k);b[56+f]=(1,k);b[8+f]=(0,'P');b[48+f]=(1,'P')
    return b

def bfs(b,states,s,t,k,c):
    """path for man (c,k) s->t; b = ordinary men without mover, states = list of dicts of tempo men"""
    blk=dict(b)
    for st in states: blk.update(st)
    if t in blk: return None
    prev={s:None};q=[s]
    for u in q:
        if u==t:
            p=[]
            while u is not None:p.append(u);u=prev[u]
            return p[::-1]
        for v in steps(blk,u,k):
            if v in prev:continue
            ok=True
            for st in states:
                bb=dict(b);bb.update(st);bb[v]=(c,k)
                if not quietcheck(bb):ok=False;break
            if ok:prev[v]=u;q.append(v)
    return None
def run(i,assign=None,log=None):
    """returns final board; log collects explicit wanted moves for the kinds in assign (list per promotion)"""
    x,mv,fin,tm=pickle.load(open(f'../lower/sched{i}.pkl','rb'))
    b=start(); pair={0:(6,21),1:(62,45)}; tk={0:'N',1:'N'}; b.pop(6);b.pop(62)
    caps=[0,0];promos=[];ntr=0;W_id={}
    def states():
        L=[[]for _ in(0,1)]
        for c in(0,1):
            L[c]=[None] if pair[c] is None else list(pair[c])
        o=[]
        for u in L[0]:
            for v in L[1]:
                st={}
                if u is not None:st[u]=(0,tk[0])
                if v is not None:st[v]=(1,tk[1])
                assert not(set(st)&set(b)),(st)
                o.append(st)
        return o
    def allquiet():
        for st in states():
            bb=dict(b);bb.update(st);assert quietcheck(bb),(bb)
    allquiet()
    for m in mv:
        if m[0]=='settle':
            _,c,s,o=m; assert set(pair[c])=={s,o} and pair[1-c] is not None
            b[s]=(c,tk[c]);pair[c]=None;allquiet()
            if log is not None:log.append(('settle',c,s,o))
        elif m[0]=='tempo':
            _,c,s,o=m; assert pair[c] is None and b[s][0]==c and b[s][1] in 'QRNB'
            k=b.pop(s); assert o in steps(b,s,k[1]) and o not in b; 
            for q in (pair[1-c] or ()): assert o!=q and s!=q
            pair[c]=(s,o);tk[c]=k[1];allquiet()
            if log is not None:log.append(('tempo',c,s,o))
        else:
            tag,c,s,t,z=m
            assert pair[1-c] is not None and b[s][0]==c
            k=b[s][1]
            if tag=='m':
                assert k in 'PK'
                occ=set(b)
                for st in states():occ|=set(st)
                if k=='K':
                    assert max(abs(F(s)-F(t)),abs(R(s)-R(t)))==1 and t not in occ; b[t]=b.pop(s)
                else:
                    fw=1 if c==0 else -1
                    if F(s)==F(t):
                        assert t not in occ
                        if R(t)-R(s)==2*fw: assert R(s)==(1 if c==0 else 6) and s+8*fw not in occ
                        else: assert R(t)-R(s)==fw
                        b[t]=b.pop(s)
                    else:
                        assert abs(F(s)-F(t))==1 and R(t)-R(s)==fw and b.get(t)==(1-c,'P'); caps[c]+=1
                        b[t]=b.pop(s)
                    last=R(t)==(7 if c==0 else 0); assert last==z
                    if last: b[t]=(c,'W');W_id[t]=len(promos);promos.append((c,t))
                allquiet()
                if log is not None:log.append(('p',c,s,t,last if k=='P' else False))
            else:
                b.pop(s)
                kinds='QRNB' if k=='W' else k
                assert z==k
                if k=='W': wid=W_id.pop(s); W_id[t]=wid
                for kk in kinds:
                    if kk=='B' : assert (F(s)+R(s)-F(t)-R(t))%2==0,('colour',m)
                    p=bfs(b,states(),s,t,kk,c); ntr+=1
                    assert p is not None,('no path',m,kk)
                    if log is not None and (k!='W' or assign[wid]==kk):
                        for u,v in zip(p,p[1:]):log.append(('q',c,u,v))
                b[t]=(c,k);allquiet()
    full=dict(b)
    for c in(0,1):full[pair[c][0]]=(c,tk[c])
    assert full==fin or {k:tuple(v) for k,v in fin.items()}==full
    nm=[sum(v[0]==c for v in full.values())for c in(0,1)]
    return x,caps,promos,ntr,nm,full,W_id
if __name__=='__main__':
    for i in range(5):
        x,caps,promos,ntr,nm,full,W=run(i)
        cnt=[[sum(1 for c,t in promos if c==cc and (F(t)+R(t))%2==p)for p in(0,1)]for cc in(0,1)]
        print('sched',i,'x',x,'captures w/b',caps,'men',nm,'transfers checked',ntr,'promotions (dark,light) white',cnt[0],'black',cnt[1])
        n=lambda s:'abcdefgh'[s%8]+str(s//8+1)
        print({n(s):full[s] for s in(0,1,8,9,56,57,48,49)},'tempo rooks',full[7],full[63],'g1/g8 empty',6 not in full,62 not in full)
        for w,rs in(('f1-h4',range(4)),('f5-h8',range(4,8))):
            m=[(8*r+f) for r in rs for f in(5,6,7) if 8*r+f in full]; ds=[s for s in m if full[s][1]in'WB' and (F(s)+R(s))%2==0]
            print('  window',w,'men',len(m),'possible dark B',len(ds),'light',len([s for s in m if full[s][1]in'WB'])-len(ds),'unknown',sum(full[s][1]=='W' for s in m))
        # colour consistency: W at end on square colour of its promotion
        print('  colour kept',all((F(s)+R(s))%2==(F(promos[w][1])+R(promos[w][1]))%2 for s,w in W.items()))
