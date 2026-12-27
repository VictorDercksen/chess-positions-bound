# own builder of proof games for members of V0 + replay with rules_own
import sys,random,heapq,time,collections
import ck_sched as S, rules_own as RU
F=lambda s:s%8;Rk=lambda s:s//8
sq=lambda x:'abcdefgh'.index(x[0])+8*(int(x[1])-1); nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
dark=lambda s:(F(s)+Rk(s))%2==0
NB=[[sq(x) for x in('b1','a2','b2')],[sq(x) for x in('b8','a7','b7')]];BH=[[sq(x) for x in('c1','a3','c3')],[sq(x) for x in('c8','a6','c6')]]
KNB=set(NB[0]+NB[1]); TARGET={1:(0,'N'),8:(0,'R'),9:(0,'B'),57:(1,'N'),48:(1,'R'),49:(1,'B')}
class Fail(Exception):pass
def moves1(k,s):
    """list of rays (lists of squares) for kind k"""
    if k in'NK':return [[t] for d in(S.KN if k=='N' else S.DR+S.DB) for t in[S.sh(s,d)] if t is not None]
    return [RU.RAY[s,d] for d in{'Q':S.DR+S.DB,'R':S.DR,'B':S.DB}[k]]
class St:
    def __init__(z,b,pair,tk,rng):z.b=b;z.pair=pair;z.tk=tk;z.log=[];z.rng=rng;z.n=0
    def states(z):
        for u in z.pair[0]:
            for v in z.pair[1]:yield {u:(0,z.tk[0]),v:(1,z.tk[1])}
    def quiet(z):
        for st in z.states():
            bb=dict(z.b);bb.update(st)
            if not S.quietcheck(bb):return False
        return True
    def tsq(z):return set(z.pair[0])|set(z.pair[1])
    def exe(z,s,t):
        m=z.b.pop(s);z.b[t]=m;z.n+=1
        if not z.quiet():z.b[s]=z.b.pop(t);raise Fail('check')
        z.log.append((m[0],s,t))
        if len(z.log)>1500:raise Fail('long')
    def search(z,s,goal,fixed,forbid,w=4):
        """cheapest path of man on s to a square with goal(t); passing movable men costs w each. fixed = squares not to be cleared"""
        c,k=z.b[s];ts=z.tsq();hostK=[17,10] if c==1 else [41,50]
        D={s:0};pr={s:None};h=[(0,0,s)];cnt=0
        while h:
            d,_,u=heapq.heappop(h)
            if d>D[u]:continue
            if u!=s and goal(u):
                p=[]
                while pr[u]:p.append((pr[u][0],u,pr[u][1]));u=pr[u][0]
                return p[::-1]
            for ray in moves1(k,u):
                cost=1+0.3*z.rng.random();ps=[]
                for t in ray:
                    if t in ts or t in fixed or (t!=s and t in z.b and z.b[t][1]=='K'):break
                    if t in z.b and t!=s:cost+=w
                    ps.append(t)
                    if k=='N' and t in hostK:continue
                    if d+cost<D.get(t,1e9):
                        D[t]=d+cost;pr[t]=(u,list(ps));cnt+=1;heapq.heappush(h,(D[t],cnt,t))
        return None
    def move(z,s,goal,fixed,forbid=frozenset(),depth=0):
        if depth>5:raise Fail('depth')
        p=z.search(s,goal,fixed,forbid)
        if p is None:raise Fail('nopath')
        allq=set(x for a,b,ps in p for x in ps)
        for x in [x for a,b,ps in p for x in ps]:
            if x in z.b and x!=s:
                z.move(x,lambda t:t not in z.b and t not in allq and t not in forbid and t!=s,fixed|{s}|(KNB),forbid|allq|{s},depth+1)
        for a,b,ps in p:
            if any(x in z.b and x!=a for x in ps):raise Fail('dirty')
            z.exe(a,b)
        return p[-1][1] if p else s
    def free(z):return [s for s in z.b if s not in KNB and z.b[s][1]!='K']
    def exchange(z,c,want,lock=frozenset()):
        side=0 if c<16 else 1;kg=0 if side==0 else 56;d=(F(c)-F(kg),Rk(c)-Rk(kg));Ln=RU.RAY[c,d];ts=z.tsq()
        seg=[]
        for t in Ln:
            if t in ts or t in KNB:break
            seg.append(t)
        cand=[s for s in z.free() if (z.b[s]==want if want[1] else z.b[s][0]==want[0] and (z.b[s][1]!='B' or dark(s)==dark(c)) and not(z.b[s][1]=='N' and False)) and s not in lock]
        if not cand:raise Fail('no man')
        y=z.rng.choice(cand); fx=set(KNB)|set(lock)
        bad='QR' if 0 in d else 'QB'
        shield=None
        if d[0]==0 or z.rng.random()<0.3:
            sh=[s for s in z.free() if z.b[s][0]==side and s!=y and s not in lock]
            z.rng.shuffle(sh);sh.sort(key=lambda s:s not in seg)
            for s in sh:
                ok=[t for t in seg if z.b[s][1]!='B' or dark(t)==dark(s)]
                if ok:
                    t=z.rng.choice(ok[:4]); 
                    if s!=t:
                        if y==t or (t in z.b):
                            z.move(t,lambda q:q not in z.b and q not in seg,fx,set(seg)); 
                            if y==t:y=[a for a in [z.log[-1][2]]][0]
                        y=z.track(y,lambda:z.move(s,lambda q:q==t,fx))
                    shield=t;break
            else:raise Fail('no shield')
            seg=seg[:seg.index(shield)]
        for t in seg:
            if t in z.b and z.b[t][0]!=side and z.b[t][1] in bad:
                y=z.track(y,lambda:z.move(t,lambda q:q not in z.b and q not in seg,fx|({shield}if shield is not None else set()),set(seg)))
        fx2=(fx|({shield} if shield is not None else set()))
        if not(want[1]) and y not in z.b:raise Fail('y')
        # outgoing man
        e=None
        def out():z.e=z.move(c,lambda q:q not in z.b and q not in KNB,fx2-{c},set(seg))
        y=z.track(y,out)
        z.move(y,lambda q:q==c,(fx2-{c})|{z.e} if z.rng.random()<.5 else fx2-{c},set(seg))
        assert c in z.b
    def track(z,y,f):
        """run f and follow the man on y"""
        n=len(z.log);f()
        for c,s,t in z.log[n:]:
            if s==y:y=t
        return y
    def snap(z):return dict(z.b),dict(z.pair),dict(z.tk),list(z.log)
    def back(z,s):z.b,z.pair,z.tk,z.log=dict(s[0]),dict(s[1]),dict(s[2]),list(s[3])
    def tryit(z,f,n=60):
        s=z.snap()
        for i in range(n):
            try:
                try:return f()
                except (KeyError,AssertionError) as e:raise Fail('lost track')
            except Fail as e:z.back(s);last=e
        raise Fail('gave up '+str(last))
def solve(board,rng,fins):
    """board: dict sq->(c,k). returns log from p to the final placement, x, assign"""
    b=dict(board);pair={};tk={}
    for c in(0,1):
        o=[i for i in range(3) if b[NB[c][i]][0]==c and b[NB[c][i]][1] in('QR' if i<2 else 'QB') and BH[c][i] not in b]
        i=rng.choice(o);pair[c]=(NB[c][i],BH[c][i]);tk[c]=b.pop(NB[c][i])[1]
    z=St(b,pair,tk,rng); assert z.quiet(); U0={c:pair[c] for c in(0,1)}
    H=[(7,6),(63,62)]
    def step2(c):
        r=[s for s in z.free() if z.b[s]==(c,'R')]
        if not r:
            q=[s for s in KNB if z.b.get(s)==(c,'R')]
            if not q:raise Fail('rook?')
            s=rng.choice(q);z.exchange(s,(0 if s<16 else 1,None));r=[s for s in z.free() if z.b[s]==(c,'R')]
        s=rng.choice(r);h,g=H[c]
        if h in z.b and z.b[h]!=(c,'R') and rng.random()<.5:
            z.move(h,lambda q:q not in z.b and q!=g,KNB)
            r=[s for s in z.free() if z.b[s]==(c,'R')];s=rng.choice(r)
        if s!=h:z.move(s,lambda q:q==h,KNB)
        if g in z.b:z.move(g,lambda q:q not in z.b,KNB|{h})
        # switch
        del z.b[h];u=z.pair[c][0];z.b[u]=(c,z.tk[c]);old=z.pair[c];z.pair[c]=(h,g);z.tk[c]='R';z.log.append(('switch',c,old))
        if not z.quiet():raise Fail('sw')
    for c in(0,1):z.tryit(lambda:step2(c))
    hostile=[c for c in KNB if z.b[c][0]!=(0 if c<16 else 1)]
    for c in hostile:z.tryit(lambda:z.exchange(c,(0 if c<16 else 1,None)))
    for _ in range(12):
        todo=[c for c in TARGET if z.b[c]!=TARGET[c]]
        if not todo:break
        c=rng.choice(todo);w=TARGET[c]
        def f():
            if not[s for s in z.free() if z.b[s]==w and (w[1]!='B' or dark(s)==dark(c))]:
                q=[s for s in KNB if z.b[s]==w and TARGET[s]!=w and (w[1]!='B' or dark(s)==dark(c))]
                if not q:raise Fail('man?')
                q=rng.choice(q)
                z.exchange(q,(0 if q<16 else 1,None))
            lock=[s for s in z.free() if z.b[s]==w and w[1]=='B' and dark(s)!=dark(c)]
            z.exchange(c,w,frozenset(lock))
        z.tryit(f,200)
    else:raise Fail('targets')
    nw=1+1+sum(v[0]==0 for v in z.b.values())-1
    x=nw-12
    # assignment of kinds
    fin,promos,Wid=fins[x]
    cnt=collections.Counter((c,k,dark(s) if k=='B' else None) for s,(c,k) in z.b.items())
    for c in(0,1):cnt[c,'R',None]+=1
    assign=[None]*len(promos)
    for c in(0,1):
        for d in(True,False):
            ids=[i for i,(cc,t) in enumerate(promos) if cc==c and dark(t)==d];rng.shuffle(ids)
            for i in ids[:cnt[c,'B',d]-1]:assign[i]='B'
        rest=['Q']*(cnt[c,'Q',None]-1)+['R']*(cnt[c,'R',None]-2)+['N']*(cnt[c,'N',None]-2);rng.shuffle(rest)
        ids=[i for i,(cc,t) in enumerate(promos) if cc==c and assign[i] is None];assert len(ids)==len(rest),(nw,x,len(ids),len(rest))
        for i,k in zip(ids,rest):assign[i]=k
    goal={}
    for s,(c,k) in fin.items():
        if k=='K' or s in KNB or s in(7,63):continue
        goal[s]=(c,assign[Wid[s]]) if k=='W' else (c,k)
    def perm():
        noise=rng.random()*4
        order=sorted(goal,key=lambda s:-(abs(F(s)-4.5)+abs(Rk(s)-3.5))+noise*rng.random());done=set()
        for t in order:
            if z.b.get(t)!=goal[t]:
                src=[s for s in z.free() if z.b[s]==goal[t] and s not in done and (goal[t][1]!='B' or dark(s)==dark(t))]
                best=None
                for s in src:
                    p=z.search(s,lambda q:q==t,KNB|done,())
                    if p:
                        l=sum(1+4*sum(x in z.b for x in ps) for a,b,ps in p)
                        if best is None or l<best[0]:best=(l,s)
                if best is None:raise Fail('perm')
                z.move(best[1],lambda q:q==t,KNB|done)
            done.add(t)
    z.tryit(perm,150)
    return z,x,assign,U0,goal
def play(x,assign,z,U0,board,side):
    log=[];S.run(x,assign,log)
    ev=list(log);cur=dict(z.b)
    rev=[]
    for e in reversed(z.log):
        if e[0]=='switch':rev.append(('switch',e[1],e[2]))
        else:rev.append(('q',e[0],e[2],e[1]))
    nF=len(ev);ev+=rev
    for tri in(None,)+tuple(range(nF,len(ev)+1)):
        r=attempt(ev,tri,board,side)
        if r:return r
    return None
def attempt(ev,tri,board,side):
    p=RU.initial();T={0:[6,21],1:[62,45]};pos={0:6,1:62};mv=[];act={0:True,1:True}
    def do(s,t,pr=None):
        nonlocal p
        q=RU.legal(p,s,t,pr);assert q is not None,('illegal',nm(s),nm(t),pr,len(mv));p=q;mv.append((s,t,pr))
    def tog(c):
        assert act[c] and p.t==c
        o=T[c][0] if pos[c]==T[c][1] else T[c][1];do(pos[c],o);pos[c]=o
    def want(c,s,t,pr=None):
        if p.t!=c:tog(1-c)
        do(s,t,pr)
    def settle(c,s):
        while pos[c]!=s:tog(p.t)
    pid=0
    for i,e in enumerate(ev+[None]):
        if tri==i:
            done=False
            for a in range(64):
                m=p.b[a]
                if m and m[1] in'QR' and a not in T[0]+T[1] and a not in KNB:
                    ds=S.DR+(S.DB if m[1]=='Q' else [])
                    for d in ds:
                        r=RU.RAY[a,d]
                        if len(r)>1 and all(p.b[y] is None and y not in T[0]+T[1] for y in r[:2]):
                            want(m[0],a,r[0]);want(m[0],r[0],r[1]);want(m[0],r[1],a);done=True;break
                if done:break
            if not done:return None
        if e is None:break
        if e[0]=='settle':settle(e[1],e[2]);act[e[1]]=False
        elif e[0]=='tempo':T[e[1]]=[e[2],e[3]];pos[e[1]]=e[2];act[e[1]]=True
        elif e[0]=='switch':settle(e[1],T[e[1]][0]);T[e[1]]=list(e[2]);pos[e[1]]=e[2][0]
        elif e[0]=='p':
            pr=None
            if e[4]:pr=ASG[0][pid];pid+=1
            want(e[1],e[2],e[3],pr)
        else:want(e[1],e[2],e[3])
    want_b=[board.get(s) for s in range(64)]
    for _ in range(4):
        if p.b==want_b and p.t==side:
            assert p.cr==(False,)*4 and p.ep is None
            return mv
        tog(p.t)
    return False
ASG=[None]
if __name__=='__main__':
    fn=sys.argv[1];out=open(sys.argv[2],'w');seed=int(sys.argv[3]) if len(sys.argv)>3 else 1
    fins={}
    for i in range(5):
        r=S.run(i);fins[r[0]]=(r[5],r[2],r[6])
    ok=0;tot=0;t0=time.time();pl=[];byn=collections.Counter()
    for ln in open(fn):
        bs,sd=ln.split();tot+=1
        board={i:(0 if ch.isupper() else 1,ch.upper()) for i,ch in enumerate(bs) if ch!='.'};side='wb'.index(sd)
        done=False;err=''
        for a in range(12):
            rng=random.Random(seed*1000003+tot*101+a)
            try:
                z,x,assign,U0,goal=solve(board,rng,fins);ASG[0]=assign
                mv=play(x,assign,z,U0,board,side)
                if mv:done=True;break
                err='parity'
            except Fail as e:err=str(e)
        if done:
            # final independent replay
            p=RU.initial()
            for s,t,pr in mv:
                p=RU.legal(p,s,t,pr);assert p
            assert p.b==[board.get(s) for s in range(64)] and p.t==side and p.cr==(False,)*4 and p.ep is None
            ok+=1;pl.append(len(mv));byn[x+12]+=1;out.write(bs+' '+sd+' '+' '.join(nm(s)+nm(t)+(pr or '').lower() for s,t,pr in mv)+'\n');out.flush()
        else:print('not solved',tot,bs,sd,err,flush=True)
    print('solved',ok,'of',tot,'mean plies',sum(pl)/max(1,len(pl)),'nw',dict(byn),'time',round(time.time()-t0))
