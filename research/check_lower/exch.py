# own check of step 1 (men on S), L4 (exchange), step 2 and step 3 on the regions of region.cpp (regions.txt)
import itertools
F=lambda s:s%8; Rk=lambda s:s//8
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
sq=lambda x:'abcdefgh'.index(x[0])+8*(int(x[1])-1)
dark=lambda s:(F(s)+Rk(s))%2==0
DR=[(1,0),(-1,0),(0,1),(0,-1)];DB=[(1,1),(1,-1),(-1,1),(-1,-1)];KN=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def sh(s,d,k=1):
    f=F(s)+k*d[0];r=Rk(s)+k*d[1]
    return 8*r+f if 0<=f<8 and 0<=r<8 else None
KS={sq(x) for x in('b3','c2','b6','c7')}
def tree(s,k,free,nostop=()):
    """BFS tree of quiet moves from s; returns dict stop->(prev stop, squares passed incl. stop)"""
    pr={s:None};q=[s]
    for u in q:
        if k=='N': 
            for d in KN:
                t=sh(u,d)
                if t in free and t not in pr and t not in KS: pr[t]=(u,[t]);q.append(t)
        else:
            for d in {'Q':DR+DB,'R':DR,'B':DB}[k]:
                p=[]
                for i in range(1,8):
                    t=sh(u,d,i)
                    if t is None or t not in free:break
                    p.append(t)
                    if t not in pr:pr[t]=(u,list(p));q.append(t)
    return pr
def sqs(pr,t):
    o=set()
    while pr[t] is not None:o|=set(pr[t][1]);t=pr[t][0]
    return o
def room(R,Q,wins,m):
    for w in wins:
        A=R-Q-w
        if len(A)>=m and sum(map(dark,A))>=4 and sum(not dark(x) for x in A)>=4:return True
    return False
bits=lambda b:{i for i in range(64) if b>>i&1}
cfgs=[l.split() for l in open('regions.txt')]
nb=[['b1','a2','b2'],['b8','a7','b7']];bh=[['c1','a3','c3'],['c8','a6','c6']]
allok=True;data={}
for l in cfgs:
    cf=int(l[0]);R=bits(int(l[1]));R0=bits(int(l[2]));wins=[bits(int(x)) for x in l[3:]];data[cf]=(R,wins)
    n=20 if cf<9 else 18
    rem=R0-R;order=[]
    while rem:
        for s in sorted(rem):
            ok=True
            for k in 'QRNB':
                fr=(R0-rem)
                pr=tree(s,k,fr); 
                if not any(t in R and room(R,sqs(pr,t),wins,n-1) for t in pr if t!=s):ok=False;break
            if ok:break
        else:print('STUCK',cf,[nm(x) for x in rem]);allok=False;break
        rem.discard(s);order.append(nm(s))
    ncheck=0;fails=[];minroom=99
    for side in(0,1):
        kg=0 if side==0 else 56
        for i in range(3):
            c=sq(nb[side][i])
            if cf<9 and i==(cf//3 if side==0 else cf%3):continue
            d=(F(c)-F(kg),Rk(c)-Rk(kg));Ln=[];T=None
            for j in range(1,8):
                t=sh(c,d,j)
                if t is None:break
                if t not in R0:T=t;break
                Ln.append(t)
            harmless=(T is None) or (cf==9 and T in(6,7,62,63))  # own tempo rook on the rank, hostile tempo ROOK on the diagonal
            hostz=['N','R'] if i==2 else ['N','B']
            zs=[('own',k) for k in 'QRNB']+[('host',k) for k in hostz]
            for (o,zk) in zs:
                for yk in 'QRNB':
                    # list of shield options which together must cover all classes of spare men
                    def attempt(t,part):
                        Lpart=set(Ln if part is None else Ln[:part+1])
                        fr=R0-({t} if t is not None else set())
                        pz=tree(c,zk,fr)
                        for e in sorted((x for x in pz if x!=c and x in R),key=lambda x:len(sqs(pz,x))):
                            sz=sqs(pz,e)
                            py=tree(c,yk,fr-{e})
                            for a in py:
                                if a==c or a not in R or a in sz:continue
                                Q=sz|sqs(py,a)|Lpart|({t} if t is not None else set())
                                if room(R,Q,wins,n-1-(t is not None)):return True
                        return False
                    ncheck+=1
                    if harmless and attempt(None,None):continue
                    for cl in 'DLO':
                        if not any(attempt(t,j) for j,t in enumerate(Ln) if (cl=='O' or (cl=='D')==dark(t)) and (t in R or all(any(x in R and room(R,sqs(pt,x),wins,n-1) for x in pt) for k in('QRN' if cl=='O' else 'B') for pt in [tree(t,k,R0)]))):
                            fails.append((nm(c),o,zk,yk,'shield',cl))
    ex=''
    if cf<9 : pass
    print(cf,'C1',len(R),'S order',order,'exchange cases',ncheck,'fails',fails[:12],len(fails)); allok&=not fails
R9,w9=data[9]
for cf in range(9):
    R,w=data[cf];best=max(len(R&R9-a-b) for a in w for b in w9); print('step2',cf,'common room',best,'>=18',best>=18,'g1h1g8h8 in C1',{6,7,62,63}<=R); allok&=best>=18 and {6,7,62,63}<=R
import ck_sched
for i in range(5):
    full=ck_sched.run(i)[5]
    g=[]
    for w in w9:
        m=[s for s in w if s in full]
        if len(m)<=5 and sum(full[s][1] in'WB' and dark(s) for s in m)<=3 and sum(full[s][1] in'WB' and not dark(s) for s in m)<=3:g.append(nm(min(w))+'-'+nm(max(w)))
    print('final',i,'start windows',g); allok&=bool(g)
print('ALL OK',allok)
