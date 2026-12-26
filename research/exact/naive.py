# Independent implementation (board tuples, literal transcription of Rules.lean logic). Full BFS + live + SCC.
import sys
from collections import defaultdict,deque
W,H=int(sys.argv[1]),int(sys.argv[2]);fen=sys.argv[3];PROMO=sys.argv[4];DBL=int(sys.argv[5]);CAS=int(sys.argv[6]);deep=len(sys.argv)>7
rows=fen.split('/')[::-1]; init=''.join(rows)
R4=[(1,0),(-1,0),(0,1),(0,-1)];B4=[(1,1),(1,-1),(-1,1),(-1,-1)];K8=R4+B4
N8=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
DIR={'R':R4,'B':B4,'Q':K8}
def sq(f,r): return r*W+f if 0<=f<W and 0<=r<H else None
def col(c): return None if c=='.' else ('w' if c.isupper() else 'b')
def mk(c,k): return k if c=='w' else k.lower()
opp={'w':'b','b':'w'}
def attacked(b,c,s):
    f,r=s%W,s//W
    for dx,dy in N8:
        t=sq(f+dx,r+dy)
        if t is not None and b[t]==mk(c,'N'):return True
    for dx,dy in K8:
        t=sq(f+dx,r+dy)
        if t is not None and b[t]==mk(c,'K'):return True
        i=1
        while True:
            t=sq(f+i*dx,r+i*dy)
            if t is None:break
            if b[t]!='.':
                if b[t]==mk(c,'Q') or b[t]==mk(c,'R' if dx*dy==0 else 'B'):return True
                break
            i+=1
    fw=1 if c=='w' else -1
    for dx in(1,-1):
        t=sq(f+dx,r-fw)
        if t is not None and b[t]==mk(c,'P'):return True
    return False
wk,bk=init.index('K'),init.index('k')
def rk(c):
    k=wk if c=='w' else bk
    for s in range(W*H):
        if init[s]==mk(c,'R') and s//W==k//W and abs(s-k)==3:return s
    return None
KH={'w':wk,'b':bk};RH={'w':rk('w'),'b':rk('b')} if CAS else {'w':None,'b':None}
def moves(p):
    b,c,rt,ep=p;o=opp[c];out=[]
    def emit(nb,src,dst,nep,rev):
        nb=''.join(nb)
        if attacked(nb,o,nb.index(mk(c,'K'))):return
        nr=''.join(x for x in rt if src not in(KH[x],RH[x]) and dst not in(KH[x],RH[x]))
        out.append((nb,o,nr,nep))
    for s in range(W*H):
        if col(b[s])!=c:continue
        k=b[s].upper();f,r=s%W,s//W
        T=[]
        if k in'NK':T=[t for t in(sq(f+dx,r+dy) for dx,dy in(N8 if k=='N' else K8)) if t is not None and col(b[t])!=c]
        elif k in DIR:
            for dx,dy in DIR[k]:
                i=1
                while True:
                    t=sq(f+i*dx,r+i*dy)
                    if t is None or col(b[t])==c:break
                    T.append(t)
                    if b[t]!='.':break
                    i+=1
        else:
            fw=1 if c=='w' else -1;home=1 if c=='w' else H-2;last=H-1 if c=='w' else 0
            C=[]
            t=sq(f,r+fw)
            if b[t]=='.':
                C.append((t,None,None))
                if DBL and r==home and b[sq(f,r+2*fw)]=='.':
                    e=sq(f,r+2*fw)
                    adj=any(sq(f+d,r+2*fw) is not None and b[sq(f+d,r+2*fw)]==mk(o,'P') for d in(1,-1))
                    C.append((e,None,t if adj else None))
            for d in(1,-1):
                t=sq(f+d,r+fw)
                if t is None:continue
                if col(b[t])==o and b[t].upper()!='K':C.append((t,None,None))
                elif ep==t and b[t]=='.':C.append((t,sq(f+d,r),None))
            for t,ec,nep in C:
                for pk in(PROMO if t//W==last else'P'):
                    nb=list(b);nb[s]='.';nb[t]=mk(c,pk)
                    if ec is not None:nb[ec]='.'
                    emit(nb,s,t,nep,False)
            continue
        for t in T:
            if b[t].upper()=='K':continue
            nb=list(b);nb[s]='.';nb[t]=b[s];emit(nb,s,t,None,True)
        if k=='K' and c in rt:
            d=1 if RH[c]>s else -1
            if b[s+d]=='.' and b[s+2*d]=='.' and not attacked(b,o,s) and not attacked(b,o,s+d):
                nb=list(b);nb[s]='.';nb[s+2*d]=b[s];nb[RH[c]]='.';nb[s+d]=mk(c,'R');emit(nb,s,s+2*d,None,False)
    return out
def mac(p):
    b=p[0];return(''.join(x if x in'Pp' else'.' for x in b),''.join(sorted((x+str((i%W+i//W)%2) if x in'Bb' else x) for i,x in enumerate(b) if x!='.')),p[2],p[3])
start=(init,'w',''.join(c for c in'wb' if RH[c] is not None),None)
seen={start};q=deque([start])
while q:
    p=q.popleft()
    for x in moves(p):
        if x not in seen:seen.add(x);q.append(x)
print('reach',len(seen),'macros',len({mac(p) for p in seen}),'ep',sum(p[3] is not None for p in seen))
if not deep:sys.exit()
# live set by brute force: enumerate macrostates in relaxed DAG
from itertools import permutations
def allpos(m,cache={}):
    pw,mt,rt,ep=m
    if m in cache:return cache[m]
    men=[x for x in mt if x not in('P','p')]
    import re
    toks=re.findall(r'[Bb]\d|[^PpBb0-9]',mt)
    base=list(pw);res=set()
    toks2=[]
    fixed=[]
    for c in rt:
        base[KH[c]]=mk(c,'K');base[RH[c]]=mk(c,'R');toks.remove(mk(c,'K'));toks.remove(mk(c,'R'))
    def rec(i,b):
        if i==len(toks):res.add(''.join(b));return
        t=toks[i]
        for s in range(W*H):
            if b[s]!='.' or(len(t)==2 and (s%W+s//W)%2!=int(t[1])):continue
            b[s]=t[0];rec(i+1,b);b[s]='.'
    rec(0,base)
    out=[(b,c,rt,None) for b in res for c in'wb' if not attacked(b,c,b.index(mk(opp[c],'K')))]
    return out
entries=defaultdict(set);entries[mac(start)].add(start);done=set()
def key(m):
    pw=m[0];men=sum(x not in'01' for x in m[1]);pawns=sum(x!='.' for x in pw)
    adv=sum((i//W if x=='P' else H-1-i//W) for i,x in enumerate(pw) if x!='.')
    return(-men,-pawns,adv,m[3] is None,-len(m[2]))
tot=[0]*5
while entries:
    m=min(entries,key=key);E=entries.pop(m);assert m not in done;done.add(m)
    if m[3] is not None:V=list(E);
    else:V=allpos(m)
    Vs=set(V);assert E<=Vs
    succ={p:[x for x in moves(p)] for p in V}
    ins={p:[x for x in succ[p] if mac(x)==m] if m[3] is None else [] for p in V}
    ind=defaultdict(int)
    for p in V:
        for x in ins[p]:ind[x]+=1
    tot[1]+=sum(1 for p in V if ind[p] or p in E)
    dead=[p for p in V if not ind[p] and p not in E]
    i=0
    while i<len(dead):
        for x in ins[dead[i]]:
            ind[x]-=1
            if ind[x]==0 and x not in E:dead.append(x)
        i+=1
    L=Vs-set(dead);tot[0]+=len(V);tot[2]+=len(L)
    # largest SCC (Kosaraju)
    order=[];vis=set()
    for p in L:
        if p in vis:continue
        vis.add(p);st=[(p,iter(ins[p]))]
        while st:
            v,it=st[-1]
            for x in it:
                if x not in vis:vis.add(x);st.append((x,iter(ins[x])));break
            else:order.append(v);st.pop()
    rev=defaultdict(list)
    for p in L:
        for x in ins[p]:rev[x].append(p)
    vis=set();n=0
    for p in reversed(order):
        if p in vis:continue
        vis.add(p);st=[p];c=0
        while st:
            v=st.pop();c+=1
            for x in rev[v]:
                if x not in vis:vis.add(x);st.append(x)
        if c>1:tot[3]+=c;tot[4]+=1
    for p in L:
        for x in succ[p]:
            if mac(x)!=m:entries[mac(x)].add(x)
print('macros',len(done),'V',tot[0],'L1',tot[1],'live',tot[2],'cyc',tot[3],'nscc',tot[4])
