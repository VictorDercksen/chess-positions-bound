import sys,collections
from itertools import product
rows=[]
C=collections.Counter()
D=[(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
def parse(b):
    g={}
    for i,r in enumerate(b.split('/')):
        x=0
        for ch in r:
            if ch.isdigit(): x+=int(ch)
            else: g[(x,7-i)]=ch; x+=1
    return g
n=0
KN=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def rays(g,K,white):
    """returns list of states per on-board ray; None if attacked"""
    x,y=K; st=[]
    for i,(dx,dy) in enumerate(D):
        if not(0<=x+dx<8 and 0<=y+dy<8): continue
        d=1; m=None
        while 0<=x+d*dx<8 and 0<=y+d*dy<8:
            m=g.get((x+d*dx,y+d*dy))
            if m: break
            d+=1
        if not m: st.append(('open',d-1)); continue
        own=m.isupper()==white; k=m.lower(); orth=i%2==0
        if not own:
            if k=='q' or k==('r' if orth else 'b') : return None
            if d==1 and k=='k': return None
            if d==1 and k=='p' and not orth and dy==(1 if white else -1): return None
        sl= own and (k=='q' or k==('r' if orth else 'b'))
        st.append(('adj' if d==1 else 'slide' if sl else 'ownfix' if own else 'enfix',d))
    for dx,dy in KN:
        m=g.get((x+dx,y+dy))
        if m and m.lower()=='n' and m.isupper()!=white: return None
    return st
N=0;tot=0
base={'q':1,'r':2,'n':2}
men=collections.Counter();
for line in open('../../bench/public.txt'):
    w,l,f=line.rstrip('\n').split(' ',2)
    if l!='L': continue
    N+=1
    b,t,c,e=f.split()
    if c!='-' or e!='-': C['rights/ep']+=1; continue
    g=parse(b); inv={v:k for k,v in g.items() if v in 'Kk'}
    nm=len(g); men[nm]+=1
    pw=sum(v=='P' for v in g.values()); pb=sum(v=='p' for v in g.values())
    # material
    de=0;ex=[0,0]
    for s in (0,1):
        cnt=collections.Counter()
        for (x,y),v in g.items():
            if v.isupper()==(s==0):
                k=v.lower()
                if k=='b': k='b%d'%((x+y)%2)
                cnt[k]+=1
        for k,bb in (('q',1),('r',2),('n',2),('b0',1),('b1',1)):
            de+=max(0,bb-cnt[k]); ex[s]+=max(0,cnt[k]-bb)
    C['deficit %d'%min(de,4)]+=1
    C['men %d def %d'%(nm,de)]+=1
    wr=rays(g,inv['K'],True); br=rays(g,inv['k'],False)
    if wr is None or br is None: C['check']+=1; continue
    C['nocheck']+=1
    if de==0: C['nocheck,def0']+=1
    if de==0 and nm==28: C['nocheck,def0,28']+=1
    ew=min(inv['K'][0],7-inv['K'][0],inv['K'][1],7-inv['K'][1])==0
    eb=min(inv['k'][0],7-inv['k'][0],inv['k'][1],7-inv['k'][1])==0
    if ew and eb: C['nocheck both edge']+=1
    ok=all(s[0] in('adj','slide') for s in wr+br)
    okk=sum(s[0] not in('adj','slide') for s in wr),sum(s[0] not in('adj','slide') for s in br)
    if ok: C['allready']+=1
    if ok and ew and eb: C['allready edge']+=1
    if ok and any(s[0]=='slide' for s in wr) and any(s[0]=='slide' for s in br): C['allready+tempo']+=1
    if max(okk)<=1: C['<=1 bad each']+=1
    if max(okk)<=2: C['<=2 bad each']+=1
    if ew and eb and max(okk)<=1: C['<=1 bad each edge']+=1
    for s in wr+br: C['ray '+s[0]]+=1
print(N,sorted(men.items()))
for k,v in sorted(C.items()): print(k,v,round(v/N,5), '%.2e'%(v/N*4.82e44))
