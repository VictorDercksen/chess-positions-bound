# Which pairs of kings on edge squares allow the region theorem: windows of 4x4 squares without special squares, region >= 38 squares
import sys
from collections import defaultdict,Counter
cells=lambda o:[o+8*j+i for j in range(4) for i in range(4)]
orgs=[8*y+x for y in range(5) for x in range(5)]
KD=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)];ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def sh(s,d):
    x,y=s%8+d[0],s//8+d[1]; return 8*y+x if 0<=x<8 and 0<=y<8 else None
nb=lambda k:{t for d in KD if (t:=sh(k,d)) is not None}
kn=lambda k:{t for d in ND if (t:=sh(k,d)) is not None}
def region(sp):
    W=[o for o in orgs if not sp&set(cells(o))]; best=set()
    seen=set()
    for o in W:
        if o in seen: continue
        comp=[o];seen.add(o)
        for u in comp:
            for v in (u+1,u-1,u+8,u-8):
                if v in W and v not in seen and abs(u%8-v%8)<=1: seen.add(v); comp.append(v)
        s={q for v in comp for q in cells(v)}
        if len(s)>len(best): best=s
    return best
E=[s for s in range(64) if s%8 in(0,7) or s//8 in (0,7)]
cor={0,7,56,63}
res=defaultdict(Counter); lst=[]
for a in E:
    for b in E:
        if a==b or b in nb(a) or nb(a)&nb(b): 
            res['close'][len({a,b}&cor)]+=1; continue
        sp={a,b}|nb(a)|nb(b)|kn(a)|kn(b); r=region(sp)
        t=2-len({a,b}&cor); ok=len(r)>=38; res[t]['ok' if ok else 'small' if r else 'none']+=1
        if ok: lst.append((a,b,len(r)))
for k,v in res.items(): print(k,dict(v))
print(Counter(n for _,_,n in lst)); print([(a,b,n) for a,b,n in lst if a<b and len({a,b}&cor)==1][:20]); print([(a,b,n) for a,b,n in lst if a<b and len({a,b}&cor)==0][:40])
