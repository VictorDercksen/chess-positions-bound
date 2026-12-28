# typed windows: cells forbidden to white knights (N* of black king) and to black knights (N* of white king).  neighbours of kings are never region squares.
import collections
def on(x,y): return 0<=x<8 and 0<=y<8
N=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def cells(x0,y0,rot): # local coordinates (long 4, short 3) -> square
    return [((x0+s,y0+l) if rot else (x0+l,y0+s)) for s in range(3) for l in range(4)]
def syms(m):
    r=[]
    for f in range(4):
        p=[ (3-l if f&1 else l)+4*(2-s if f&2 else s) for s in range(3) for l in range(4)]
        r.append((f,p))
    return r
P=syms(None)
def app(m,p): return sum(1<<p[i] for i in range(12) if m>>i&1)
def canon(w,b):
    best=None
    for f,p in P:
        a,c=app(w,p),app(b,p)
        for t in ((a,c),(c,a)):
            if best is None or t>best: best=t
    return best
if __name__=="__main__":
    cnt=collections.Counter(); raw=set()
    for dmin in (4,3,2):
        cnt.clear(); raw.clear()
        for A in range(64):
            for B in range(64):
                ax,ay,bx,by=A%8,A//8,B%8,B//8
                if max(abs(ax-bx),abs(ay-by))<dmin: continue
                NA={(ax+i,ay+j) for i,j in N}; NB={(bx+i,by+j) for i,j in N}
                for rot in (0,1):
                    for x0 in range(8-(2 if rot else 3)):
                        for y0 in range(8-(3 if rot else 2)):
                            C=cells(x0,y0,rot)
                            if any(max(abs(x-ax),abs(y-ay))<2 or max(abs(x-bx),abs(y-by))<2 for x,y in C): continue
                            w=sum(1<<i for i,c in enumerate(C) if c in NB); b=sum(1<<i for i,c in enumerate(C) if c in NA)
                            raw.add((w,b)); cnt[canon(w,b)]+=1
        print(dmin,"raw",len(raw),"reduced",len(cnt),"max cells",max(bin(w).count('1') for w,b in cnt),collections.Counter((bin(w).count('1'),bin(b).count('1')) for w,b in cnt))
    open("masks.txt","w").write("\n".join("%d %d %d"%(w,b,n) for (w,b),n in sorted(cnt.items(),key=lambda t:-t[1])))
