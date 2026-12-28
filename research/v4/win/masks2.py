# masks that occur while king A prepares the step k->t (hostile knights stay off the knight squares of k and t).  windows avoid t, the neighbours of k and of b
import collections
src=open('masks.py').read().split('if __name__')[0]; exec(src)
def main():
    K=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]
    base={tuple(map(int,l.split()[:2])) for l in open('masks.txt') if l.strip()}
    cnt=collections.Counter(); wins=[(cells(x0,y0,r)) for r in (0,1) for x0 in range(8-(2 if r else 3)) for y0 in range(8-(3 if r else 2))]
    for A in range(64):
        ax,ay=A%8,A//8
        for d in K:
            tx,ty=ax+d[0],ay+d[1]
            if not on(tx,ty): continue
            NA={(ax+i,ay+j) for i,j in N}|{(tx+i,ty+j) for i,j in N}
            W=[(C,sum(1<<i for i,c in enumerate(C) if c in NA)) for C in wins if (tx,ty) not in C and not any(max(abs(x-ax),abs(y-ay))<2 for x,y in C)]
            for B in range(64):
                bx,by=B%8,B//8
                if max(abs(ax-bx),abs(ay-by))<2 or max(abs(tx-bx),abs(ty-by))<2: continue
                for C,b in W:
                    if any(max(abs(x-bx),abs(y-by))<2 for x,y in C): continue
                    w=sum(1<<i for i,(x,y) in enumerate(C) if (abs(x-bx),abs(y-by)) in ((1,2),(2,1)))
                    cnt[(w,b)]+=1
    red=collections.Counter()
    for (w,b),n in cnt.items(): red[canon(w,b)]+=n
    new=[m for m in red if m not in base]
    print("reduced",len(red),"new",len(new),"weight new",sum(red[m] for m in new)/sum(red.values()))
    print(collections.Counter((bin(w).count('1'),bin(b).count('1')) for w,b in new))
    open('masks_step.txt','w').write("".join("%d %d %d\n"%(w,b,red[(w,b)]) for w,b in sorted(new,key=lambda m:-red[m])))
main()
