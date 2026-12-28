import collections
NS=range(19,27)
S=[(a,b,g,h) for a in range(5) for b in range(5-a) for g in range(5) for h in range(9)]; sz=sum
def run(colf,dl,by=8,rowf=lambda i:True):
    cs=collections.Counter(sz(s) for s in S if colf(s)); r=p=0; b=0.; Tk=collections.defaultdict(set)
    for n in NS:
        for i in S:
            if not rowf(i) or sz(i)>n: continue
            m=n-sz(i); r+=1; vb=sum(2*(m-q+1)*c for q,c in cs.items() if q<=m)*by; o0,o1,g,h=i
            for b0 in range(o0+g+1):
                for b1 in range(o1+h+1):
                    I=sz(i)-b0-b1
                    for k in range(max(I,n-15),16):
                        x=k-I
                        if x>m or n-k<b0+b1: continue
                        np=sum(1 for u in range(dl+1) for v in range(dl+1-u) if 0<=n-k-7+u<=8 and k-7+v>=0)
                        p+=(x+1)*np; b+=(x+1)*np*vb
                        for u in range(dl+1):
                            if 0<=n-k-7+u<=8: Tk[m].add((b0,b1,x,u))
    nv=0;tb=0
    for m,s in Tk.items():
        vb=sum(2*(m-q+1)*c for q,c in cs.items() if q<=m)*by; c=sum(x+1 for (_,_,x,_) in s); nv+=c; tb+=c*vb
    t=p*35e-6+b/.55e9
    return 'rows %d products %.3g mean %.1f kB, T %.3g vectors %.2f GB, rows time %.0f min, theorems %.0f'%(r,p,b/p/1e3,nv,tb/1e9,t/60,2*b/6e8)
E=lambda i:i[0]+i[1]<=3 and i[2]<=2 and i[3]<=4
al=lambda i:True
notE=lambda i:not E(i)
for dl in (0,1,2):
    print(dl,'E',run(E,dl,12)); print(dl,'I',run(al,dl,12))
