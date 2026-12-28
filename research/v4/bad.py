import sys
g={tuple(map(int,l.split()[:2])) for l in open('graph.txt')}
n=lambda s:"abcdefgh"[s%8]+str(s//8+1)
d=lambda a,b:max(abs(a%8-b%8),abs(a//8-b//8))
ed=lambda s:s%8 in(0,7) or s//8 in (0,7)
def canon(a,b):
    r=[]
    for f in range(8):
        def m(s):
            x,y=s%8,s//8
            if f&1:x=7-x
            if f&2:y=7-y
            if f&4:x,y=y,x
            return y*8+x
        r+=[(m(a),m(b)),(m(b),m(a))]
    return min(r)
from collections import defaultdict
L=defaultdict(lambda:[0,0])
for a in range(64):
    for b in range(64):
        if d(a,b)>=2: L[canon(a,b)][(a,b) in g]+=1
for i in range(3):
    for k in (2,3,4):
        print(i,k," ".join("%s%s%s"%(n(a),n(b),"" if v[1]==0 else "*") for (a,b),v in sorted(L.items()) if (not ed(a))+(not ed(b))==i and min(d(a,b),4)==k and v[0]))
