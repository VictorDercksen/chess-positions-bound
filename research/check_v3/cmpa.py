import sys
f=int(sys.argv[1]);mine=sys.argv[2]
def nm(s):return 'abcdefgh'[s%8]+str(s//8+1)
A={}
for l in open('/home/claude/r3/tracks/v3/v3a/g1_%d.txt'%f):
    t=l.split();A[tuple(map(int,t[:3]))]=t[3:]
M={}
for l in open(mine):
    h=l.split('|');t=h[0].split();M[tuple(map(int,t[:3]))]=(int(t[3]),h[1:])
both=set(A)&set(M);print('author',len(A),'mine',len(M),'both',len(both))
from collections import Counter
print('author by rank',sorted(Counter(k[2]//8+1 for k in A).items()),'mine',sorted(Counter(k[2]//8+1 for k in M).items()))
d=sorted(set(A)-set(M));print('author only',len(d),[nm(a)+nm(b)+nm(x)+'/'+A[(a,b,x)][0] for a,b,x in d[:60]])
d=sorted(set(M)-set(A));print('mine only',len(d),[nm(a)+nm(b)+nm(x)+'/'+str(M[(a,b,x)][0]) for a,b,x in d[:30]])
print('locks of author',Counter(v[0] for v in A.values()))
