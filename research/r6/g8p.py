import sys; sys.set_int_max_str_digits(0)
ls=[int(x) for x in open('/home/claude/r3/tracks/lean5/vals/top.txt').read().split()]
G=[l.split() for l in open('/home/claude/r3/tracks/r6/g8.txt')]
B=(1<<176)-1; out=[]; mr=0
for i,x in enumerate(ls):
    v=[(x>>(1408*n))&B for n in range(31)]
    assert (x>>(1408*31))==0
    r=[y/2**112*8**n for n,y in enumerate(v)]
    for a,b in zip(r,G[i][1:]):
        b=float(b)
        if b or a: mr=max(mr,abs(a/b-1) if b else 9)
    out.append(G[i][0]+' '+' '.join(repr(y) for y in r))
open('g8p.txt','w').write('\n'.join(out)+'\n'); print(len(ls),mr); print(out[1][:300]); print(G[1][:12])
