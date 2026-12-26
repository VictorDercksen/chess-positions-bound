import sys
for l in open(sys.argv[1]):
    t=l.split()
    if t[0]=='CLASS':
        R=int(t[4]);a,b=int(t[1]),int(t[2]);print(l.strip())
        for y in range(7,-1,-1):print(''.join('K' if y*8+x in(a,b) else '.' if R>>(y*8+x)&1 else '#' for x in range(8)))
    if t[0] in('L','ORD'):print(l.strip())
