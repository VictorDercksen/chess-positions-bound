import sys
n=set();
for l in open('../cnt/nodesF/P1_%s.txt'%sys.argv[1]):
    if l[0]=='n':t=l.split();n.add((int(t[1]),int(t[2])))
def g(f):
    s=set()
    for l in open(f):t=l.split();s.add((int(t[1]),int(t[2])))
    return s
a=g(sys.argv[2]);b=g(sys.argv[3]);nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
print('nodes',len(n),'with a way before',len(a),'after',len(b));print(' '.join(nm(x)+nm(y) for x,y in sorted(n-b))[:700])
