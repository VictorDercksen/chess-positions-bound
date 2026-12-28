# order of the count: groups with the same kings, best average weight per triple first
from collections import defaultdict
L=[open('g1_%d.txt'%f).read().split('\n') for f in range(4)]
G=defaultdict(list)
for l in open('rank.tmp'):
    f,i,v=l.split();w=L[int(f)][int(i)].split();G[int(f)//1,w[0],w[1]].append((int(f),int(i),float(v)))
K=sorted(G.values(),key=lambda g:-sum(x[2] for x in g)/(len(g)+0.7))
o=open('order.tmp','w')
for g in K:
    for f,i,v in g:
        if v>0: o.write('%d %d %.3e\n'%(f,i,v))
o.close();import os;os.rename('order.tmp','order.txt')
