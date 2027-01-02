import sys,re,collections
from need import proved
P=proved(); g=collections.defaultdict(lambda:[set(),0,0,0,0,0])
for l in open(sys.argv[1]):
    m,n,a,b=l.rstrip('\n').split('\t')
    if n in P: continue
    x=g[re.sub(r'\d[\dx_]*([A-Za-z]?\d?)$',r'#\1',m.replace('ChessBound.',''))]; x[0].add(m); x[1]+=1; x[2]+=int(a); x[3]+=int(b); x[4]=max(x[4],int(a)); x[5]=max(x[5],int(b))
print('class modules theorems Mnodes numbersMB maxnodes maxMB')
for k,x in sorted(g.items(),key=lambda y:-y[1][2]-y[1][3]/20)[:int(sys.argv[2])]: print(f'{k:12}{len(x[0]):4}{x[1]:7}{x[2]/1e6:9.2f}{x[3]/1e6:9.1f}{x[4]:9}{x[5]/1e6:8.2f}')
