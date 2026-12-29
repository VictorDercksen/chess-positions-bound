# factors for shapes that are bad in one color: colour-free numbers against the new constants. S1 from typ2.txt (last column), S2 from needA_*.txt
import math,collections,os,sys
O='/home/claude/r3/r6final2/'; G=(0,2,5); DS={'E':(0,1,2),'I':(3,4,5)}; Q=1<<20
C={m:{tuple(map(int,l.split()[:4])):int(l.split()[4]) for l in open(O+f'table_{m}.txt')} for m in 'EI'}
rd=lambda f:{tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in open(f)}
need=collections.defaultdict(float)
for l in open('typ2.txt'):
    m,d,n,a,b,cap=map(int,l.split()[:6]); cf=float(l.split()[7]); c=C['E' if d<3 else 'I'].get((n,a,b,cap))
    if cf>0: need[m,d,n]=max(need[m,d,n],cf/c)
mx=0
for m in 'EI':
    fa=rd(O+f'factors_{m}.txt')
    with open(O+f'factorsB_{m}.txt','w') as f:
        for e in G:
            for d in DS[m]:
                for n in range(27):
                    F=fa[e,d,n]; B=max(F,math.ceil(need[e,d,n]*Q*(1+1e-6))+1 if need[e,d,n]>0 else 0); f.write(f'{e} {d} {n} {B}\n')
    fb=rd(O+f'factorsB_{m}.txt'); print(m,'S1 rho by n (max over groups, types):',{n:round(max(fb[k]/fa[k]-1 for k in fa if k[2]==n and fa[k]),4) for n in range(18,27) if any(fa[k] for k in fa if k[2]==n)})
if os.path.exists('needA_3.txt'):
    nd=collections.defaultdict(float)
    for t in (1,2,3):
        for l in open(f'needA_{t}.txt'): g,d,n,x=l.split(); k=G[int(g)],int(d),int(n); nd[k]=max(nd[k],float(x))
    for m in 'EI':
        fa=rd(O+f'marks_{m}.txt')
        with open(O+f'marksB_{m}.txt','w') as f:
            for e in G:
                for d in DS[m]:
                    for n in range(27): F=fa[e,d,n]; f.write(f'{e} {d} {n} {max(F,math.ceil(nd[e,d,n]*(1+1e-6))+1 if n and nd[e,d,n]>0 else 0)}\n')
        fb=rd(O+f'marksB_{m}.txt'); print(m,'S2 rho by n:',{n:round(max(fb[k]/fa[k]-1 for k in fa if k[2]==n and fa[k]),4) for n in range(18,27) if any(fa[k] for k in fa if k[2]==n)})
