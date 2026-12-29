# fin2.py : writes r6final2 (tables, factors, marks, weights, g8, castling factors). input wE, wI (.tgt .fac), needF_1..3.txt (colour-free part), exm1.out, exm2.out (exact part)
import math,collections,os,pickle,shutil
O='/home/claude/r3/r6final2/'; R='/home/claude/r3/tracks/r6/'; Rf='/home/claude/r3/r6final/'; os.makedirs(O,exist_ok=True)
w=[l.split() for l in open('w2.txt')]; G=(0,2,5); DS={'E':(0,1,2),'I':(3,4,5)}
need=collections.defaultdict(float)
for t in (1,2,3):
    for l in open(f'needF_{t}.txt'): g,d,n,x=l.split(); k=int(g),int(d),int(n); need[k]=max(need[k],float(x))
C={}
for m in 'EI':
    c={}
    for l in open(f'w{m}.tgt'): x=l.split(); c[tuple(map(int,x[1:5]))]=int(x[5])
    C[m]=c
    with open(O+f'table_{m}.txt','w') as f:
        for k in sorted(c): f.write('%d %d %d %d %d\n'%(k+(c[k],)))
    with open(O+f'factors_{m}.txt','w') as f:
        for l in open(f'w{m}.fac'): _,g,d,n,F=l.split(); f.write(f'{G[int(g)]} {d} {n} {F}\n')
nf=dict(need); used=0
for fn,q in (('exm2.out',40),('exm1.out',7.4)):
    for l in open(fn):
        x=l.split(); n,a,b,cap,g,d=map(int,x[:6]); v=float(x[6])
        if n<19 or cap>n-12 or v==0: continue
        c=C['E' if d<3 else 'I'][n,a,b,cap]; k=g,d,n; need[k]=max(need[k],v*(1+1e-9)/q/c*(1<<20)) if False else max(need[k],v*(1+1e-9)/q/c*(1<<20)); used+=1
print('exact mark cases',used)
for m in 'EI':
    with open(O+f'marks_{m}.txt','w') as f:
        for g,e in enumerate(G):
            for d in DS[m]:
                for n in range(27):
                    F=math.ceil(need[g,d,n]*(1+1e-6))+1 if n and need[g,d,n]>0 else 0; f.write(f'{e} {d} {n} {F}\n')
    old={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in open(Rf+f'marks_{m}.txt')}; new={tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in open(O+f'marks_{m}.txt')}
    print(m,'marks new/old by n',{n:round(max(new[k]/max(old[k],1) for k in new if k[2]==n),3) for n in range(1,27)})
    a={tuple(map(int,l.split()[:4])):int(l.split()[4]) for l in open(Rf+f'table_{m}.txt')}
    print(m,'tuples',len(a),len(C[m]),set(a)==set(C[m]),'sum of ratios',sum(C[m][k]/a[k] for k in a)/len(a))
cnt,rows,st8=pickle.load(open(R+'mach.pkl','rb'))
for m in 'EI':
    with open(O+f'g8_{m}.txt','w') as h:
        for Z in st8:
            v=[0]*31; s=0
            for k in Z: k=tuple(k); s=k[1]+k[2]; v[k[0]]=C[m].get(k,0)
            h.write(str(s)+' '+' '.join(map(str,v))+'\n')
rd=lambda f:{tuple(map(int,l.split()[:4])):float(l.split()[4]) for l in open(f)}; wo=rd(R+'order_m3.txt')
with open(O+'castle_factors.txt','w') as f:
    for m in 'IE':
        ch=C[m]
        for a_ in range(3):
            for b_ in range(3):
                if a_+b_==0: continue
                a=rd(R+f't{a_}{b_}.txt')
                for n in range(27):
                    r=max([a[k]/ch[k] for k in a if k[0]==n and k in ch] or [0]); r2=max([a[k]/ch[k] for k in a if k[0]==n and k in ch and wo.get(k,0)>0] or [0]); f.write('%s %d %d %d %.7g %.7g\n'%(m,a_,b_,n,r,r2))
