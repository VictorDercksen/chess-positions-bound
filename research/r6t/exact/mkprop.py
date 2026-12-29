import math,collections
R='/home/claude/r3/r6final/'
need=collections.defaultdict(float)
for t in (1,2,3):
    for l in open(f'need_{t}.txt'):
        g,d,n,x=l.split(); k=int(g),int(d),int(n); need[k]=max(need[k],float(x))
old={}
for m in 'EI':
    for l in open(R+f'marks_{m}.txt'): e,d,n,F=map(int,l.split()); old[{0:0,2:1,5:2}[e],d,n]=F
lo=[]
with open('propose/marks_E.txt','w') as f:
    for g,e in enumerate((0,2,5)):
        for d in range(3):
            for n in range(27):
                F=math.ceil(need[g,d,n]*(1+1e-6))+1 if n else 0
                f.write(f'{e} {d} {n} {F}\n'); lo.append((round(F/max(old[g,d,n],1),3),n))
with open('propose/table_E.txt','w') as f:
    for l in open('mE2.tgt'): f.write(' '.join(l.split()[1:])+'\n')
with open('propose/factors_E.txt','w') as f:
    for l in open('mE2.fac'): _,g,d,n,F=l.split(); f.write(f"{(0,2,5)[int(g)]} {d} {n} {F}\n")
print('marks new/old by n:',{n:max(x for x,q in lo if q==n) for n in range(1,27)})
a={tuple(map(int,l.split()[:4])):int(l.split()[4]) for l in open('propose/table_E.txt')}; b={tuple(map(int,l.split()[:4])):int(l.split()[4]) for l in open(R+'table_E.txt')}
print(len(a),len(b),set(a)==set(b),'changed entries',sum(a[k]!=b[k] for k in b),'smaller by more than 2%',sum(a[k]<.98*b[k] for k in b),'larger',sum(a[k]>b[k]*1.0001 for k in b))
