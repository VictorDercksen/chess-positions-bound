import pickle,collections
def val(m,K):
    c={tuple(map(int,l.split()[1:5])):int(l.split()[5]) for l in open(f't{m}{K}.tgt')}; f={tuple(map(int,l.split()[1:4])):int(l.split()[4])/2**20 for l in open(f't{m}{K}.fac')}
    W=pickle.load(open(f't{m}{K}.W','rb')); cl=pickle.load(open(f't{m}{K}.cls','rb')); G={0:0,2:1,5:2}; r=collections.defaultdict(float)
    for (t,n),w in W.items():
        for x,k in zip(w,cl[n]): r[n,G[t[0]],t[1]]+=x*c.get(k,0)*f.get((G[t[0]],t[1],n),0)
    return r
for K in (30,60):
  for m in 'EI':
    a=val(m,0); b=val(m,K); print(K,m,'value %.4e gain %.4e'%(sum(a.values()),sum(a.values())-sum(b.values())))
    print('  by n',{n:'%.2e'%sum(a[q]-b[q] for q in a if q[0]==n) for n in range(18,27)})
    print('  by group of km',['%.2e'%sum(a[q]-b[q] for q in a if q[1]==g) for g in range(3)],'by td',{d:'%.2e'%sum(a[q]-b[q] for q in a if q[2]==d) for d in range(6)})
