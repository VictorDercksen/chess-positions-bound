# m13.py X... : m13_X.txt (13 lists for each function) -> mach_X.txt (types 0 to 9) and mach_Xf.txt (types 10 to 12 in the places 7 to 9)
import sys
for X in sys.argv[1:]:
    L=open(f'm13_{X}.txt').read().split('\n')
    if L[-1]=='': L.pop()
    p=3+int(L[2]); o=[L[:p],L[:p]]
    def fns(p):
        c=int(L[p].split()[0])
        for i in (0,1): o[i].append(L[p])
        p+=1
        for k in range(c):
            r=L[p:p+13]; p+=13
            o[0]+=r[:10]; o[1]+=r[:7]+r[10:]
        return p
    for d in range(6): p=fns(p)
    n=int(L[p])
    for i in (0,1): o[i]+=L[p:p+1+n]
    p=fns(p+1+n); p=fns(p); assert p==len(L)
    for i,s in enumerate(('','f')): open(f'mach_{X}{s}.txt','w').write('\n'.join(o[i])+'\n')
    print(X,len(L),'lines')
