import pickle,math,os
src=open('/home/claude/r3/tracks/tableT6/ex/g2k_n.py').read(); exec(src)
Q=1<<20; mach='E' if 0 in ds else 'I'; tag=out
with open(tag+'.tgt','w') as f:
    for n in ns:
        fi,any_=INF[n]; b=tab(*g,n)
        for i,k in enumerate(cls[n]):
            if n<=26 and any_[i]: f.write('%d %d %d %d %d %d\n'%((0 if mach=='E' else 1,)+k+(math.ceil(max(b[i],1)*fi[i]*(1+1e-9)),)))
with open(tag+'.fac','w') as f:
    for gi,e in enumerate((0,2,5)):
        for d in ds:
            for n in range(27): x=M[n][(e,d)][0] if n in M else 0; f.write('%d %d %d %d %d\n'%(0 if mach=='E' else 1,gi,d,n,math.ceil(x*(1+1e-6)*Q)+1 if x>0 else 0))
pickle.dump({(t,n):W[t+(n,)] for t in types for n in ns},open(tag+'.W','wb')); pickle.dump({n:cls[n] for n in ns},open(tag+'.cls','wb'))
