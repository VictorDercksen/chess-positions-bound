import numpy as np
T=8726713169886222032347729969256422370854716254
L=[l.split() for l in open('/home/claude/r3/bench/public.txt')]; w=np.array([float(x[0]) for x in L]); pl=np.array([x[-2]=='-' and x[-1]=='-' for x in L])
k5=np.loadtxt('k5.txt');inv=None
for n,v in (('K',k5),('K+L1',k5*np.loadtxt('c1.txt')),('K+C2',k5*np.loadtxt('c2.txt')),('L1',np.loadtxt('c1.txt'))):
    x=w*v*pl; print(n,'plain %.4e +- %.1e'%(x.mean()*T,1.96*x.std()/len(x)**.5*T),'weights present',sorted(set(w[(v*pl)>0]))[:8], 'all %.4e'%((w*v).mean()*T))
