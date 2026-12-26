import sys,numpy as np
av=sys.argv[:]; exec(open('pred.py').read())
L=[l.split() for l in open('/home/claude/r3/bench/public.txt')]; w=np.array([float(x[0]) for x in L]); pl=np.array([x[-2]=='-' and x[-1]=='-' for x in L])
s=pl&(np.loadtxt('k5.txt')>0)&(np.loadtxt('c%s.txt'%av[-1])>0) if False else pl&(np.loadtxt('k5.txt')>0)&(np.loadtxt('c1.txt' if av[2]=='1' else 'c2.txt')>0)
ww=w[s]; assert len(ww)==len(r),(len(ww),len(r)); T=8726713169886222032347729969256422370854716254
print('weighted loss %.4f, predicted bound %.4e +- %.1e'%((ww*r).sum()/ww.sum(),(ww*r).sum()/len(w)*T,1.96*T*np.sqrt((ww*ww*r*r).sum())/len(w)))
