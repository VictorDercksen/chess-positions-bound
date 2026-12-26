import sys,collections
T=8726713169886222032347729969256422370854716254
from subprocess import run
rows=[l.split(' ',2) for l in open('/home/claude/r3/bench/public.txt')]
o=run([sys.argv[1]],input=''.join(r[2] for r in rows),capture_output=True,text=True).stdout.split()
c=collections.Counter();n=collections.Counter()
for r,x in zip(rows,o):
    if x=='1': c[r[1]]+=float(r[0])/len(rows)*T; n[r[1]]+=1
for k in c: print(k,n[k],'%.3e'%c[k])
with open('surv.txt','w') as f:
    for r,x in zip(rows,o):
        if x=='1': f.write(' '.join(r))
