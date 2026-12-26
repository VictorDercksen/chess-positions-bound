import subprocess,math
T=8726713169886222032347729969256422370854716254
rows=[l.rstrip('\n').split(' ',2) for l in open('/home/claude/r3/bench/public.txt')];n=len(rows)
def run(cmd): return subprocess.run(cmd,input='\n'.join(r[2] for r in rows)+'\n',capture_output=True,text=True).stdout.split()
pl=[r[2].endswith(' - -') for r in rows]; w=[float(r[0]) for r in rows]
o=run(['./filt3','7'])
def est(sel): 
    s=sum(sel);v=sum(x*x for x in sel); return s/n*T,T*math.sqrt(v-s*s/n)/n
inv=run(['./filt','0'])
e,se=est([x if a and b=='1' else 0 for x,a,b in zip(w,pl,inv)]); print('plain Inv: sample %.5e +- %.1e (1 s.e.), exact 1.19767e45, deviation %.2f s.e.'%(e,se,(e-1.19767e45)/se))
import collections
# men count check of whole sample and weights
print('sum weights',sum(w)/n,'plain fraction',sum(x for x,a in zip(w,pl) if a)/n)
