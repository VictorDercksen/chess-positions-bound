"""Score a necessary condition for legality.
usage: python3 score.py [--hidden] CMD...
CMD reads FENs (board turn castling ep), one per line, and prints 1 (may be legal) or 0 (illegal) per line.
Any rejected legal position means the condition is WRONG (not merely weak)."""
import sys,subprocess,collections,math
a=sys.argv[1:]; hid=a[0]=='--hidden'; a=a[hid:]
B='/home/claude/r3/'; files=[B+'holdout/hidden.txt',B+'holdout/legal_hidden.txt'] if hid else [B+'bench/public.txt',B+'bench/legal_public.txt']
T=8726713169886222032347729969256422370854716254
def run(f):
    rows=[l.rstrip('\n').split(' ',2) for l in open(f)]
    r=subprocess.run(a,input='\n'.join(x[2] for x in rows)+'\n',capture_output=True,text=True)
    out=r.stdout.split(); assert len(out)==len(rows),(len(out),len(rows),r.stderr[-500:]); return rows,out
rows,out=run(files[0]); n=len(rows); s=s2=0; tot=collections.Counter(); ok=collections.Counter(); bad=[]
for (w,l,f),o in zip(rows,out):
    w=float(w); tot[l]+=1
    if o=='1': ok[l]+=1; s+=w; s2+=w*w
    elif l=='L': bad.append(f)
rl,ol=run(files[1]); bad+=[x[2] for x,o in zip(rl,ol) if o!='1']
m=s/n; se=math.sqrt((s2/n-m*m)/n)
print(f'legal positions rejected: {len(bad)} of {tot["L"]+len(rl)}  (must be 0)'); [print('   ',b) for b in bad[:5]]
print(f'estimated size of surviving set: {m*T:.4e} +- {1.96*se*T:.1e} (95%)')
for l in tot: print(f'   {l:9} pass {ok[l]:6} of {tot[l]}')
