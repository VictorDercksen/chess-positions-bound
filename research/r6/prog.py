#!/usr/bin/env python3
# prog.py : state of the runs: values so far from the steps log, compared with the floating point values of the good shapes (s2/evg.out), time and disk
import re,os,glob
R='/home/claude/wt-r6/'; B=R+'.lake/build/lib/lean/ChessBound/'
v={}
for l in open(R+'.lake/build/r7.steps'):
    m=re.match(r'(s[123]_\d\d_\d\d(?:_\d\d)?) (\d+) (.*)',l)
    if m: v[m[1]]=(int(m[2]),m[3])
def done(n):  # the module of a pair is compiled
    a=n.split('_'); F,R0=a[1]; f,r=int(a[2][0]),int(a[2][1]); x,y=min(f,7-f),min(r,7-r); p,q=min(x,y),max(x,y)
    t=(0 if q==0 else 1 if q==1 else 2) if p==0 else (3 if q==1 else 4) if p==1 else 5
    return os.path.exists(B+(f"R7S{F}{R0}{'E' if t<3 else 'I'}" if a[0]=='s1' else f"R7P{F}{R0}t{t}")+'.olean')
ref={}
for l in open('/home/claude/r3/tracks/r6/lean/s2/evg.out'):
    a=l.split(); ref[f's1_{a[0]}_{a[1]}']=float(a[2])
for k,name in (('s1','S1, at most one checker'),('s2','S2, two checkers')):
    x={n:c for n,c in v.items() if n.startswith(k) and done(n)}
    s=sum(c[0] for c in x.values()); print(f'{name}: {len(x)} of 1806 pairs, sum x 4 = {4*s:.5e}')
    if k=='s1' and x:
        y=[n for n in x if n in ref]; g=sum(ref[n] for n in y); w=sum(x[n][0] for n in y)
        if g: print(f'  same pairs, good shapes in C++: {4*g:.5e}, Lean / C++ = {w/g:.6f} (surplus and old term included)')
if len(ref)==1806: print(f'S1, good shapes, all pairs in C++: {4*sum(ref.values()):.5e}')
x=[c[0] for n,c in v.items() if n.startswith('s3')]; print(f'castling: {len(x)} pairs, sum {sum(x):.4e}')
z=glob.glob(B+'R7*.olean'); print(f'R7 modules {sum(os.path.getsize(i) for i in z if not os.path.islink(i))/1e9:.2f} GB, {len(z)} files')
