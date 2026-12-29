#!/usr/bin/env python3
"""need.py DEPS : theorems of DEPS that no finished run (old library runs, runs here) has accepted; per module: number, size of the .olean."""
import json,glob,sys,os,collections
def runs():
    skip=set(open('/home/claude/r3/tracks/nanoda7/skip.txt').read().split()) if os.path.exists('/home/claude/r3/tracks/nanoda7/skip.txt') else set()
    return [f for f in sorted(glob.glob('/home/claude/r3/tracks/nanoda/runs/lib*.json')+glob.glob('/home/claude/r3/tracks/nanoda7/runs/*.json')) if os.path.basename(f)[:-5] not in skip]
def proved():
    s=set()
    for f in runs(): s|={n for n,(k,h) in json.load(open(f))['decls'].items() if k=='thm'}
    return s
if __name__=='__main__':
    P=proved(); c=collections.Counter(); a=0
    for l in open(sys.argv[1]):
        m,n=l.rstrip('\n').split('\t')[:2]; a+=1
        if n not in P: c[m]+=1
    O='/home/claude/wt-r6j/.lake/build/lib/lean/'
    t=0; g=collections.defaultdict(lambda:[0,0,0])
    import re
    for m,k in c.items():
        z=os.path.getsize(O+m.replace('.','/')+'.olean')/1e6 if m.startswith('ChessBound') else 0; t+=z
        q=g[re.sub(r'\d+[A-Za-z]?_?\d*$','',m)]; q[0]+=1;q[1]+=k;q[2]+=z
    print('theorems',a,'open',sum(c.values()),'modules',len(c),'olean MB',round(t))
    for x,(i,k,z) in sorted(g.items(),key=lambda y:-y[1][2])[:45]: print(f'{x:28}{i:4} modules {k:7} theorems {z:8.0f} MB')
