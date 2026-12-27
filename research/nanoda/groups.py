#!/usr/bin/env python3
"""Divides the library theorems (logs/lib.theorems) into groups of whole modules in import order; writes groups/*.txt and plan.txt."""
import re,os,collections
S='/home/claude/wt-r3/'; O=S+'.lake/build/lib/lean/'
os.makedirs('groups',exist_ok=True)
th=collections.defaultdict(list)
for l in open('logs/lib.theorems'):
    m,n=l.rstrip('\n').split(' ',1); th[m].append(n)
order=[]; seen=set()
def go(m):
    if m in seen or not m.startswith('ChessBound'): return
    seen.add(m)
    for x in re.findall(r'^import (\S+)',open(S+m.replace('.','/')+'.lean').read(),re.M): go(x)
    order.append(m)
go('ChessBound.R5Final')
core=[m for m in th if not m.startswith('ChessBound')]
groups=[core]; cur=[]; w=sz=0
for m in order:
    if m not in th or m=='ChessBound.R5Final': continue
    s=os.path.getsize(O+m.replace('.','/')+'.olean')/1e6
    if cur and (w+len(th[m])>260 or sz+s>12): groups.append(cur); cur=[]; w=sz=0
    cur.append(m); w+=len(th[m]); sz+=s
groups.append(cur)
plan=[]
for i,g in enumerate(groups):
    open(f'groups/lib{i:02}.txt','w').write(''.join(n+'\n' for m in g for n in th[m]))
    plan.append(f'lib{i:02} {" ".join(g)} --check= --roots=groups/lib{i:02}.txt --')
    print(i,sum(len(th[m]) for m in g),len(g),g[0],g[-1])
plan.insert(0,'final ChessBound.R5Final --check=ChessBound.R5Final -- Chess.reachable_card_joint')
for f in range(8):
    for r in range(8): plan.append(f'sq{f}{r} ChessBound.R5Sq{f}{r} --check=ChessBound.R5Sq{f}{r} -- Chess.R5.sq{f}{r}')
open('plan.txt','w').write('\n'.join(plan)+'\n')
