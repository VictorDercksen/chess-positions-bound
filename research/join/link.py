#!/usr/bin/env python3
"""link.py : links .olean files of the finished modules of wt-r6, wt-r6t, wt-r3 into this worktree (R6J, default /home/claude/wt-r6j).
A link is made only if the source there has the same bytes as the source here; modules that runall.py still has to compile are left out.
Files that are not links (compiled here) are not touched. Reads only in the other worktrees. Prints what is missing."""
import os,sys,re,filecmp,subprocess
W=os.environ.get('R6J','/home/claude/wt-r6j')+'/'; L='.lake/build/lib/lean/ChessBound/'; O=['/home/claude/wt-r6/','/home/claude/wt-r6t/','/home/claude/wt-r3/']
os.makedirs(W+L,exist_ok=True)
r=subprocess.run('python3 research/r6/runall.py -n $(python3 research/r6/order.py)',shell=True,cwd=O[0],capture_output=True,text=True).stdout
todo=set(r.split()[1:]) if r else sys.exit('no list of runall.py')
mods=[f[:-5] for f in sorted(os.listdir(W+'ChessBound')) if f.endswith('.lean')]
n=0; miss=[]; diff=[]
for m in mods:
    p=W+L+m+'.olean'
    if os.path.exists(p) and not os.path.islink(p): continue
    for o in O:
        s=o+'ChessBound/'+m+'.lean'; q=o+L+m+'.olean'
        if o==O[0] and m in todo: continue
        if os.path.exists(q) and os.path.exists(s) and filecmp.cmp(s,W+'ChessBound/'+m+'.lean',shallow=False):
            q=os.path.realpath(q)
            if os.path.islink(p):
                if os.readlink(p)==q: break
                os.unlink(p)
            os.symlink(q,p); n+=1; break
    else:
        if os.path.islink(p): os.unlink(p)
        miss.append(m)
print(len(mods),'modules, new links',n,', without .olean',len(miss),':',' '.join(miss[:int(sys.argv[1]) if len(sys.argv)>1 else 12]))
