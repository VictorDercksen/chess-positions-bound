#!/usr/bin/env python3
"""link.py [N] : links .olean files of finished modules of the worktrees wt-r6e, wt-r6, wt-r7t, wt-r6t, wt-r3 into this worktree (R6J, default /home/claude/wt-r6j).
A link is made only if the source there has the same bytes as the source here and the driver there does not still have to compile the module.
Files that are not links (compiled here) are not touched. Reads only in the other worktrees. Prints what is missing (first N)."""
import os,sys,re,filecmp,subprocess
W=os.environ.get('R6J','/home/claude/wt-r6j')+'/'; L='.lake/build/lib/lean/ChessBound/'; O=['/home/claude/wt-r6e/','/home/claude/wt-r6/','/home/claude/wt-r7t/','/home/claude/wt-r6t/','/home/claude/wt-r3/']
os.makedirs(W+L,exist_ok=True)
def left(d,c):  # modules that the driver of the worktree still has to compile
    r=subprocess.run(c,shell=True,cwd=d,capture_output=True,text=True).stdout.split()
    return set(r[1:]) if r else sys.exit('no list from '+d)
GE='E7All R8Final R9Final R8CF2All R8CJ2All E7CPAll E7CPtAll R9CE3All R9CI3All'
todo={O[0]:left(O[0],f'python3 research/r6/runep.py -n {GE}'),O[1]:left(O[1],'python3 research/r6/runall.py -n $(python3 research/r6/order.py)')}
done8=set(open('/home/claude/r3/tracks/tableT8/done.txt').read().split())
def ready(o,m):
    if m.startswith('R7') and m in todo[O[1]] and o in O[:2]: return False
    if o in todo: return m not in todo[o]
    return not m.startswith('R8') or m in done8
mods=[f[:-5] for f in sorted(os.listdir(W+'ChessBound')) if f.endswith('.lean')]
n=0; miss=[]; diff=[]
for m in mods:
    p=W+L+m+'.olean'
    if os.path.exists(p) and not os.path.islink(p): continue
    for o in O:
        s=o+'ChessBound/'+m+'.lean'; q=o+L+m+'.olean'
        if not ready(o,m): continue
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
