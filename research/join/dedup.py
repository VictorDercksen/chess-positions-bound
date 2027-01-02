#!/usr/bin/env python3
"""dedup.py DIR : while a lake build runs in the clone DIR: each finished .olean (its .trace is there) is compared with the file in use in this worktree.
Same bytes: the file in the clone becomes a hard link to it (nothing outside of the clone is changed; lean writes a new file when it compiles a module
again, so the linked file is safe). Prints the modules with other bytes. Ends when DIR/.dedup_end is there."""
import os,sys,time,filecmp
D=sys.argv[1]; L='.lake/build/lib/lean/ChessBound/'; W='/home/claude/wt-r6j/'+L; end=D+'/.dedup_end'
if os.path.exists(end): os.unlink(end)
done=set(); same=diff=none=0; saved=0
while True:
    last=os.path.exists(end)
    for f in sorted(os.listdir(D+'/'+L)) if os.path.isdir(D+'/'+L) else []:
        if not f.endswith('.olean') or f in done: continue
        p=D+'/'+L+f
        if not os.path.exists(p[:-6]+'.trace'): continue
        done.add(f); q=os.path.realpath(W+f)
        if not os.path.exists(q): none+=1; continue
        if os.path.samefile(p,q): same+=1; continue
        if filecmp.cmp(p,q,shallow=False):
            same+=1; saved+=os.path.getsize(p); os.link(q,p+'.lnk'); os.replace(p+'.lnk',p)
        else: diff+=1; print('other bytes:',f[:-6],flush=True)
    if last: break
    time.sleep(5)
print(f'dedup: {same} same bytes, {diff} other bytes, {none} without a file to compare, saved {saved/1e9:.2f} GB',flush=True)
