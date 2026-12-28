#!/usr/bin/env python3
"""closure.py ROOT... : modules that the roots import, in import order; marks: kind and whether an .olean is there."""
import re,os,sys
W=os.environ.get('R6J','/home/claude/wt-r6j')+'/'; L=W+'.lake/build/lib/lean/ChessBound/'
seen=set(); order=[]; imp={}
def go(m):
    st=[(m,None)]
    while st:
        m,it=st.pop()
        if it is None:
            if m in seen: continue
            seen.add(m); imp[m]=re.findall(r'^import ChessBound\.(\w+)',open(W+'ChessBound/'+m+'.lean').read(),re.M); it=iter(imp[m])
        for x in it:
            if x not in seen: st.append((m,it)); st.append((x,None)); break
        else: order.append(m)
if __name__=='__main__':
    for r in sys.argv[1:]: go(r)
    k={}
    for m in order:
        c=re.sub(r'[\d_x]+[a-zA-Z]?\d*$','',m)
        a=k.setdefault(c,[0,0,0]); a[0]+=1
        if os.path.exists(L+m+'.olean'): a[1]+=1; a[2]+=os.path.getsize(L+m+'.olean')
    for c,a in sorted(k.items(),key=lambda x:-x[1][2]): print(f'{c:12} {a[0]:4} modules {a[1]:4} compiled {a[2]/1e6:8.0f} MB')
    print(len(order))
