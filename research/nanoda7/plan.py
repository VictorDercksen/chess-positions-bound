#!/usr/bin/env python3
"""plan.py DEPS : writes plan.json, the runs for all theorems of DEPS (output of `deps`) that no finished run has accepted.
Groups are contiguous in (import order of the modules, order of DEPS inside a module). In both orders a theorem comes after those that it uses, so the runs
cannot depend on each other in a circle. A run accepted before stays valid; the plan can be made again at any time (names contain a hash of the theorems)."""
import sys,json,re,os,hashlib,collections
sys.path.insert(0,'/home/claude/wt-r6j/research/join')
import closure
from need import proved
# class: regular expression, CPU seconds for one module (measured or estimated from Lean), modules in one run, start limit in MB
CX=r'(R7CE|R7CI|R7CEs|R7CEt|R7CIt|R8CF2|R8CJ2|E7CP|E7CPt|R9CE3|R9CI3)'
CLS=[(r'(R7|R9)S\d',300,1,3000),(r'R[78]P\d\dt[0245]',400,1,3000),(r'R[78]P\d',100,2,3000),(r'(E7S|R9Q)\d',200,1,3000),(r'R7Ca\d',30,4,2400),
 (CX+r'B\d',93,4,1400),(CX+r'T\d',40,3,2400),(CX+r'U\d',60,6,2400),(CX+r'All',60,1,2400),
 (r'(R[789]P?|E7)(Top|Sop|Mop|Rop|Tab\d|PTop)',30,6,2400),(r'(R[789]|E7)Num',20,1,2400),(r'R[78]Au\d',20,6,2400),(r'(R[789]|E7)Sq',5,16,2400),
 (r'R6X[SAQ]t\d',60,27,2400),(r'R6X.p',40,1,2400),(r'R[68]X[SAQ]r\d',70,6,2400),(r'R6X.c',35,4,2400),
 (r'R[68]Cf[cd].\d',36,8,1400),(r'R6CrR\d',55,6,1400),(r'R6CrP',35,8,1400),(r'R6Cr[MD]\d',60,2,1400),(r'R6CrX\d',10,10,1400)]
def cls(m):
    for i,(r,c,k,l) in enumerate(CLS):
        if re.match(r,m): return i
    return -1
def main():
    P=proved(); th=collections.OrderedDict()
    for l in open(sys.argv[1]):
        m,n=l.split('\t')[:2]
        if n not in P: th.setdefault(m,[]).append(n)
    core=[m for m in th if not m.startswith('ChessBound')]
    mods=[m[11:] for m in th if m.startswith('ChessBound')]
    for m in sorted(mods): closure.go(m)
    runs=[]; cur=[]; cc=None; w=0
    def flush():
        nonlocal cur,w
        if cur: runs.append((cc,cur))
        cur=[]; w=0
    for m in closure.order:
        if 'ChessBound.'+m not in th: continue
        c=cls(m); z=os.path.getsize(closure.L+m+'.olean')/1e6; k=len(th['ChessBound.'+m])
        if c>=0: full=c!=cc or len(cur)>=CLS[c][2] or (cur and re.match('R[68]X',m) and m[:4]!=cur[-1][:4])
        else: full=c!=cc or (cur and (w+k>300 or z>4))
        if full: flush()
        cc=c; cur.append(m); w+=k
    flush()
    if core: runs.insert(0,(-1,None))
    out=[]
    for c,ms in runs:
        L=core if ms is None else ['ChessBound.'+m for m in ms]
        r=[n for m in L for n in th[m]]
        nm=('core' if ms is None else ms[0] if len(ms)==1 else ms[0]+'__'+ms[-1])+'_'+hashlib.sha1('\n'.join(r).encode()).hexdigest()[:6]
        open(f'groups/{nm}.txt','w').write(''.join(x+'\n' for x in r))
        est=len(ms)*CLS[c][1] if c>=0 else 30
        out.append(dict(name=nm,mods=L,n=len(r),est=est+15,limit=CLS[c][3] if c>=0 else 2400,cls=CLS[c][0] if c>=0 else 'theory'))
    json.dump(out,open('plan.json','w'),indent=0)
    s=collections.OrderedDict()
    for o in out:
        x=s.setdefault(o['cls'],[0,0,0,0]); x[0]+=1; x[1]+=len(o['mods']); x[2]+=o['n']; x[3]+=o['est']
    for k,x in s.items(): print(f'{k:32}{x[0]:4} runs {x[1]:4} modules {x[2]:7} theorems {x[3]/3600:6.2f} h CPU')
    print(len(out),'runs',f'{sum(o["est"] for o in out)/3600:.1f} h CPU')
main()
