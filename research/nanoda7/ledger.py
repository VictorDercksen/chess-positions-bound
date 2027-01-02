#!/usr/bin/env python3
"""Bookkeeping for the modular check. Uses only the export files (the bytes that nanoda reads) and nanoda's results.

ledger.py scan EXPORT OUT.json          canonical hash of each declaration of an export file
ledger.py close TARGET RUN.json...      closes the runs: see close() for the conditions
ledger.py same A.json B.json            both files have the same declarations with the same hashes

Hash: SHA-256 over the tree of an expression, all names and universe levels in full, every number in full.
Left out: names of bound variables, binder infos and the nondep mark of let (they do not enter type checking).
"""
import sys,json,hashlib,re
STD={'propext','Classical.choice','Quot.sound'}
sha=hashlib.sha256
def die(m): print('REFUSED:',m); sys.exit(1)

def H(tag,*parts):
    h=sha(tag.encode()+b'\0')
    for p in parts:
        if isinstance(p,(list,tuple)): p=H('L',*p)
        elif p is True: p=b'T'
        elif p is False: p=b'F'
        elif isinstance(p,int): p=b'%d'%p
        elif isinstance(p,str): p=p.encode('utf-8','surrogatepass')
        h.update(b'%d:'%len(p)); h.update(p)
    return h.digest()

def scan(path):
    N=[H('anon')]; S=['']; L=[H('zero')]; E=[]; D={}; order=[]
    F=sha(); nat=re.compile(rb'\{"ie":(\d+),"natVal":"(0|[1-9][0-9]*)"\}\n\Z')
    natl=0
    def new(lst,idx,h):
        if idx!=len(lst): die(f'numbering {idx}')
        lst.append(h)
    def ref(lst,i):
        if type(i) is not int or not 0<=i<len(lst): die(f'reference {i}')
        return lst[i]
    n=lambda i:ref(N,i); l=lambda i:ref(L,i); e=lambda i:ref(E,i)
    ns=lambda x:[n(i) for i in x]
    def decl(i,kind,h):
        s=S[i]
        if s in D: die('declared twice: '+s)
        D[s]=[kind,h.hex()]
    def keys(d,*k):
        if set(d)!=set(k): die(f'fields {sorted(d)}')
    first=True
    with open(path,'rb') as f:
        for line in f:
            F.update(line)
            m=nat.match(line)
            if m:
                natl+=len(m[2]); new(E,int(m[1]),H('nat',m[2])); continue
            o=json.loads(line)
            if first:
                if list(o)!=['meta']: die('no meta')
                meta=o['meta']; first=False; continue
            if 'ie' in o:
                i=o.pop('ie'); (k,v),=o.items()
                if k=='app': keys(v,'fn','arg'); h=H('app',e(v['fn']),e(v['arg']))
                elif k=='const': keys(v,'name','us'); h=H('const',n(v['name']),[l(u) for u in v['us']])
                elif k=='bvar':
                    if type(v) is not int: die('bvar')
                    h=H('bvar',v)
                elif k in('lam','forallE'): keys(v,'name','type','body','binderInfo'); n(v['name']); h=H(k,e(v['type']),e(v['body']))
                elif k=='letE': keys(v,'name','type','value','body','nondep'); h=H(k,e(v['type']),e(v['value']),e(v['body']))
                elif k=='proj': keys(v,'typeName','idx','struct'); h=H(k,n(v['typeName']),v['idx'],e(v['struct']))
                elif k=='sort': h=H('sort',l(v))
                elif k=='strVal': h=H('str',v)
                else: die('expression '+k)
                new(E,i,h)
            elif 'in' in o:
                i=o.pop('in'); (k,v),=o.items()
                if k=='str': keys(v,'pre','str'); h=H('nstr',n(v['pre']),v['str']); s=v['str']
                elif k=='num': keys(v,'pre','i'); h=H('nnum',n(v['pre']),v['i']); s=str(v['i'])
                else: die('name '+k)
                new(N,i,h); p=S[v['pre']]; S.append(p+'.'+s if v['pre'] else s)
            elif 'il' in o:
                i=o.pop('il'); (k,v),=o.items()
                if k=='succ': h=H(k,l(v))
                elif k in('max','imax'): h=H(k,l(v[0]),l(v[1]))
                elif k=='param': h=H(k,n(v))
                else: die('level '+k)
                new(L,i,h)
            else:
                (k,v),=o.items()
                if k in('axiom','thm'):
                    if k=='axiom':
                        keys(v,'name','levelParams','type','isUnsafe')
                        if v['isUnsafe']: die('unsafe')
                    else: keys(v,'name','levelParams','type','value','all'); e(v['value'])
                    decl(v['name'],k,H('statement',n(v['name']),ns(v['levelParams']),e(v['type'])))
                elif k=='def':
                    keys(v,'name','levelParams','type','value','hints','safety','all')
                    if v['safety']!='safe': die('not safe')
                    decl(v['name'],k,H(k,n(v['name']),ns(v['levelParams']),e(v['type']),e(v['value']),json.dumps(v['hints'],sort_keys=True),ns(v['all'])))
                elif k=='opaque':
                    keys(v,'name','levelParams','type','value','isUnsafe','all')
                    if v['isUnsafe']: die('unsafe')
                    decl(v['name'],k,H(k,n(v['name']),ns(v['levelParams']),e(v['type']),e(v['value']),ns(v['all'])))
                elif k=='quot':
                    keys(v,'name','levelParams','type','kind')
                    decl(v['name'],k,H(k,n(v['name']),ns(v['levelParams']),e(v['type']),v['kind']))
                elif k=='inductive':
                    keys(v,'types','ctors','recs'); parts=[]
                    for part in('types','ctors','recs'):
                        for d in v[part]:
                            if d['isUnsafe']: die('unsafe')
                            r=[part]
                            for f_ in sorted(d):
                                x=d[f_]; r.append(f_)
                                if f_ in('name','induct'): r.append(n(x))
                                elif f_ in('levelParams','all','ctors'): r.append(ns(x))
                                elif f_=='type': r.append(e(x))
                                elif f_=='rules':
                                    for q in x: keys(q,'ctor','nfields','rhs'); r.append([n(q['ctor']),q['nfields'],e(q['rhs'])])
                                elif type(x) in(int,bool): r.append(x)
                                else: die('field '+f_)
                            parts.append(H('part',*r))
                    h=H('inductive',*parts)
                    for part in('types','ctors','recs'):
                        for d in v[part]: decl(d['name'],part,h)
                else: die('declaration '+k)
    if len(set(S))!=len(S): die('two names are printed alike')
    return dict(export_sha256=F.hexdigest(),expressions=len(E),digits=natl,declarations=len(D),decls=D)

def close(target,files):
    """Conditions: (1) every run: nanoda, exit 0, "Checked n declarations", n = number in the export, SHA-256 of the file as scanned;
    (2) a definition, inductive type, opaque or quotient has the same hash in all runs, and no name has two kinds
    (only theorem/axiom); (3) statement of a theorem or axiom the same in all runs; (4) a run is closed if each of its axioms is
    standard or was accepted as a theorem in a run closed before (so there is no circle); all runs must close;
    (5) the target is a theorem of one of the runs."""
    runs={f:json.load(open(f)) for f in files}
    glob={}; ok=True
    for f,r in runs.items():
        c=r.get('nanoda',{})
        m=re.search(r'^Checked (\d+) declarations with no (typechecker )?errors',c.get('output',''),re.M)
        if c.get('exit')!=0 or not m or int(m[1])!=r['declarations'] or c.get('export_sha256')!=r['export_sha256']:
            die(f'{f}: not accepted by nanoda')
        for s,(k,h) in r['decls'].items():
            k2='statement' if k in('axiom','thm') else k
            g=glob.setdefault(s,(k2,h,f))
            if g[:2]!=(k2,h): print(f'DIFFERENT: {s}: {g[2]} and {f}'); ok=False
    if not ok: die('declarations differ')
    proved=set(); left=dict(runs); order=[]
    while left:
        done=[f for f,r in left.items() if all(s in STD or s in proved for s,(k,h) in r['decls'].items() if k=='axiom')]
        if not done:
            f,r=min(left.items(),key=lambda x:x[0])
            for f,r in left.items():
                miss=[s for s,(k,h) in r['decls'].items() if k=='axiom' and s not in STD and s not in proved]
                print(f'OPEN {f}: {len(miss)} assumptions without proof, for example {miss[:3]}')
            die('not closed')
        for f in done:
            proved|={s for s,(k,h) in left.pop(f)['decls'].items() if k=='thm'}; order.append(f)
    if target not in proved: die('target not proved')
    std={s for r in runs.values() for s,(k,h) in r['decls'].items() if k=='axiom' and s in STD}
    kinds={}
    for k,h,f in glob.values(): kinds[k]=kinds.get(k,0)+1
    print(f'CLOSED: {target}\n  statement hash {glob[target][1]}\n  runs {len(runs)}, names {len(glob)}, theorems accepted {len(proved)}, kinds {kinds}\n  axioms left: {sorted(std)}\n  order: {" ".join(order)}')

if __name__=='__main__':
    a=sys.argv
    if a[1]=='scan': json.dump(scan(a[2]),open(a[3],'w'))
    elif a[1]=='close': close(a[2],a[3:])
    elif a[1]=='same':
        x,y=(json.load(open(f)) for f in a[2:4])
        if x['decls']!=y['decls'] or x['expressions']!=y['expressions']: die('different')
        print('same:',x['declarations'],'declarations,',x['expressions'],'expressions')
