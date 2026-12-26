import re
seen=[]
for fn in('suite.txt','suite3.txt'):
    for l in open(fn):
        if 'macros=' not in l:continue
        n,b,f=l.split()[:3]
        if fn=='suite.txt' and n.endswith('cage'):continue
        d={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',l)};S=eval(b.replace('x','*'));men=sum(c.isalpha() for c in f)
        cas='cas1' in l;db='dbl1' in l;pr=re.search(r'promo (\w+)',l)[1]
        print('| %s | %s | `%s` %s%s%s | %d/%d | %d/%d | %d | %d | %d | %d | %d | %d | %d (%d) |'%(n,b,f,pr,' dbl' if db else '',' castle' if cas else '',men,S,d['rmacros'],d['macros'],d['V'],d['L1']-d['reach'],d['live']-d['reach'],d['G']-d['reach'],d['reach'],d['nsc'],d['roots'],d['rootPts']))
