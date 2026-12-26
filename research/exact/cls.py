import sys,re
from collections import Counter
for v in sys.argv[1:]:
    C=Counter();ex={}
    try:f=open(f'out/{v}.exc')
    except:continue
    for l in f:
        if l[0]=='X':continue
        kind,size,mr,tempo,rest=l.split(' ',4);size=int(size)
        rep,rest2=rest.split(' frozen ');fr,pw=rest2.split(' | pawns ')
        fr=fr.split()[0];rep_=rep.split()[0]
        nonp=[c for c in fr if c not in './Pp']
        men=[c for c in rep_ if c not in './Pp']
        t='micro(<=12)' if size<=12 else ('cage(N,B,R,Q frozen)' if any(c not in 'Kk' for c in nonp) else ('king frozen' if nonp else ('tempo' if tempo=='tempo1' else 'free')))
        if kind=='RCH':k=(kind,'')
        else:k=(kind,t+(' Munreached' if mr=='mreach0' else ''))
        C[k,0]+=1;C[k,1]+=size
        if size>ex.get(k,(0,))[0]:ex[k]=(size,rep,fr)
    print('==',v)
    for k in sorted({a for a,_ in C}):print('  %-5s %-34s comps %6d positions %10d  largest %s'%(k[0],k[1],C[k,0],C[k,1],ex[k]))
