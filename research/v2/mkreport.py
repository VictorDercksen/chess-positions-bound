import re,os
P=[l.split() for l in open('pairs17.txt')];nm=lambda s:'abcdefgh'[int(s)%8]+str(int(s)//8+1)
q={};c={}
for l in open('countB.log'):
    m=re.match(r'(c?)(\d+) groups.*share ([\d.]+): positive (\S+) negative (\S+) result (\S+)',l)
    if m: (c if m[1] else q)[int(m[2])]=(float(m[6]),float(m[4]),float(m[5]),float(m[3]))
S={}
if os.path.exists('size.log'):
    for l in open('size.log'):
        m=re.match(r'\d+ (\w\d\w\d) quiet (\S+) \+- (\S+)  check (\S+) \+- (\S+)',l)
        if m: S[m[1]]=(float(m[2]),float(m[3]),float(m[4]),float(m[5]))
ids=[i for i in range(len(P)) if i!=12];pend=[i for i in ids if i not in q]
Q=sum(q[i][0] for i in ids if i in q);C=sum(c[i][0] for i in ids if i in c)
fl=lambda x:'%.2fe%d'%(int(x*(1-1e-6)/10**(len(str(int(x)))-3))/100,len(str(int(x)))-1) if x>0 else '0'
T=['| class | V2q, lower bound | V2c, lower bound | V2q sampled | V2c sampled |','|---|---|---|---|---|']
for i in ids:
    n=nm(P[i][0])+nm(P[i][1]);s=S.get(n);T.append('| %s | %s | %s | %s | %s |'%(n,'%.4g'%q[i][0] if i in q else 'pending','%.4g'%c[i][0] if i in c else 'pending (0 used)','%.3g +- %.1g'%s[:2] if s else '','%.3g +- %.1g'%s[2:] if s else ''))
T.append('| sum | %.6g | %.6g | %s | %s |'%(Q,C,'%.4g'%sum(s[0] for s in S.values()) if S else '','%.4g'%sum(s[2] for s in S.values()) if S else ''))
t=open('report_template.md').read()
t=t.replace('@@Q@@','at least **%s**%s'%(fl(Q),' (classes still running: %d)'%len(pend) if pend else '')).replace('@@C@@','at least **%s** (%d of 18 classes summed)'%(fl(C),len([i for i in ids if i in c]))).replace('@@T@@','at least %s'%fl(Q+C))
t=t.replace('@@S@@','%.3g%s'%(sum(s[0] for s in S.values()),'' if len(S)==18 else ' (%d of 18 classes)'%len(S)))
t=t.replace('@@INT@@',str(int(Q*(1-1e-6)/1e36))+'0'*36).replace('@@SC@@','%.3g'%sum(s[2] for s in S.values()))
t=t.replace('@@TABLE@@','\n'.join(T)).replace('@@TESTS@@',open('tests.txt').read() if os.path.exists('tests.txt') else 'pending').replace('@@G@@',open('g.txt').read().strip() if os.path.exists('g.txt') else 'pending')
open('REPORT.md','w').write(t);print('quiet',Q,'check',C,'pending',pend,'below sample:',[(nm(P[i][0])+nm(P[i][1]),round(q[i][0]/S[nm(P[i][0])+nm(P[i][1])][0],3)) for i in ids if i in q and nm(P[i][0])+nm(P[i][1]) in S])
