import re
mc={}
for l in open('mc1.log'):
    m=re.match(r'conf (\d+) (\S+) \+- (\S+)',l)
    if m:mc[int(m[1])]=(float(m[2]),float(m[3]))
tot=t2=0;v=0;w=-9
for l in open('../lower/count8_all.log'):
    if l[0]=='#':continue
    p=l.split();c=int(p[0]);x=float(p[p.index('value')+1]);m,s=mc[c];tot+=x;t2+=m;v+=s*s
    w=max(w,(x-m)/s);print(c,p[1],'%.3e'%x,'%.3e +- %.1e'%(m,s),'ratio %.3f'%(x/m),'z %.1f'%((x-m)/s))
print('sum author %.5e own MC same configurations %.5e +- %.1e; largest z %.1f'%(tot,t2,v**.5,w))
