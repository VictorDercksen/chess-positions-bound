import re
s=open('gp2.cpp').read()
s=s.replace('struct Adv{int n=0;','struct Adv{int n=0;int nd=0;')
a='auto it=AD.find(h);if(it!=AD.end())return it->second;'
assert s.count(a)==1
s=s.replace(a,'auto it=AD.find(h);if(it!=AD.end()&&(nodes<it->second.nd*RA||(it->second.n&&abs(it->second.sc[0])>20000)))return it->second;')
s=s.replace('static double now(){','static int RA=getenv("RA")?atoi(getenv("RA")):8;static double EF=getenv("EF")?atof(getenv("EF")):1;static int EM=getenv("EM")?atoi(getenv("EM")):3000000;static double now(){',1)
b='const Adv&A=ask(p,h,SFN);spent+=SFN/10;'
assert s.count(b)==1
s=s.replace(b,'int nn=max<double>(SFN,min<double>(EM,B*EF));ull a0=asked;const Adv A=ask(p,h,nn);if(asked!=a0)spent+=nn/10;')
open('gp3.cpp','w').write(s)
