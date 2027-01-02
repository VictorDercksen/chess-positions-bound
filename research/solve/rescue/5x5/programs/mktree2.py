s=open('solve15.cpp').read()
a=s.index('t0=time(0);long BM')
b=s.rindex('#include <pthread.h>')
s=s[:a]+''' int DM=atoi(getenv("D"));
 function<void(const Pos&,int,string)> show=[&](const Pos&x,int d,string in){HH hx=h2(x);auto it=AD.find(hx.k());if(it==AD.end()){printf("%s(no advice)\\n",in.c_str());return;}if(!it->second.n){printf("%sADVICE EMPTY %s\\n",in.c_str(),fen(x).c_str());return;}Mv m=it->second.m[0];Mv l[200];Pos y[200];int n=legal(x,l,y);for(int j=0;j<n;j++)if(same(l[j],m)){vector<RP> R;int nw;HH hy=upd(hx,x,l[j]);bool ok=replies(y[j],hy,R,nw,true);int o=0;for(auto&c:R)o+=!hint.count(c.h);printf("%smove %c%d%c%d (sc %d, %d advised) ok %d: %d of %zu open\\n",in.c_str(),'a'+m.s%5,m.s/5+1,'a'+m.d%5,m.d/5+1,it->second.sc[0],it->second.n,ok,o,R.size());if(d<DM)for(auto&c:R)if(!hint.count(c.h)){printf("%s  %s ev %d men %d\\n",in.c_str(),fen(c.x).c_str(),Eng::ev(c.x),TB::men(c.x));show(c.x,d+1,in+"    ");}}};
 for(int i:root){Pos x=un(N_[i].x);printf("ROOT %s %s\\n",fen(x).c_str(),hint.count(h2(x).k())?"settled":"open");if(!hint.count(h2(x).k()))show(x,0,"");}return 0;}
'''+s[b:]
s=s.replace('#include "eng.hpp"','#include "eng.hpp"\n#include <functional>',1)
open('tree.cpp','w').write(s)
