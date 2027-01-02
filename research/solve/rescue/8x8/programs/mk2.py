s=open('gp.cpp').read()
# proof copying
sim='''static ull simn=0,simok=0;static int SIMQ=getenv("SIMQ")?atoi(getenv("SIMQ")):60,SIMT=getenv("SIMT")?atoi(getenv("SIMT")):3;
static bool sim(const Pos&p,U h,const Pos&q,int d,int&fuel){if(PR.count(h))return true;if(INP.count(h)||d>200||--fuel<0)return false;spent+=2;vector<Ch>v;kids(p,v);
 if(p.t==ATT){auto it=PR.find(hsh(q));if(it!=PR.end()&&it->second.k<8){Mv m=it->second;for(auto&c:v)if(c.m.s==m.s&&c.m.d==m.d&&c.m.p==m.p&&c.m.k==m.k){if(sim(c.p,c.h,mk(q,m),d+1,fuel)){PR.emplace(h,c.m);return true;}break;}}
  return SIMQ&&quick(p,h,SIMQ);}
 if(v.empty()){if(!chk(p,p.t))return false;PR.emplace(h,Mv{0,0,0,9});return true;}
 if((int)v.size()>0){vector<Ch>w;kids(q,w);for(auto&c:v){if(PR.count(c.h))continue;bool ok=false,f=false;for(auto&x:w)if(x.m.s==c.m.s&&x.m.d==c.m.d&&x.m.p==c.m.p&&x.m.k==c.m.k){f=true;if(PR.count(x.h))ok=sim(c.p,c.h,x.p,d+1,fuel);break;}if(!ok&&!f&&SIMQ)ok=quick(c.p,c.h,SIMQ);if(!ok)return false;}}
 PR.emplace(h,Mv{0,0,0,8});return true;}
'''
a='static bool win(const Pos&p,U h,ull B,int d){'
assert s.count(a)==1; s=s.replace(a,sim+a)
b='ull b=min<ull>(part,B-u);if(!win(c.p,c.h,b,d+1)){'
assert s.count(b)==1
s=s.replace(b,'''ull b=min<ull>(part,B-u);if(SIMT){bool y=false;int t=0;for(size_t i=done1.size();i-->0&&t<SIMT&&!y;t++){int fuel=2000;simn++;y=sim(c.p,c.h,done1[i]->p,d+1,fuel);}if(y){simok++;continue;}}if(win(c.p,c.h,b,d+1)){done1.push_back(&c);}else{''')
c='ull part=max<ull>(100,B/(PF*v.size()));'
assert s.count(c)==1; s=s.replace(c,'vector<Ch*> done1;for(auto&c:v)if(PR.count(c.h))done1.push_back(&c);'+c)
s=s.replace('static double now(){','static int MPV=getenv("MPV")?atoi(getenv("MPV")):3;static double now(){',1)
s=s.replace('MultiPV value 3\\nisready\\n");','MultiPV value %d\\nisready\\n",MPV);')
s=s.replace('<<" "<<tsize<<" "','<<" "<<tsize<<" "<<simn<<"/"<<simok<<" "')
open('gp2.cpp','w').write(s)
