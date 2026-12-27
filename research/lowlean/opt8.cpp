// Search with state-dependent paths ("cond" engine), full stock, all box codes. Incremental evaluation on active states.
#define NOCMAIN
#include "cert.cpp"
static vector<int> curBox; // order of the six box squares, part of the configuration
struct Net{int nc,Z;vector<int>rad,w,first,col;vector<array<unsigned char,14>>dg;vector<int>codes;vector<float>cw;vector<Src>S;};
static Net net;
static bool valid3(const Cfg&c);
static void mknet(const Cfg&c,bool box){auto&n=net;n.S=srcs(c);n.nc=c.okind.size()+2;n.rad.assign(n.nc,6);for(int h=2;h<n.nc;h++)n.rad[h]=c.okind[h-2].size()+1;n.w.assign(n.nc,1);n.Z=1;for(int h=0;h<n.nc;h++){n.w[h]=n.Z;n.Z*=n.rad[h];}
 n.first.assign(n.nc,0);n.col.assign(n.nc,0);for(size_t j=0;j<n.S.size();j++)if(n.S[j].idx==0){n.first[n.S[j].chain]=j;n.col[n.S[j].chain]=n.S[j].col;}
 n.dg.resize(n.Z);for(int q=0;q<n.Z;q++)for(int h=0;h<n.nc;h++)n.dg[q][h]=q/n.w[h]%n.rad[h];
 n.codes.clear();if(!box){n.codes.push_back(0);return;}
 vector<int> cd[2];for(int a=0;a<2;a++)for(int x=0;x<64;x++){int q=0;bool ok=true;int sq[3]={a?48:6,a?57:15,a?49:14};for(int i=0;i<3&&ok;i++){int k=x>>(2*i)&3;ok=false;for(int h=2;h<n.nc;h++){int j=n.first[h];if(n.S[j].col!=a)continue;int d=q/n.w[h]%n.rad[h];if(d+1>=n.rad[h]||n.S[j+d].kind!=k)continue;if(k==B&&((n.S[j+d].pos/8+n.S[j+d].pos)&1)!=((sq[i]/8+sq[i])&1))continue;q+=n.w[h];ok=true;break;}}if(ok)cd[a].push_back(q);}
 for(int x:cd[0])for(int y:cd[1])n.codes.push_back(x+y);}
// box words that can be placed, as states with multiplicity
static D boxCodes(const Cfg&c,const vector<int>&box,vector<int>&codes,vector<float>&cw){setup(c);U und=0;for(int s:c.order)und|=1ULL<<s;for(int s:box)und|=1ULL<<s;auto&n=net;auto S=srcs(c);
 codes.clear();cw.clear();Abs A0=around(0,~0u,0,-1);if(!calm(A0,1,7)||!calm(A0,0,56))return 0;
 map<int,D>cu;cu[0]=1;U filled=0;for(int t:box){und&=~(1ULL<<t);int a=t<32?0:1;map<int,D>nx;for(auto&[q,f]:cu){u32 Un=0;for(int h=0;h<n.nc;h++)for(int m=q/n.w[h]%n.rad[h];m+1<n.rad[h];m++)Un|=1u<<(n.first[h]+m);
   for(int h=2;h<n.nc;h++){if(n.col[h]!=a)continue;int d=q/n.w[h]%n.rad[h];if(d+1>=n.rad[h])continue;int j=n.first[h]+d;vector<int>p;if(findPath(j,t,S[j].kind,und,Un,true,filled,p))nx[q+n.w[h]]+=f;}}
  cu=nx;filled|=1ULL<<t;if(cu.empty())return 0;}
 D r=0;for(auto&[q,f]:cu){codes.push_back(q);cw.push_back(f);r+=f;}return r;}
struct Lev{vector<unsigned>ok;vector<float>V;};
static vector<vector<int>> act; // active states by level
static vector<Lev*> pool;static int actver=0;
struct Rel{int lev,ver;vector<int>a;void operator()(Lev*L){if(ver==actver){for(int q:act[lev]){L->V[q]=0;L->ok[q]=0;}}else{fill(L->V.begin(),L->V.end(),0);fill(L->ok.begin(),L->ok.end(),0);}pool.push_back(L);}};
static shared_ptr<Lev> fresh(int lev){Lev*L;if(pool.empty()){L=new Lev;}else{L=pool.back();pool.pop_back();}if((int)L->V.size()!=net.Z){L->V.assign(net.Z,0);L->ok.assign(net.Z,0);}return shared_ptr<Lev>(L,Rel{lev,actver,{}});}
static vector<shared_ptr<Lev>> cur;
const int NR=3;
static int ordIdx[64];
static void setIdx(const Cfg&c){for(int&x:ordIdx)x=-1;for(size_t i=0;i<c.order.size();i++)ordIdx[c.order[i]]=i;}
// place of man j at level i, after a move that is made because its square is decided now
static int placeAt(const Cfg&c,const vector<Src>&S,int j,int i){auto&s=S[j];if(s.kind==P||c.rel.empty())return s.pos;int x=s.pos;const auto&u=c.rel[s.chain-2];for(int z=0;z<NR&&ordIdx[x]<=i;z++){int y=u[s.idx*NR+z];if(y<0||ordIdx[y]<=ordIdx[x])break;x=y;}return x;}
static void floods(const Cfg&c,const vector<Src>&S0,int i,U rem,Lev&L){auto&n=net;int t=c.order[i];U T=1ULL<<t;
 vector<Src> S=S0;int own=-1;vector<int> owns;for(size_t j=0;j<S.size();j++){int b=placeAt(c,S0,j,i-1);S[j].pos=placeAt(c,S0,j,i);if(b==t)owns.push_back(j);}
 if(!owns.empty()){own=owns[0];for(int j:owns)if(S[j].pos!=t)own=j;}
 bool moved=own>=0&&S[own].pos!=t;int oh=own>=0?S[own].chain:0,om=own>=0?S[own].idx:0;U Y=moved?1ULL<<S[own].pos:0;
 // digit -> representative digit with the same undecided waiting men
 int repd[14][8];U um[14][8];for(int h=0;h<n.nc;h++)for(int d=0;d<n.rad[h];d++){U u=0;for(int m=d;m+1<n.rad[h];m++)u|=(1ULL<<S[n.first[h]+m].pos)&(rem|T);um[h][d]=u;}
 // next man of the chain matters too, so states are grouped only by the waiting mask for the floods
 static vector<int> stamp;static vector<array<U,8>> memo;static int st=0;if((int)stamp.size()<n.Z){stamp.assign(n.Z,0);memo.resize(n.Z);}st++;
 for(int h=0;h<n.nc;h++)for(int d=0;d<n.rad[h];d++){repd[h][d]=d;for(int e=0;e<d;e++)if(um[h][e]==um[h][d]){repd[h][d]=e;break;}}
 for(int q:act[i]){auto&g=n.dg[q];U un=0;int rq=0;for(int h=0;h<n.nc;h++){un|=um[h][g[h]];rq+=repd[h][g[h]]*n.w[h];}
  bool here=own>=0&&g[oh]<=om;{bool dead=false;for(int j:owns)if(j!=own&&g[S[j].chain]<=S[j].idx){int hh=S[j].chain;L.ok[q]=here?((1u<<31)|15):((1u<<31)|(g[hh]==S[j].idx?1u<<30:0)|hh);dead=true;break;}if(dead)continue;}unsigned frozen=(1u<<31)|(g[oh]==om?1u<<30:0)|oh;if(here&&!moved){L.ok[q]=frozen;continue;}
  if(here){U oth=0;for(int h=0;h<n.nc;h++)for(int m=g[h];m+1<n.rad[h];m++)if(n.first[h]+m!=own)oth|=1ULL<<S[n.first[h]+m].pos;if(oth&Y){L.ok[q]=frozen;continue;}}
  U E0=(rem&~un)|T;auto&F=memo[rq];if(stamp[rq]!=st){stamp[rq]=st;for(auto&x:F)x=~0ULL;}
  if(here){int a=S[own].col,k=S[own].kind;U bad=k==N?(a?NB:NW):0;U f=(bad&T)?0:flood(k,t,E0&~bad);if(!(att(k,S[own].pos,E0&~bad)&f)){L.ok[q]=frozen;continue;}}
  bool noWR=t+c.tb[0]==63||t+c.tb[1]==63;
  unsigned b=0;for(int h=0;h<n.nc;h++){int m=g[h];if(m+1>=n.rad[h])continue;auto&s=S[n.first[h]+m];if(!(rem>>s.pos&1))continue;int a=s.col;
   auto fl=[&](int k){U&f=F[k==N?a*4+N:k];if(f==~0ULL){U bad=k==N?(a?NB:NW):0;f=(bad&T)?0:flood(k,t,E0&~bad);}return f;};
   if(s.kind==P){int d=a?-8:8,x=s.pos;bool ok=true;while(true){x+=d;if(!(E0>>x&1)){ok=false;break;}if(x/8==(a?0:7))break;}if(!ok)continue;for(int k=0;k<4;k++)if((fl(k)>>x&1)&&!(noWR&&!a&&k==R))b|=1u<<(a*13+k);}
   else{int k=s.kind;if(noWR&&!a&&k==R)continue;U bad=k==N?(a?NB:NW):0;if(att(k,s.pos,E0&~bad)&fl(k))b|=1u<<(a*13+4+(h-2)%8);}}
  L.ok[q]=b;}}
static int obit(int h){return (h-2)%8;}
static void dp(const Cfg&c,const vector<Src>&S,int i,Lev&L,const float*V){auto&n=net;for(int q:act[i]){unsigned b=L.ok[q];float v=V[q];if(b>>31){int h=b&15;L.V[q]=(b>>30&1)?V[q+n.w[h]]:0;continue;}if(!b){L.V[q]=v;continue;}
  float best[2][4]={{0}};for(int a=0;a<2;a++){unsigned ba=b>>(a*13)&0x1fff;if(!ba)continue;if(ba&15){float z=V[q+n.w[a]];for(int k=0;k<4;k++)if(ba>>k&1)best[a][k]=z;}
   for(int h=2;h<n.nc;h++)if(n.col[h]==a&&(ba>>(4+obit(h))&1)){int k=S[n.first[h]].kind;float z=V[q+n.w[h]];if(z>best[a][k])best[a][k]=z;}}
  for(int a=0;a<2;a++)for(int k=0;k<4;k++)v+=best[a][k];L.V[q]=v;}}
static D total(const Lev&L){D t=0;for(size_t i=0;i<net.codes.size();i++)t+=L.V[net.codes[i]]*net.cw[i];return 8*t;}
// evaluate; levels > hi keep V, levels < lo keep ok
static D evalc(const Cfg&c,vector<shared_ptr<Lev>>&out,int lo,int hi){setIdx(c);auto S=srcs(c);int m=c.order.size();static vector<float> one;if((int)one.size()!=net.Z)one.assign(net.Z,1);out=cur;out.resize(m);U rem=0;for(int i=m-1;i>=0;i--){if(i<=hi){auto L=fresh(i);if(i<lo&&cur.size()==out.size()&&cur[i]){for(int q:act[i])L->ok[q]=cur[i]->ok[q];}else floods(c,S,i,rem,*L);dp(c,S,i,*L,i+1<m?out[i+1]->V.data():one.data());out[i]=L;}rem|=1ULL<<c.order[i];}return total(*out[0]);}
static D activate(const Cfg&c,D eps,bool fullq){auto&n=net;int m=c.order.size();cur.clear();if(fullq||act.empty()){vector<int>all(n.Z);iota(all.begin(),all.end(),0);act.assign(m,all);}
 else{vector<vector<int>> na(m);vector<char> mk(n.Z,0);for(int i=0;i<m;i++){for(int q:act[i])mk[q]=1;for(int q:act[i])for(int h=0;h<n.nc;h++){int d=n.dg[q][h];if(d+1<n.rad[h])mk[q+n.w[h]]=1;if(d>0)mk[q-n.w[h]]=1;}if(i==0)for(int q:n.codes)mk[q]=1;for(int q=0;q<n.Z;q++)if(mk[q]){na[i].push_back(q);mk[q]=0;}}act=na;}
 actver++;vector<shared_ptr<Lev>>o;D v=evalc(c,o,0,m);auto S=srcs(c);
 vector<D> F(n.Z,0),G;for(size_t i=0;i<n.codes.size();i++)F[n.codes[i]]=n.cw[i];D tot=v/8;for(int i=0;i<m;i++){vector<int>a;G.assign(n.Z,0);vector<float> one(n.Z,1);const float*V=i+1<m?o[i+1]->V.data():one.data();D kept=0;
  for(int q=0;q<n.Z;q++){if(F[q]==0)continue;if(F[q]*o[i]->V[q]>eps*tot){a.push_back(q);kept+=F[q]*o[i]->V[q];}unsigned b=o[i]->ok[q];if(b>>31){if(b>>30&1)G[q+n.w[b&15]]+=F[q];continue;}G[q]+=F[q];for(int al=0;al<2;al++){unsigned ba=b>>(al*13)&0x1fff;D z[4]={0};int to[4];for(int k=0;k<4;k++)if(ba>>k&1){z[k]=V[q+n.w[al]];to[k]=q+n.w[al];}for(int h=2;h<n.nc;h++)if(n.col[h]==al&&(ba>>(4+obit(h))&1)){int k=S[n.first[h]].kind;if(V[q+n.w[h]]>z[k]){z[k]=V[q+n.w[h]];to[k]=q+n.w[h];}}for(int k=0;k<4;k++)if(z[k]>0)G[to[k]]+=F[q];}}
  act[i]=a;swap(F,G);}
 actver++;o.clear();evalc(c,cur,0,m);return v;}
static vector<int> readbox(const char*fn){ifstream f(fn);string l,bl;D bb=0;while(getline(f,l)){D v=atof(l.c_str());if(v>bb){bb=v;bl=l;}}size_t p=bl.find("box");size_t pr=bl.find(" rel");if(pr!=string::npos)bl=bl.substr(0,pr);vector<int>r;if(p==string::npos)return r;istringstream g(bl.substr(p+3));int x;while(g>>x)r.push_back(x);return r;}
static bool valid3(const Cfg&c){if(!valid(c))return false;for(size_t h=0;h<c.okind.size();h++)if(c.okind[h][0]==B){int s=c.opos[h][0];int want=(h%8)==3?0:1;(void)want;if(((s/8+s)&1)!=(((h%((int)c.okind.size()/2))==3)?0:1))return false;}return true;}
static void showb(const Cfg&c,D v,const vector<int>&bx,string fn,const char*mode){FILE*f=fopen(fn.c_str(),mode);char*buf=0;size_t sz=0;FILE*m=open_memstream(&buf,&sz);show(c,v,m);fclose(m);string s(buf);free(buf);if(!s.empty()&&s.back()=='\n')s.pop_back();fprintf(f,"%s box",s.c_str());for(int x:bx)fprintf(f," %d",x);fprintf(f," rel");for(auto&u:c.rel)for(int x:u)fprintf(f," %d",x);fprintf(f,"\n");fclose(f);}
int main(int ac,char**av){int seed=atoi(av[1]);setvbuf(stderr,0,_IOLBF,0);D secs=atof(av[2]);const char*in=av[3],*outf=av[4];D T0=ac>5?atof(av[5]):0.3;D eps=ac>6?atof(av[6]):1e-6;bool ext=ac>7&&av[7][0]=='e';rng.seed(seed);
 for(int s=0;s<64;s++)for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(abs(a*b)==2){int x=s%8+a,y=s/8+b;if(x>=0&&x<8&&y>=0&&y<8)knm[s]|=1ULL<<(8*y+x);}
 Cfg c=readc(in);if(ext){ // rebuild the stock: chains Q Q | R | N N | dark B | light B for each side
  Cfg d=c;d.okind.clear();d.ocol.clear();d.opos.clear();U no=0;for(int x:c.wo)no|=1ULL<<x;for(int x:c.bo)no|=1ULL<<x;for(auto&s:srcs(c))no|=1ULL<<s.pos;
  auto pick=[&](int par,int a,int k){int s;do s=c.order[20+rnd(32)];while((no>>s&1)||(par>=0&&((s/8+s)&1)!=par)||(k==N&&((a?NB:NW)>>s&1)));no|=1ULL<<s;return s;};
  for(int a=0;a<2;a++){for(int h=0;h<3;h++){d.ocol.push_back(a);d.okind.push_back(c.okind[a*3+h]);d.opos.push_back(c.opos[a*3+h]);}d.okind.back().push_back(N);d.opos.back().push_back(pick(-1,a,N));for(int z=0;z<2;z++){d.ocol.push_back(a);d.okind.push_back({B});d.opos.push_back({pick(z,a,B)});}}
  c=d;}
 c.rel.clear();for(auto&u:c.opos)c.rel.push_back(vector<int>(u.size()*NR,-1));{ifstream f(in);string l,bl;D bb=0;while(getline(f,l)){D v=atof(l.c_str());if(v>bb){bb=v;bl=l;}}size_t p=bl.find("rel");if(p!=string::npos){istringstream g(bl.substr(p+3));vector<int>v;int x;while(g>>x)v.push_back(x);int nm=0;for(auto&u:c.opos)nm+=u.size();int per=v.size()/nm,z=0;for(auto&u:c.rel)for(size_t mm=0;mm<u.size()/NR;mm++){for(int e=0;e<per&&e<NR;e++)u[mm*NR+e]=v[z+e];z+=per;}}}
 bool box=c.okind.size()>6;mknet(c,box);
 curBox=readbox(in);if(curBox.empty())curBox={6,14,15,49,48,57};
 {// climb to a configuration with many box words
  vector<int>cd;vector<float>w;auto score=[&](const Cfg&n,const vector<int>&bx){D r=boxCodes(n,bx,cd,w);if(r>0)return r;setup(n);Abs A0=around(0,~0u,0,-1);return 0.01*(calm(A0,1,7)+calm(A0,0,56));};
  D sc=score(c,curBox);D goal=ac>8?atof(av[8]):800;for(long z=0;z<200000&&sc<goal;z++){Cfg n=c;vector<int>bx=curBox;int k=rnd(10);if(k<5){int h=rnd(n.opos.size()),mm=rnd(n.opos[h].size());int s=n.order[rnd(n.order.size())];int o=n.opos[h][mm];for(auto&u:n.opos)for(int&x:u)if(x==s)x=o;n.opos[h][mm]=s;}else if(k<8){swap(bx[rnd(6)],bx[rnd(6)]);}else if(k<9){int*t=rnd(2)?n.tw:n.tb;t[0]=rnd(64);t[1]=rnd(2)?t[0]+8:t[0]+1;if(t[1]>63||(t[1]==t[0]+1&&t[1]%8==0))continue;if(!valid3(n))continue;rebuild(n);}else setfiles(n,6+rnd(2),rnd(2),rnd(2),rnd(2),rnd(2));
   if(!valid3(n))continue;D v=score(n,bx);if(v>=sc){sc=v;c=n;curBox=bx;}}
  fprintf(stderr,"box words %.0f\n",sc);}
 boxCodes(c,curBox,net.codes,net.cw);D full=activate(c,eps,true);D cv=total(*cur[0]);size_t na=0;for(auto&a:act)na+=a.size();fprintf(stderr,"start full %.4e active part %.4e avg active %zu of %d\n",full,cv,na/act.size(),net.Z);
 Cfg best=c;vector<int>bestBox=curBox;D bv=cv,bf=full;auto t0=chrono::steady_clock::now();long it=0,acc=0;D last=0;int m=c.order.size();
 for(;;it++){D el=chrono::duration<D>(chrono::steady_clock::now()-t0).count();if(el>secs)break;if(el-last>secs/25){last=el;D f=activate(c,eps,false);cv=total(*cur[0]);if(f>bf){bf=f;best=c;bestBox=curBox;}bv=cv;na=0;for(auto&a:act)na+=a.size();fprintf(stderr,"%5.0f it %ld acc %ld full %.4e active %.4e avg %zu best %.4e\n",el,it,acc,f,cv,na/m,bf);showb(best,bf,bestBox,string(outf)+".tmp","w");}
  D Tm=T0*pow(0.03,el/secs);Cfg n=c;int lo=0,hi=m-1;int k=rnd(47);vector<int>nb=curBox;bool rebox=false;
  if(k<30){int a=rnd(m),b=rnd(3)?max(0,min(m-1,a+rnd(13)-6)):rnd(m);if(a==b)continue;lo=min(a,b);hi=max(a,b);if(k<20){int s=n.order[a];n.order.erase(n.order.begin()+a);n.order.insert(n.order.begin()+b,s);}else swap(n.order[a],n.order[b]);}
  else if(k<37){int h=rnd(n.opos.size()),mm=rnd(n.opos[h].size());int p=rnd(m);int s=n.order[p];int o=n.opos[h][mm];bool other=false;for(size_t h2=0;h2<n.opos.size()&&!other;h2++)for(size_t m2=0;m2<n.opos[h2].size();m2++)if(n.opos[h2][m2]==s){n.opos[h2][m2]=o;other=true;break;}
    n.opos[h][mm]=s;int po=find(n.order.begin(),n.order.end(),o)-n.order.begin();if(!other&&rnd(2))swap(n.order[p],n.order[po]);lo=0;hi=m-1;rebox=true;}
  else if(k<38){int a=rnd(5),b=rnd(5);if(rnd(2))swap(n.wo[a],n.wo[b]);else swap(n.bo[a],n.bo[b]);}
  else if(k<39){int*t=rnd(2)?n.tw:n.tb;t[0]=rnd(64);t[1]=rnd(2)?t[0]+8:t[0]+1;if(t[1]>63||(t[1]==t[0]+1&&t[1]%8==0))continue;if(!valid3(n))continue;rebuild(n);}
  else if(k==40){swap(nb[rnd(6)],nb[rnd(6)]);rebox=true;lo=0;hi=-1;}
  else if(k>40){int h=rnd(n.rel.size()),mm=rnd(n.opos[h].size());int z=0,x=n.opos[h][mm];auto&u=n.rel[h];while(z<NR&&u[mm*NR+z]>=0&&rnd(2)){if(ordIdx[u[mm*NR+z]]<=ordIdx[x])break;x=u[mm*NR+z];z++;}if(z>=NR)continue;int p=ordIdx[x];if(p>=m-1)continue;int y=rnd(6)?n.order[p+1+rnd(m-1-p)]:-1;int&w=u[mm*NR+z];if(y==w)continue;if(y>=0&&n.okind[h][mm]==B&&((y/8+y)&1)!=((x/8+x)&1))continue;if(y>=0&&n.okind[h][mm]==N&&((n.ocol[h]?NB:NW)>>y&1))continue;w=y;lo=p;hi=m-1;}
  else setfiles(n,6+rnd(2),rnd(2),rnd(2),rnd(2),rnd(2));
  if(k>=37&&k<40)rebox=true;
  if(!valid3(n))continue;vector<int>oc=net.codes;vector<float>ow=net.cw;if(rebox){if(boxCodes(n,nb,net.codes,net.cw)==0){net.codes=oc;net.cw=ow;continue;}}
  vector<shared_ptr<Lev>>o;D v=evalc(n,o,lo,hi);if(0)puts("");if(v>=cv||(v>0&&exp((log(v)-log(cv))/Tm)*4294967296.0>(D)(rng()>>32))){c=n;cv=v;cur=o;acc++;curBox=nb;}else if(rebox){net.codes=oc;net.cw=ow;}
 }
 boxCodes(best,bestBox,net.codes,net.cw);D f=activate(best,eps,true);bf=f;fprintf(stderr,"it %ld\n",it);showb(best,bf,bestBox,outf,"a");printf("%.4e\n",bf);}
