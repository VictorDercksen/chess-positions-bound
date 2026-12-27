// Search for a good filling order. Family: squares are decided one after the other (see REPORT.md).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef double D;
enum{N,B,R,Q,P};
static U knm[64];
static inline U slide(int s,U emp,int dx,int dy){U r=0;int x=s%8,y=s/8;for(;;){x+=dx;y+=dy;if(x<0||x>7||y<0||y>7)break;U b=1ULL<<(8*y+x);if(!(emp&b))break;r|=b;}return r;}
// squares of emp reachable in one move from s
static U att(int k,int s,U emp){U r=0;if(k==N)return knm[s]&emp;
 if(k!=B){r|=slide(s,emp,1,0)|slide(s,emp,-1,0)|slide(s,emp,0,1)|slide(s,emp,0,-1);}
 if(k!=R){r|=slide(s,emp,1,1)|slide(s,emp,-1,1)|slide(s,emp,1,-1)|slide(s,emp,-1,-1);}return r;}
static U flood(int k,int s,U emp){U seen=1ULL<<s,fr=seen;while(fr){int x=__builtin_ctzll(fr);fr&=fr-1;U n=att(k,x,emp)&~seen;seen|=n;fr|=n;}return seen;}
const U RES=(1ULL<<7)|(1ULL<<6)|(1ULL<<14)|(1ULL<<15)|(1ULL<<56)|(1ULL<<57)|(1ULL<<48)|(1ULL<<49);
const U NW=(1ULL<<50)|(1ULL<<41), NB=(1ULL<<22)|(1ULL<<13); // forbidden for white / black knights
struct Src{int col,kind,pos,chain,idx;};
struct Cfg{ int fw,fb,sw,mw2,mw1; // files
  int wo[5],bo[5]; // pawn squares in order of use
  int tw[2],tb[2];
  vector<vector<int>> okind; vector<int> ocol; vector<vector<int>> opos; // original chains
  vector<int> order;
  vector<vector<int>> rel; // second waiting square of the originals, or -1
};
static bool pawnok(const Cfg&c){ // doubles in order
  auto chk=[&](const int*o,int dir){for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(o[i]%8==o[j]%8){ if(dir>0? o[i]<o[j]:o[i]>o[j])return false;}return true;};
  return chk(c.wo,1)&&chk(c.bo,-1);}
static vector<Src> srcs(const Cfg&c){vector<Src>v;for(int i=0;i<5;i++)v.push_back({0,P,c.wo[i],0,i});for(int i=0;i<5;i++)v.push_back({1,P,c.bo[i],1,i});
 for(size_t h=0;h<c.okind.size();h++)for(size_t m=0;m<c.okind[h].size();m++)v.push_back({c.ocol[h],c.okind[h][m],c.opos[h][m],(int)h+2,(int)m});return v;}
static vector<D> V,W;
D eval(const Cfg&c){auto S=srcs(c);int nc=c.okind.size()+2;vector<int>rad(nc),w(nc);rad[0]=rad[1]=6;for(int h=2;h<nc;h++)rad[h]=c.okind[h-2].size()+1;int Z=1;for(int h=0;h<nc;h++){w[h]=Z;Z*=rad[h];}
 U src=0;int at[64];memset(at,-1,sizeof at);for(size_t j=0;j<S.size();j++){if(src>>S[j].pos&1)return 0;src|=1ULL<<S[j].pos;at[S[j].pos]=j;}
 int first[12];for(size_t j=0;j<S.size();j++)if(S[j].idx==0)first[S[j].chain]=j;
 V.assign(Z,1);W.clear();U rem=0; vector<array<char,4>> ok(S.size());
 static vector<array<unsigned char,12>> dg; static vector<int> dr; if(dr!=rad){dr=rad;dg.resize(Z);for(int q=0;q<Z;q++)for(int h=0;h<nc;h++)dg[q][h]=q/w[h]%rad[h];}
 for(int i=(int)c.order.size()-1;i>=0;i--){int t=c.order[i];U T=1ULL<<t;U E0=(rem&~src)|T; // rem: after t
  U fl[2][4];for(int a=0;a<2;a++)for(int k=0;k<4;k++){ if(k==N){U bad=a?NB:NW; fl[a][k]=(bad&T)?0:flood(k,t,E0&~bad);} else if(a) fl[a][k]=fl[0][k]; else fl[a][k]=flood(k,t,E0);}
  for(size_t j=0;j<S.size();j++){auto&s=S[j];ok[j]={0,0,0,0};if(!(rem>>s.pos&1))continue;
    U pre=0;for(int m=first[s.chain];m<(int)j;m++)pre|=1ULL<<S[m].pos;pre&=rem;U E=E0|pre;
    if(s.kind==P){int d=s.col?-8:8,x=s.pos;bool g=true;while(true){x+=d;if(!(E>>x&1)){g=false;break;}if(x/8==(s.col?0:7))break;}if(!g)continue;
      for(int k=0;k<4;k++){U f=fl[s.col][k];if(pre){U bad=k==N?(s.col?NB:NW):0;if(bad&T)f=0;else f=flood(k,t,E&~bad);}ok[j][k]=f>>x&1;}
    }else{int k=s.kind;U bad=k==N?(s.col?NB:NW):0;if(bad&T)continue;U f=pre?flood(k,t,E&~bad):fl[s.col][k];ok[j][k]=(att(k,s.pos,E&~bad)&f)!=0;}
  }
  int tj=at[t];
  static vector<float> Ac[12][6]; static vector<int> ar; static vector<float> Us[12][6];
  if(ar!=rad){ar=rad;for(int h=0;h<nc;h++)for(int m=0;m<rad[h];m++){Ac[h][m].assign(Z,0);Us[h][m].assign(Z,0);for(int q=0;q<Z;q++){int d=dg[q][h];if(d==m&&m+1<rad[h])Ac[h][m][q]=1;if(d>m)Us[h][m][q]=1;}}}
  V.resize(2*Z,0.0);W.assign(Z,0.0);
  static vector<D> C[2],X[2];for(int r=0;r<2;r++){C[r].resize(Z);X[r].resize(Z);}static vector<float> M[2];M[0].resize(Z);M[1].resize(Z);
  for(int a=0;a<2;a++)for(int k=0;k<4;k++){int hs[2],nh=0;
   for(int h=0;h<nc;h++){if(S[first[h]].col!=a)continue;bool f=false;float*Mp=M[min(nh,1)].data();for(int m=0;m+1<rad[h];m++)if(ok[first[h]+m][k]){const float*A=Ac[h][m].data();if(!f){for(int q=0;q<Z;q++)Mp[q]=A[q];f=true;}else for(int q=0;q<Z;q++)Mp[q]+=A[q];}if(f&&nh<2)hs[nh++]=h;}
   if(!nh)continue;D sm[2]={0,0};int r=0;const D*v0=V.data()+w[hs[0]];D*c0=C[0].data();const float*m0=M[0].data();
   if(nh==1){for(int q=0;q<Z;q++)c0[q]=v0[q]*m0[q];}
   else{const D*v1=V.data()+w[hs[1]];const float*m1=M[1].data();D*c1=C[1].data();D s0=0,s1=0;for(int q=0;q<Z;q++){D x=v0[q]*m0[q],y=v1[q]*m1[q];c0[q]=x+y*(1-m0[q]);c1[q]=y+x*(1-m1[q]);s0+=c0[q];s1+=c1[q];}r=s1>s0;}
   const D*cr=C[r].data();D*wq=W.data();for(int q=0;q<Z;q++)wq[q]+=cr[q];}
  if(tj>=0){const float*u=Us[S[tj].chain][S[tj].idx].data();for(int q=0;q<Z;q++)W[q]*=u[q];}
  for(int q=0;q<Z;q++)W[q]+=V[q];
  swap(V,W);rem|=T;}
 return V[0];}
static mt19937_64 rng;
static int rnd(int n){return rng()%n;}
static void setfiles(Cfg&c,int fw,int fb,int cas,int a,int b){ // fw in{6,7}, fb in{0,1}, cas: 0 cd=WW|B ef=W|BB
  int w2,w1,b2,b1; if(cas==0){w2=2+a;b1=3-a;w1=4+b;b2=5-b;}else{w1=2+a;b2=3-a;w2=4+b;b1=5-b;}
  int wo[5]={48+w1,48+w2,48+fw,40+w2,40+fw},bo[5]={8+b1,8+b2,8+fb,16+b2,16+fb};memcpy(c.wo,wo,sizeof wo);memcpy(c.bo,bo,sizeof bo);}
static void rebuild(Cfg&c){ // make order a permutation of non reserved squares, keep relative order
  U no=RES|(1ULL<<c.tw[0])|(1ULL<<c.tw[1])|(1ULL<<c.tb[0])|(1ULL<<c.tb[1]);vector<int>o;U in=0;for(int s:c.order)if(!(no>>s&1)&&!(in>>s&1)){o.push_back(s);in|=1ULL<<s;}
  for(int s=0;s<64;s++)if(!((no|in)>>s&1))o.insert(o.begin()+rnd(o.size()+1),s);c.order=o;}
static bool valid(const Cfg&c){U no=RES;int t[4]={c.tw[0],c.tw[1],c.tb[0],c.tb[1]};for(int x:t){if(no>>x&1)return false;no|=1ULL<<x;}for(auto&s:srcs(c)){if(no>>s.pos&1)return false;no|=1ULL<<s.pos;}
  if(!pawnok(c))return false;for(size_t h=0;h<c.okind.size();h++)for(size_t m=0;m<c.okind[h].size();m++)if(c.okind[h][m]==N&&((c.ocol[h]?NB:NW)>>c.opos[h][m]&1))return false;
  // bishop originals: colour of the square is fixed: white dark/light not modelled
  return true;}
static void show(const Cfg&c,D v,FILE*f){fprintf(f,"%.6e tw %d %d tb %d %d wo",v,c.tw[0],c.tw[1],c.tb[0],c.tb[1]);for(int x:c.wo)fprintf(f," %d",x);fprintf(f," bo");for(int x:c.bo)fprintf(f," %d",x);
 fprintf(f," orig %zu",c.okind.size());for(size_t h=0;h<c.okind.size();h++){fprintf(f," %d %zu",c.ocol[h],c.okind[h].size());for(size_t m=0;m<c.okind[h].size();m++)fprintf(f," %d %d",c.okind[h][m],c.opos[h][m]);}
 fprintf(f," order %zu",c.order.size());for(int s:c.order)fprintf(f," %d",s);fprintf(f,"\n");fflush(f);}
int main(int ac,char**av){int seed=atoi(av[1]);int secs=atoi(av[2]);string ok=av[3];/* e.g. QQ,R,N : chains for each colour */ const char*out=av[4];rng.seed(seed);
 for(int s=0;s<64;s++)for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(abs(a*b)==2){int x=s%8+a,y=s/8+b;if(x>=0&&x<8&&y>=0&&y<8)knm[s]|=1ULL<<(8*y+x);}
 Cfg c;vector<vector<int>> ch;{vector<int>u;for(char z:ok){if(z==','){ch.push_back(u);u.clear();}else u.push_back(z=='Q'?Q:z=='R'?R:z=='N'?N:B);}if(u.size())ch.push_back(u);}
 for(int a=0;a<2;a++)for(auto&u:ch){c.okind.push_back(u);c.ocol.push_back(a);c.opos.push_back(vector<int>(u.size()));}
 do{setfiles(c,6+rnd(2),rnd(2),rnd(2),rnd(2),rnd(2));auto pr=[&](int*t){t[0]=rnd(64);t[1]=rnd(2)?t[0]+8:t[0]+1;if(t[1]>63||(t[1]==t[0]+1&&t[1]%8==0))t[1]=t[0];};pr(c.tw);pr(c.tb);for(auto&u:c.opos)for(int&x:u)x=rnd(64);}while(!valid(c));
 // start order: by distance from the back rows
 {vector<pair<D,int>>o;for(int s=0;s<64;s++){int r=s/8;D d=min(r,7-r);bool p=false;for(auto&x:srcs(c))p|=x.pos==s;o.push_back({-(d+(p?-3:0)+rnd(100)*0.005),s});}sort(o.begin(),o.end());for(auto&x:o)c.order.push_back(x.second);rebuild(c);}
 if(ac>5){ifstream f(av[5]);string l,bl;D bb=0;while(getline(f,l)){D v=atof(l.c_str());if(v>bb){bb=v;bl=l;}}istringstream g(bl);string t;int n;g>>t>>t>>c.tw[0]>>c.tw[1]>>t>>c.tb[0]>>c.tb[1]>>t;for(int&x:c.wo)g>>x;g>>t;for(int&x:c.bo)g>>x;g>>t>>n;c.okind.clear();c.ocol.clear();c.opos.clear();
   while(n--){int a,m;g>>a>>m;vector<int>u(m),v(m);for(int i=0;i<m;i++)g>>u[i]>>v[i];c.ocol.push_back(a);c.okind.push_back(u);c.opos.push_back(v);}g>>t>>n;c.order.resize(n);for(int&x:c.order)g>>x;}
 D T0=ac>5?0.15:0.6;D cur=eval(c);fprintf(stderr,"start %.4e\n",cur);Cfg best=c;D bv=cur;auto t0=chrono::steady_clock::now();long it=0;
 for(;;it++){D el=chrono::duration<D>(chrono::steady_clock::now()-t0).count();if(el>secs)break;D T=T0*pow(0.01,el/secs);
  Cfg n=c;int k=rnd(20);
  if(k<8){int a=rnd(n.order.size()),b=rnd(n.order.size());int s=n.order[a];n.order.erase(n.order.begin()+a);n.order.insert(n.order.begin()+min<int>(b,n.order.size()),s);}
  else if(k<12){int a=rnd(n.order.size()),b=rnd(n.order.size());swap(n.order[a],n.order[b]);}
  else if(k<13){int a=rnd(n.order.size()-1);swap(n.order[a],n.order[a+1]);}
  else if(k<16){int h=rnd(n.opos.size()),m=rnd(n.opos[h].size());int s=n.order[rnd(n.order.size())];int o=n.opos[h][m];n.opos[h][m]=s;if(rnd(2)){for(int&x:n.order)if(x==o)x=s;else if(x==s)x=o;}}
  else if(k<17){int a=rnd(5),b=rnd(5);if(rnd(2))swap(n.wo[a],n.wo[b]);else swap(n.bo[a],n.bo[b]);}
  else if(k<19){int*t=rnd(2)?n.tw:n.tb;t[0]=rnd(64);t[1]=rnd(2)?t[0]+8:t[0]+1;if(t[1]>63||(t[1]==t[0]+1&&t[1]%8==0))continue;if(!valid(n))continue;rebuild(n);}
  else {setfiles(n,6+rnd(2),rnd(2),rnd(2),rnd(2),rnd(2));}
  if(!valid(n))continue;D v=eval(n);if(v>=cur||exp((log(v)-log(cur))/T)*4294967296.0>(D)(rng()>>32)){c=n;cur=v;if(v>bv){bv=v;best=c;}}
 }
 fprintf(stderr,"it %ld\n",it);FILE*f=fopen(out,"a");show(best,bv,f);show(best,bv,stdout);}
