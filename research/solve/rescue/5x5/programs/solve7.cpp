// Finds a closed set of 5x5 chess positions in which side S never loses.
// Every position in the set has S to move and one chosen move; all replies lead back into the set, to a table
// position that S does not lose, or to a position where the other side has only its king.
// Positions are assumed safe until refuted, so repetitions need no special care. Giving a position up too early
// ("soft" refutation, work budgets) can only make the search fail, never make its result wrong.
// usage: solve5 w|b DEPTH TH LM out.txt checkpoint [start fen]
#include "eng.hpp"
#include <csignal>
#include "tb5.hpp"
typedef unsigned __int128 K1;
static int S,DEP,TH;static double LM;static TB tb;static TB5 T5;static U ZM[25][12];
static int tv(const Pos&x){if(TB::men(x)<=4)return tb.get(x);if(__builtin_popcount(x.o[S])==1)return x.t==S?1:3;return T5.get(x);}
static inline int ms(int s){return s+4-2*(s%5);}
struct HH{U a,b;U k()const{return a<b?a:b;}};
static HH h2(const Pos&x){HH h{0,0};for(int c=0;c<2;c++)for(int k=0;k<6;k++)for(B32 b=x.p[c][k];b;b&=b-1){int s=__builtin_ctz(b);h.a^=Z[s][6*c+k];h.b^=ZM[s][6*c+k];}if(x.t){h.a^=ZT;h.b^=ZT;}return h;}
static HH upd(HH h,const Pos&x,Mv m){int c=x.t;auto f=[&](int s,int q){h.a^=Z[s][q];h.b^=ZM[s][q];};f(m.s,6*c+m.k);f(m.d,6*c+(m.pr?m.pr:m.k));for(int k=0;k<5;k++)if(x.p[c^1][k]>>m.d&1)f(m.d,6*(c^1)+k);h.a^=ZT;h.b^=ZT;return h;}
static Pos mir(const Pos&x){auto m=[](B32 b){B32 r=0;for(;b;b&=b-1)r|=1u<<ms(__builtin_ctz(b));return r;};Pos y;for(int c=0;c<2;c++){y.o[c]=m(x.o[c]);for(int k=0;k<6;k++)y.p[c][k]=m(x.p[c][k]);}y.t=x.t;return y;}
static K1 pk(const Pos&x){K1 r=0;for(int s=24;s>=0;s--){int v=0;for(int c=0;c<2;c++)for(int k=0;k<6;k++)if(x.p[c][k]>>s&1)v=1+6*c+k;r=r*13+v;}return r;}
static Pos un(K1 r){Pos x;memset(&x,0,sizeof x);x.t=S;for(int s=0;s<25;s++){int v=(int)(r%13);r/=13;if(v){v--;x.p[v/6][v%6]|=1u<<s;x.o[v/6]|=1u<<s;}}return x;}
// open addressing map hash -> node
struct Map{vector<U> k;vector<int> v;U m=0;size_t n=0;Map(){k.assign(1<<20,0);v.assign(1<<20,0);m=(1<<20)-1;}int get(U h)const{for(U i=h&m;;i=(i+1)&m){if(!k[i])return -1;if(k[i]==h)return v[i];}}
 void put(U h,int x){if(n*10>k.size()*7){vector<U> a;vector<int> b;a.swap(k);b.swap(v);k.assign(a.size()*2,0);v.assign(a.size()*2,0);m=k.size()-1;for(size_t i=0;i<a.size();i++)if(a[i]){U j=a[i]&m;while(k[j])j=(j+1)&m;k[j]=a[i];v[j]=b[i];}}U i=h&m;while(k[i])i=(i+1)&m;k[i]=h;v[i]=x;n++;}};
#pragma pack(push,4)
// st: 0 unsettled, 1 has a move, 2 lost, 3 being worked on. fb: largest work budget that failed
struct Node{K1 x;int fb;int8_t s,d,pr,st;};
#pragma pack(pop)
static vector<Node> N_;static Map H;static U work=0,lost=0,fails=0,hinted=0;static int LMT=0;
struct Hook{vector<TTE> tt;U mask;Hook(int lg):tt(1ull<<lg),mask((1ull<<lg)-1){}
 static int ev(const Pos&x){int e=Eng::ev(x);if(x.t!=S)e=-e;e+=-25*__builtin_popcount(x.o[S^1])-10*__builtin_popcount(x.o[S]);return x.t==S?e:-e;}
 int known(const Pos&x,HH h,int ply){B32 op=x.o[S^1];int g=0;if(!(op&(op-1)))g=1;else if(TB::men(x)<=5){int v=tv(x);g=(x.t==S?v!=1:v!=3)?1:-1;}else if(x.t==S){int f=H.get(h.k());if(f>=0)g=N_[f].st==2?-1:N_[f].st?1:0;}if(!g)return 0;int s=g>0?25000-ply:-25000+ply;return x.t==S?s:-s;}
 int qs(const Pos&x,int a,int b){int e=ev(x);if(e>=b)return e;if(e>a)a=e;Mv l[200];int n=gen(x,l),sc[200],m=0;for(int i=0;i<n;i++)if((x.o[x.t^1]>>l[i].d&1)||l[i].pr==Q){sc[m]=Eng::ord(x,l[i]);l[m++]=l[i];}
  for(int i=0;i<m;i++){int j=i;for(int k=i+1;k<m;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;int s=-qs(y,-b,-a);if(s>e){e=s;if(s>a){a=s;if(s>=b)return s;}}}return e;}
 int go(const Pos&x,HH h,int d,int a,int b,int ply){if(ply){int k=known(x,h,ply);if(k)return k;}if(d<=0)return qs(x,a,b);bool ic=chk(x,x.t);TTE&t=tt[h.a&mask];Mv hm{-1,0,0,0};if(t.k==h.a){hm=t.m;if(t.d>=d&&ply&&abs(t.s)<20000){int s=t.s;if(t.f==0||(t.f==1&&s>=b)||(t.f==2&&s<=a))return s;}}
  Mv l[200];int n=gen(x,l),sc[200],best=-32000,a0=a,lg=0;Mv bm=hm;for(int i=0;i<n;i++)sc[i]=(l[i].s==hm.s&&l[i].d==hm.d&&l[i].pr==hm.pr)?1<<20:Eng::ord(x,l[i]);
  for(int i=0;i<n;i++){int j=i;for(int k=i+1;k<n;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;lg++;HH q=upd(h,x,l[i]);int s;if(lg==1)s=-go(y,q,d-1,-b,-a,ply+1);else{s=-go(y,q,d-1,-a-1,-a,ply+1);if(s>a&&s<b)s=-go(y,q,d-1,-b,-a,ply+1);}
   if(s>best){best=s;bm=l[i];if(s>a){a=s;if(s>=b)break;}}}
  if(!lg){if(!ic)return x.t==S?25000-ply:-25000+ply;return -30000+ply;}tt[h.a&mask]={h.a,(int16_t)best,(int8_t)d,(int8_t)(best>=b?1:best<=a0?2:0),bm};return best;}
};
static Hook*HK;
struct RP{Pos x;U h;int f;int sc;};
// all replies that still need work; false if one is lost
static bool replies(const Pos&y,HH hy,vector<RP>&r,int&nw,bool all=false){Mv l[200];Pos z[200];r.clear();nw=0;B32 opp=y.o[S^1];if(!(opp&(opp-1)))return true;if(TB::men(y)<=5)return tv(y)!=3;int n=legal(y,l,z);for(int i=0;i<n;i++){B32 o=z[i].o[S^1];if(!(o&(o-1)))continue;if(TB::men(z[i])<=5){if(tv(z[i])==1)return false;continue;}HH h=upd(hy,y,l[i]);int f=H.get(h.k());if(f>=0&&N_[f].st==2)return false;bool op=f<0||N_[f].st==0;if(op)nw++;if(op||all){r.push_back({z[i],h.k(),f,0});if(h.b<h.a)r.back().x=mir(z[i]);}}return true;}
static unordered_map<U,Mv> hint;
static int node(const Pos&c,U h){int f=H.get(h);if(f>=0)return f;f=N_.size();N_.push_back({pk(c),0,-1,0,0,0});H.put(h,f);return f;}
static bool same(Mv a,Mv b){return a.s==b.s&&a.d==b.d&&a.pr==b.pr;}
static int depth=0,maxdepth=0;static vector<int> path;
// try to settle position i with at most B units of work (one unit is one engine call). true if it has a move now
static bool settle(int i,long B){
 if(N_[i].st==1||N_[i].st==3)return true;if(N_[i].st==2)return false;
 Pos x=un(N_[i].x);HH hx=h2(x);Mv l[200];Pos y[200];int n=legal(x,l,y);
 if(!n){if(chk(x,S)){N_[i].st=2;lost++;return false;}N_[i].st=1;N_[i].s=-1;return true;}
 struct C{int j,nw,sc;};vector<C> cs;vector<RP> R;for(int j=0;j<n;j++){int nw;if(!replies(y[j],upd(hx,x,l[j]),R,nw))continue;if(!nw){N_[i].s=l[j].s;N_[i].d=l[j].d;N_[i].pr=l[j].pr;N_[i].st=1;return true;}cs.push_back({j,nw,0});}
 if(cs.empty()){N_[i].st=2;lost++;return false;}
 if(B<=0||B<=N_[i].fb)return false;
 U w0=work;int mn=TB::men(x);auto left=[&](){return B-(long)(work-w0);};auto fail=[&](){fails++;N_[i].st=0;N_[i].fb=max<long>(N_[i].fb,B);return false;};
 depth++;path.push_back(i);struct G{~G(){depth--;path.pop_back();}}g;maxdepth=max(maxdepth,depth);if(depth>50000)return fail();
 N_[i].st=3;
 auto it=hint.find(hx.k());vector<C> t;
 if(it!=hint.end()){for(auto&c:cs)if(same(l[c.j],it->second))t.push_back(c);if(!t.empty())hinted++;}
 if(t.empty()||mn>=11){work++;int D=DEP+(mn>=17?5:mn>=15?4:mn>=13?3:mn>=11?1:0),bs=0;
  for(int d=2;d<=D;d++){bs=HK->go(x,hx,d,-32000,32000,0);if(bs>20000||bs<-20000)break;}
  if(bs<-20000){N_[i].st=0;return fail();}
  Mv q=HK->tt[hx.a&HK->mask].m;int off=25*__builtin_popcount(x.o[S^1])+10*__builtin_popcount(x.o[S]);
  if(t.empty()&&bs<-TH-off)return fail();
  int K=mn>=16?6:mn>=13?4:mn>=11?3:2,mg=mn>=14?110:80;for(auto&c:cs)if(same(l[c.j],q)&&(t.empty()||t[0].j!=c.j))t.push_back(c);
  // other moves that are nearly as good
  int al=max(-TH-off,bs>1000?bs-400:bs-mg);if(bs<20000&&(int)t.size()<K){vector<C> o;for(auto&c:cs){bool in=false;for(auto&z:t)in|=z.j==c.j;if(in)continue;int s=-HK->go(y[c.j],upd(hx,x,l[c.j]),max(2,D-2),-al-1,-al+1,1);if(s>=al){c.sc=c.nw;o.push_back(c);}}stable_sort(o.begin(),o.end(),[](const C&a,const C&b){return a.sc<b.sc;});for(auto&c:o)if((int)t.size()<K)t.push_back(c);}}
 if(t.empty())return fail();
 int k=t.size();for(int rd=(k==1?2:0);rd<3;rd++)for(int q=0;q<k;q++){long L=left();if(L<=0)return fail();long b=rd==0?max(2L,B/(6*k)):rd==1?B/(2*k):L;b=min(b,L);U w1=work;int j=t[q].j,nw;HH hy=upd(hx,x,l[j]);vector<RP> r;if(!replies(y[j],hy,r,nw))continue;
   // the reply that is worst for S comes first, so that bad choices are given up early
   if(r.size()>1)for(auto&c:r){c.f=H.get(c.h);c.sc=HK->go(c.x,h2(c.x),mn>=11?4:2,-32000,32000,1);if(c.f>=0&&N_[c.f].fb)c.sc-=300;}sort(r.begin(),r.end(),[](const RP&a,const RP&b){return a.sc<b.sc;});
   bool ok=true;for(auto&c:r){if(!settle(node(c.x,c.h),b-(long)(work-w1))){ok=false;break;}}
   if(ok){N_[i].s=l[j].s;N_[i].d=l[j].d;N_[i].pr=l[j].pr;N_[i].st=1;return true;}
   if(k==1)break;}
 return fail();}

// ---- best-first search over the positions with more than M men. R = estimated work left
static int M=11;static double GR=3,G0=100;struct Top{bool ex=false;vector<Mv> mv;vector<vector<int>> ch;};static unordered_map<int,Top> TP;static vector<float> RE;static const float INF_=1e15f;
static float est(int men,int sc){return min(1e9,G0*pow(GR,max(0,men-M))*exp(-max(-600,min(600,sc))/200.0));}
static float rem(int i){return N_[i].st==1||N_[i].st==3?0:N_[i].st==2?INF_:RE[i];}
static void grow(){if(RE.size()<N_.size())RE.resize(N_.size()+1000,1000.f);}
static void step(int i){grow();if(N_[i].st==1||N_[i].st==2)return;Pos x=un(N_[i].x);int mn=TB::men(x);
 if(mn<=M){long B=max(200L,2L*N_[i].fb);bool ok=settle(i,B);grow();RE[i]=ok?0:N_[i].st==2?INF_:3.f*B;return;}
 auto&T=TP[i];HH hx=h2(x);int off=25*__builtin_popcount(x.o[S^1])+10*__builtin_popcount(x.o[S]);
 if(!T.ex){T.ex=true;work++;Mv l[200];Pos y[200];int n=legal(x,l,y);if(!n){if(chk(x,S))N_[i].st=2;else{N_[i].st=1;N_[i].s=-1;}return;}
  N_[i].st=3;int D=DEP+(mn>=17?4:mn>=15?3:2),bs=0;for(int d=2;d<=D;d++){bs=HK->go(x,hx,d,-32000,32000,0);if(bs>20000||bs<-20000)break;}N_[i].st=0;
  vector<RP> R;vector<pair<int,int>> o;for(int j=0;j<n;j++){int nw;if(!replies(y[j],upd(hx,x,l[j]),R,nw))continue;if(!nw){N_[i].s=l[j].s;N_[i].d=l[j].d;N_[i].pr=l[j].pr;N_[i].st=1;return;}int s=-HK->go(y[j],upd(hx,x,l[j]),D-2,-32000,32000,1);o.push_back({-s,j});}
  sort(o.begin(),o.end());for(size_t q=0;q<o.size()&&q<10;q++){int s=-o[q].first,j=o[q].second;if(q>1&&(s<-o[0].first-250||s<-250-off))break;int nw;if(!replies(y[j],upd(hx,x,l[j]),R,nw,true))continue;vector<int> c;for(auto&r:R){bool nu=H.get(r.h)<0;int f=node(r.x,r.h);grow();if(nu||RE[f]==1000.f){int e=HK->go(r.x,h2(r.x),4,-32000,32000,1);RE[f]=est(TB::men(r.x),e>20000?600:e+off);}c.push_back(f);}T.mv.push_back(l[j]);T.ch.push_back(c);}
  if(T.mv.empty()){N_[i].st=2;return;}}
 auto pick=[&](float&best){int b=-1;best=INF_*2;for(size_t q=0;q<T.mv.size();q++){float t=0;for(int c:T.ch[q])t+=rem(c);if(t<best){best=t;b=q;}}return b;};
 float r;N_[i].st=3;int b=pick(r);if(r>0&&r<INF_){int c=-1;float m=-1;for(int f:T.ch[b])if(rem(f)>m){m=rem(f);c=f;}step(c);b=pick(r);}
 if(r==0){Mv m=T.mv[b];N_[i].s=m.s;N_[i].d=m.d;N_[i].pr=m.pr;N_[i].st=1;RE[i]=0;}else if(r>=INF_)N_[i].st=2;else{N_[i].st=0;RE[i]=r;}}
static void finish(int i);
static void save(const string&f){ofstream o(f+".tmp",ios::binary);for(auto&n:N_)if(n.st==1){U h=h2(un(n.x)).k();o.write((char*)&h,8);o.write((char*)&n.s,4);}o.close();rename((f+".tmp").c_str(),f.c_str());}
static volatile int sig=0;static time_t t0;
static void pr(const char*w){fprintf(stderr,"%lds %s work %llu nodes %zu lost %llu fails %llu hinted %llu depth %d max %d\n",time(0)-t0,w,(long long)work,N_.size(),(long long)lost,(long long)fails,(long long)hinted,depth,maxdepth);}
static string CP;static time_t tp=0;
static void finish(int i){while(N_[i].st!=1){if(N_[i].st==2){fprintf(stderr,"given up: %s\n",fen(un(N_[i].x)).c_str());return;}step(i);time_t t=time(0);if(t-tp>=60){tp=t;char w[150];grow();sprintf(w,"at %s left %.0f top %zu",fen(un(N_[i].x)).c_str(),rem(i),TP.size());pr(w);static int k=0;if(++k%15==0)save(CP);
  // main line by estimate
  if(k%5==0){int q=i;for(int d=0;d<12&&TP.count(q)&&N_[q].st==0;d++){auto&T=TP[q];float b=1e30;int bj=0;for(size_t j=0;j<T.mv.size();j++){float u=0;for(int c:T.ch[j])u+=rem(c);if(u<b){b=u;bj=j;}}int op=0;for(int c:T.ch[bj])op+=rem(c)>0;fprintf(stderr,"   %s left %.0f move %c%d%c%d of %zu, open replies %d/%zu\n",fen(un(N_[q].x)).c_str(),b,'a'+T.mv[bj].s%5,T.mv[bj].s/5+1,'a'+T.mv[bj].d%5,T.mv[bj].d/5+1,T.mv.size(),op,T.ch[bj].size());float m=-1;int nx=q;for(int c:T.ch[bj])if(rem(c)>m){m=rem(c);nx=c;}if(nx==q)break;q=nx;}}}}}
static int run(int a,char**v){init();zinit();for(int s=0;s<25;s++)for(int k=0;k<12;k++)ZM[s][k]=Z[ms(s)][k];S=v[1][0]=='b';DEP=atoi(v[2]);TH=atoi(v[3]);long B0=atol(v[4]);string out=v[5],cp=v[6];CP=cp;if(getenv("GR"))GR=atof(getenv("GR"));if(getenv("G0"))G0=atof(getenv("G0"));if(getenv("M"))M=atoi(getenv("M"));Pos r=parse(a>7?v[7]:START);
 tb.layout(2);{ifstream f("tb.bin",ios::binary);for(auto&q:tb.v)f.read((char*)q.data(),q.size());if(!f)return puts("no tb.bin"),1;}for(size_t c=0;c<T5.cf.size();c++){ifstream f("t5/"+to_string(c),ios::binary);T5.v[c].resize((TB5::NN+3)/4);f.read((char*)T5.v[c].data(),T5.v[c].size());if(!f)return puts("missing table"),1;}
 {ifstream f(cp,ios::binary);U h;Mv m;while(f.read((char*)&h,8)&&f.read((char*)&m,4)){int st=m.pr;m.pr=m.k;m.k=0;if(st==1)hint[h]=m;}fprintf(stderr,"checkpoint: %zu moves\n",hint.size());}
 HK=new Hook(22);vector<int> root;auto ar=[&](const Pos&p){HH h=h2(p);root.push_back(node(h.b<h.a?mir(p):p,h.k()));};if(r.t==S)ar(r);else{Mv l[200];Pos y[200];int n=legal(r,l,y);for(int i=0;i<n;i++)ar(y[i]);}
 t0=time(0);for(long B=B0;;B*=2){for(int i:root){finish(i);if(N_[i].st!=1)return puts("root given up"),1;char w[99];sprintf(w,"root %s settled",fen(un(N_[i].x)).c_str());pr(w);save(cp);}
  // follow the chosen moves; settle what was left open
  for(int pass=0;;pass++){vector<char> s(N_.size());vector<int> q=root;for(int i:q)s[i]=1;size_t bad=0,un2=0;for(size_t h=0;h<q.size();h++){int i=q[h];if(N_[i].st!=1){bad++;if(N_[i].st==2){return printf("chosen move leads to a lost position %s\n",fen(un(N_[i].x)).c_str()),1;}finish(i);if(N_[i].st!=1){un2++;continue;}s.resize(N_.size());}Node n=N_[i];if(n.s<0)continue;Pos x=un(n.x);Mv l[200];Pos z[200];int c=legal(x,l,z),j=0;while(j<c&&!same(l[j],{n.s,n.d,0,n.pr}))j++;vector<RP> R;int w;if(j==c)return puts("BAD move"),2;if(!replies(z[j],upd(h2(x),x,l[j]),R,w,true)){N_[i].st=0;bad++;h--;continue;}for(auto&c:R){int f=node(c.x,c.h);if(f>=(int)s.size())s.resize(f+1);if(!s[f]){s[f]=1;q.push_back(f);}}}
   char w[99];sprintf(w,"pass %d: reached %zu, repaired %zu, still open %zu",pass,q.size(),bad,un2);pr(w);save(cp);if(!bad){printf("SAFE set closed: %zu positions (of %zu visited), work %llu, %lds\n",q.size(),N_.size(),(long long)work,time(0)-t0);ofstream o(out);for(int i:q){Node&n=N_[i];o<<fen(un(n.x))<<" "<<(int)n.s<<" "<<(int)n.d<<" "<<(int)n.pr<<"\n";}return 0;}if(un2)break;}}}
#include <pthread.h>
static int ga;static char**gv;static int rc;
int main(int a,char**v){ga=a;gv=v;setvbuf(stdout,0,_IOLBF,0);pthread_attr_t t;pthread_attr_init(&t);pthread_attr_setstacksize(&t,1500ull<<20);pthread_t h;if(pthread_create(&h,&t,[](void*)->void*{rc=run(ga,gv);return 0;},0))return puts("no thread"),1;pthread_join(h,0);return rc;}
