// Finds a closed set of 5x5 chess positions in which side S never loses.
// Every position in the set has S to move and one chosen move; all replies lead back into the set, to a table
// position that S does not lose, or to a position where the other side has only its king.
// Positions are assumed safe until refuted, so repetitions need no special care. Giving a position up too early
// ("soft" refutation, work budgets) can only make the search fail, never make its result wrong.
// usage: solve5 w|b DEPTH TH LM out.txt checkpoint [start fen]
#include "eng.hpp"
#include <csignal>
#include "tb5m.hpp"
typedef unsigned __int128 K1;
static int S,DEP,TH,LA=100;static double LM;static TB tb;static TB5 T5;static U ZM[25][12];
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
 // cost model: every enemy piece makes the closed set about twice as large, own men hardly matter
 static int cost(const Pos&x){int o=S^1;const B32*p=x.p[o];B32 occ=x.o[0]|x.o[1];B32 bl=p[P]&(o?occ<<5:occ>>5);return LA*(30*__builtin_popcount(p[P])+69*__builtin_popcount(p[N])+68*__builtin_popcount(p[B])+80*__builtin_popcount(p[R])+100*__builtin_popcount(p[Q])-28*__builtin_popcount(bl))/100;}
 static int ev(const Pos&x){int e=Eng::ev(x);if(x.t!=S)e=-e;e-=cost(x);return x.t==S?e:-e;}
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

// ---- advice from Fairy-Stockfish (variant gardner) for positions with many men. Advice only; the checker decides.
#include <unistd.h>
struct Advice{int n;Mv m[4];int sc[4];};static unordered_map<U,Advice> AD;static int OM=99,OT=150;static FILE*fo=0,*fi=0;static U asked=0;static long FOC=0;static int AX=getenv("AX")?atoi(getenv("AX")):3;static string AF;
static void ostart(){int a[2],b[2];if(pipe(a)||pipe(b))exit(5);if(!fork()){dup2(a[0],0);dup2(b[1],1);close(a[1]);close(b[0]);execl("/home/claude/ref/ffish/src/stockfish","stockfish",(char*)0);_exit(1);}close(a[0]);close(b[1]);fo=fdopen(a[1],"w");fi=fdopen(b[0],"r");fprintf(fo,"setoption name UCI_Variant value gardner\nsetoption name Use NNUE value false\nsetoption name Hash value 256\nsetoption name MultiPV value 5\nisready\n");fflush(fo);char l[9999];while(fgets(l,9999,fi))if(!strncmp(l,"readyok",7))break;}
static const Advice&ask(const Pos&x,U key){auto it=AD.find(key);if(it!=AD.end())return it->second;if(!fo)ostart();asked++;fprintf(fo,"position fen %s - - 0 1\ngo movetime %d\n",fen(x).c_str(),TB::men(x)>=17?5*OT:TB::men(x)>=16?2*OT:OT);fflush(fo);struct V{int sc;vector<string> pv;};map<int,V> v;char l[9999];while(fgets(l,9999,fi)){if(!strncmp(l,"bestmove",8))break;istringstream i(l);string t;int k=0;V z{0,{}};bool pv=false;while(i>>t){if(pv){z.pv.push_back(t);continue;}if(t=="multipv")i>>k;else if(t=="score"){string u;int c;i>>u>>c;z.sc=u=="cp"?c:c>0?30000-c:-30000-c;}else if(t=="pv")pv=true;}if(k&&pv)v[k]=z;}
 Advice A;A.n=0;int best=-99999;for(auto&q:v)best=max(best,q.second.sc);vector<tuple<double,int,Mv>> w;for(auto&q:v){int c=q.second.sc;if(c<(best>300?max(300,best-600):best-45))continue;if(c<-250)continue;Pos p=x;Mv f{-1,0,0,0};int d=0;for(auto&m:q.second.pv){if(d++>=10)break;Mv z[200];int n=gen(p,z),g=-1;int a=m[0]-'a'+5*(m[1]-'1'),b=m[2]-'a'+5*(m[3]-'1');int pr=m.size()>4?(m[4]=='n'?1:m[4]=='b'?2:m[4]=='r'?3:4):0;for(int j=0;j<n;j++)if(z[j].s==a&&z[j].d==b&&z[j].pr==pr)g=j;if(g<0)break;if(d==1)f=z[g];p=mk(p,z[g]);}if(f.s<0)continue;w.push_back({Hook::cost(p)*100.0/max(1,LA)-0.3*min(c,1500),c,f});}
 sort(w.begin(),w.end(),[](auto&a,auto&b){return get<0>(a)<get<0>(b);});for(auto&q:w)if(A.n<4){A.sc[A.n]=get<1>(q);A.m[A.n++]=get<2>(q);}
 if(!AF.empty()){static ofstream o(AF,ios::binary|ios::app);o.write((char*)&key,8);o.write((char*)&A,sizeof A);if(asked%50==0)o.flush();}return AD[key]=A;}
struct RP{Pos x;U h;int f;int sc;};
// all replies that still need work; false if one is lost
static bool replies(const Pos&y,HH hy,vector<RP>&r,int&nw,bool all=false){Mv l[200];Pos z[200];r.clear();nw=0;B32 opp=y.o[S^1];if(!(opp&(opp-1)))return true;if(TB::men(y)<=5)return tv(y)!=3;int n=legal(y,l,z);for(int i=0;i<n;i++){B32 o=z[i].o[S^1];if(!(o&(o-1)))continue;if(TB::men(z[i])<=5){if(tv(z[i])==1)return false;continue;}HH h=upd(hy,y,l[i]);int f=H.get(h.k());if(f>=0&&N_[f].st==2)return false;bool op=f<0||N_[f].st==0;if(op)nw++;if(op||all){r.push_back({z[i],h.k(),f,0});if(h.b<h.a)r.back().x=mir(z[i]);}}return true;}
struct Hints{struct E{U first;Mv second;};vector<E> v;typedef const E* It;void add(U h,Mv m){v.push_back({h,m});}void done(){stable_sort(v.begin(),v.end(),[](const E&a,const E&b){return a.first<b.first;});size_t w=0;for(size_t i=0;i<v.size();i++)if(i+1==v.size()||v[i+1].first!=v[i].first)v[w++]=v[i];v.resize(w);v.shrink_to_fit();}
 It end()const{return v.data()+v.size();}It find(U h)const{auto i=lower_bound(v.begin(),v.end(),h,[](const E&a,U b){return a.first<b;});return i!=v.end()&&i->first==h?&*i:end();}size_t count(U h)const{return find(h)!=end();}size_t size()const{return v.size();}bool empty()const{return v.empty();}};static Hints hint;
static unordered_set<U> REF;static int node(const Pos&c,U h){int f=H.get(h);if(f>=0)return f;f=N_.size();N_.push_back({pk(c),0,-1,0,0,(int8_t)(REF.count(h)?2:0)});H.put(h,f);return f;}
static bool same(Mv a,Mv b){return a.s==b.s&&a.d==b.d&&a.pr==b.pr;}
static unordered_set<int> nohint;static unordered_map<int,int> wd;static U widened=0,soft2=0;static long SB=getenv("SB")?atol(getenv("SB")):200000;static int depth=0,maxdepth=0;static void autosave();static vector<int> path;
// try to settle position i with at most B units of work (one unit is one engine call). true if it has a move now
static bool settle(int i,long B){
 if(N_[i].st==1||N_[i].st==3)return true;if(N_[i].st==2)return false;
 Pos x=un(N_[i].x);HH hx=h2(x);Mv l[200];Pos y[200];int n=legal(x,l,y);
 if(!n){if(chk(x,S)){N_[i].st=2;lost++;return false;}N_[i].st=1;N_[i].s=-1;return true;}
 struct C{int j,nw,sc;};vector<C> cs;vector<RP> R;for(int j=0;j<n;j++){int nw;if(!replies(y[j],upd(hx,x,l[j]),R,nw))continue;if(!nw){N_[i].s=l[j].s;N_[i].d=l[j].d;N_[i].pr=l[j].pr;N_[i].st=1;return true;}cs.push_back({j,nw,0});}
 if(cs.empty()){N_[i].st=2;lost++;return false;}
 if(B<=0||B<=N_[i].fb)return false;
 if((work&255)==0)autosave();U w0=work;int mn=TB::men(x);auto left=[&](){return B-(long)(work-w0);};auto fail=[&](){fails++;N_[i].st=0;N_[i].fb=max<long>(N_[i].fb,B);return false;};
 depth++;path.push_back(i);struct G{~G(){depth--;path.pop_back();}}g;maxdepth=max(maxdepth,depth);if(depth>50000)return fail();
 N_[i].st=3;bool foc=false,died=false;
 auto it=hint.find(hx.k());vector<C> t;
 static bool TR=getenv("TRUST");int wl=0;{auto z=wd.find(i);if(z!=wd.end())wl=z->second;}bool uh=false;if(!wl&&it!=hint.end()&&(TR?!N_[i].fb||mn<=12:mn<min(OM,16))&&!nohint.count(i)){for(auto&c:cs)if(same(l[c.j],it->second))t.push_back(c);if(!t.empty()){hinted++;uh=true;}}
 if(t.empty()&&(mn>=OM||(FOC&&AD.count(hx.k())))&&(!wl||ask(x,hx.k()).n>wl)){work++;const Advice&A=ask(x,hx.k());int nq=FOC?1+wl:A.n;for(int q=0;q<A.n&&(int)t.size()<nq;q++)for(auto&c:cs)if(same(l[c.j],A.m[q]))t.push_back(c);foc=FOC>0;}
 else if(t.empty()||(mn>=11&&!TR)){work++;int D=DEP+(mn>=18?6:mn>=17?5:mn>=15?AX+1:mn>=13?AX:mn>=11?AX/2:0),bs=0;
  for(int d=2;d<=D;d++){bs=HK->go(x,hx,d,-32000,32000,0);if(bs>20000||bs<-20000)break;}
  if(bs<-20000){N_[i].st=0;return fail();}
  Mv q=HK->tt[hx.a&HK->mask].m;int off=HK->cost(x);
  int th=TH+150*wl;if(t.empty()&&bs<-th-off){if(wl<4){wd[i]=wl+1;widened++;N_[i].st=0;long L=left();depth--;path.pop_back();bool q=settle(i,L);depth++;path.push_back(i);if(!q&&N_[i].st==0)N_[i].fb=max<long>(N_[i].fb,B);return q;}return fail();}
  static int KX=getenv("KX")?atoi(getenv("KX")):0,MG=getenv("MG")?atoi(getenv("MG")):0;int K=(mn>=14?3:2)+KX+2*wl,mg=(mn>=14?70:80)+MG+100*wl;for(auto&c:cs)if(same(l[c.j],q)&&(t.empty()||t[0].j!=c.j))t.push_back(c);
  // other moves that are nearly as good
  int al=max(-th-off,bs>1000?bs-400-200*wl:bs-mg);if(bs<20000&&(int)t.size()<K){vector<C> o;for(auto&c:cs){bool in=false;for(auto&z:t)in|=z.j==c.j;if(in)continue;int s=-HK->go(y[c.j],upd(hx,x,l[c.j]),max(2,D-2),-al-1,-al+1,1);if(s>=al){c.sc=c.nw;o.push_back(c);}}stable_sort(o.begin(),o.end(),[](const C&a,const C&b){return a.sc<b.sc;});for(auto&c:o)if((int)t.size()<K)t.push_back(c);}}
 if(t.empty()){if(wl<4){wd[i]=wl+1;widened++;N_[i].st=0;long L=left();depth--;path.pop_back();bool q=settle(i,L);depth++;path.push_back(i);if(!q&&N_[i].st==0)N_[i].fb=max<long>(N_[i].fb,B);return q;}return fail();}
 int k=t.size();for(int rd=(k==1?2:0);rd<3;rd++)for(int q=0;q<k;q++){long L=left();if(L<=0)return fail();long b=rd==0?max(2L,(q==0?B/8:B/(8*k))):rd==1?(q==0?B/2:B/(4*k)):L;b=min(b,L);U w1=work;int j=t[q].j,nw;HH hy=upd(hx,x,l[j]);vector<RP> r;if(!replies(y[j],hy,r,nw))continue;
   // the reply that is worst for S comes first, so that bad choices are given up early
   if(r.size()>1)for(auto&c:r){c.f=H.get(c.h);c.sc=HK->go(c.x,h2(c.x),mn>=11?4:2,-32000,32000,1);if(c.f>=0&&N_[c.f].fb)c.sc-=300;}sort(r.begin(),r.end(),[](const RP&a,const RP&b){return a.sc<b.sc;});
   bool ok=true;if(r.empty()){}else if(foc){// one move only: settle every reply, easy ones first, and keep what closes
    reverse(r.begin(),r.end());long part=max(50L,b/(6*(long)r.size()));for(;;part=min(b,part*3)){bool all=true,dead=false;for(auto&c:r){int f=node(c.x,c.h);if(N_[f].st==1||N_[f].st==3)continue;long L2=b-(long)(work-w1);if(L2<=0){all=false;break;}if(!settle(f,min(part,L2))){all=false;if(N_[f].st==2){dead=true;break;}}}
     if(all){ok=true;break;}if(dead||b-(long)(work-w1)<=0||part>=b){ok=false;died|=dead;break;}}}
   else for(auto&c:r){if(!settle(node(c.x,c.h),b-(long)(work-w1))){ok=false;break;}}
   if(ok){N_[i].s=l[j].s;N_[i].d=l[j].d;N_[i].pr=l[j].pr;N_[i].st=1;return true;}
   if(k==1)break;}
 // a remembered move that failed cheaply, or a move refuted meanwhile: choose again at once
 if(left()>0&&((uh&&(long)(work-w0)<B/2)||died)){if(uh)nohint.insert(i);N_[i].st=0;long L=left();depth--;path.pop_back();bool q=settle(i,L);depth++;path.push_back(i);if(!q&&N_[i].st==0)N_[i].fb=max<long>(N_[i].fb,B);return q;}
 // out of moves but not out of work: allow more moves and worse evaluations
 if(left()>B/4&&wl<4){wd[i]=wl+1;widened++;N_[i].st=0;long L=left();depth--;path.pop_back();bool q=settle(i,L);depth++;path.push_back(i);if(!q&&N_[i].st==0)N_[i].fb=max<long>(N_[i].fb,B);return q;}
 return fail();}
static void save(const string&f){ofstream o(f+".tmp",ios::binary);for(auto&n:N_)if(n.st==1||n.st==2){U h=h2(un(n.x)).k();o.write((char*)&h,8);o.write((char*)&n.s,4);}o.close();rename((f+".tmp").c_str(),f.c_str());}
static string ASF;static void autosave(){static time_t l=time(0);time_t t=time(0);if(t-l<600||ASF.empty())return;l=t;save(ASF);fprintf(stderr,"saved, work %llu nodes %zu widened %llu lost %llu\n",(long long)work,N_.size(),(long long)widened,(long long)lost);}
static volatile int sig=0;static time_t t0;
static void pr(const char*w){fprintf(stderr,"%lds %s asked %llu work %llu nodes %zu lost %llu fails %llu hinted %llu depth %d max %d\n",time(0)-t0,w,(long long)asked,(long long)work,N_.size(),(long long)lost,(long long)fails,(long long)hinted,depth,maxdepth);}
static int run(int a,char**v){init();zinit();for(int s=0;s<25;s++)for(int k=0;k<12;k++)ZM[s][k]=Z[ms(s)][k];S=v[1][0]=='b';DEP=atoi(v[2]);TH=atoi(v[3]);long B0=atol(v[4]);string out=v[5],cp=v[6];ASF=cp;if(getenv("LA"))LA=atoi(getenv("LA"));if(getenv("OM"))OM=atoi(getenv("OM"));if(getenv("OT"))OT=atoi(getenv("OT"));if(getenv("FOC"))FOC=atol(getenv("FOC"));AF=string("adv_")+v[1]+".bin";{ifstream f(AF,ios::binary);U k;Advice A;while(f.read((char*)&k,8)&&f.read((char*)&A,sizeof A))AD[k]=A;}Pos r=parse(a>7?v[7]:START);
 tb.layout(2);{ifstream f("tb.bin",ios::binary);for(auto&q:tb.v)f.read((char*)q.data(),q.size());if(!f)return puts("no tb.bin"),1;}for(size_t c=0;c<T5.cf.size();c++)if(!T5.mapf(c))return puts("missing table"),1;
 {ifstream f(cp,ios::binary);U h;Mv m;while(f.read((char*)&h,8)&&f.read((char*)&m,4)){int st=m.pr;m.pr=m.k;m.k=0;if(st==1)hint.add(h,m);else if(st==2)REF.insert(h);}fprintf(stderr,"refuted: %zu\n",REF.size());hint.done();fprintf(stderr,"checkpoint: %zu moves\n",hint.size());}
 if(0){ifstream f(getenv("BOOK"));string l;int c=0;while(getline(f,l)){if(l.size()<10||l[0]=='#')continue;size_t q=l.rfind(' ');string m=l.substr(q+1);Pos p=parse(l.substr(0,q));if(p.t!=S)continue;HH h=h2(p);int a=m[0]-'a'+5*(m[1]-'1'),b=m[2]-'a'+5*(m[3]-'1');if(h.b<h.a){a=ms(a);b=ms(b);}c++;}fprintf(stderr,"book: %d moves\n",c);}
 HK=new Hook(22);vector<int> root;auto ar=[&](const Pos&p){HH h=h2(p);root.push_back(node(h.b<h.a?mir(p):p,h.k()));};if(r.t==S)ar(r);else{Mv l[200];Pos y[200];int n=legal(r,l,y);for(int i=0;i<n;i++)ar(y[i]);}
 t0=time(0);long BM=getenv("BM")?atol(getenv("BM")):1L<<60;for(long B=B0;;B*=2){if(B>BM){printf("OPEN work %llu %lds\n",(long long)work,time(0)-t0);return 1;}bool all=true;for(int i:root){bool ok=settle(i,B);if(N_[i].st==2){puts("root given up");save(cp);return 1;}char w[99];sprintf(w,"budget %ld root %s %s",B,fen(un(N_[i].x)).c_str(),ok?"settled":"open");pr(w);all&=ok;}save(cp);if(!all){if(getenv("ONCE")&&work==0&&0)return 1;continue;}
  // follow the chosen moves; settle what was left open
  for(int pass=0;;pass++){vector<char> s(N_.size());vector<int> q=root;for(int i:q)s[i]=1;size_t bad=0,un2=0;map<int,int> hm;for(size_t h=0;h<q.size();h++){int i=q[h];if(N_[i].st!=1){bad++;static long RB=getenv("RB")?atol(getenv("RB")):300000;if(!settle(i,min(B,RB))){un2++;hm[TB::men(un(N_[i].x))]++;if(un2<=3)fprintf(stderr,"  open %s\n",fen(un(N_[i].x)).c_str());if(B>=SB&&N_[i].st==0){N_[i].st=2;soft2++;}continue;}s.resize(N_.size());}Node n=N_[i];if(n.s<0)continue;Pos x=un(n.x);Mv l[200];Pos z[200];int c=legal(x,l,z),j=0;while(j<c&&!same(l[j],{n.s,n.d,0,n.pr}))j++;vector<RP> R;int w;if(j==c)return puts("BAD move"),2;if(!replies(z[j],upd(h2(x),x,l[j]),R,w,true)){N_[i].st=0;bad++;h--;continue;}for(auto&c:R){int f=node(c.x,c.h);if(f>=(int)s.size())s.resize(f+1);if(!s[f]){s[f]=1;q.push_back(f);}}}
   char w[99];sprintf(w,"pass %d: reached %zu, repaired %zu, still open %zu",pass,q.size(),bad,un2);pr(w);for(auto&z:hm)fprintf(stderr," %d:%d",z.first,z.second);if(!hm.empty())fprintf(stderr,"\n");save(cp);if(!bad){printf("SAFE set closed: %zu positions (of %zu visited), work %llu, %lds\n",q.size(),N_.size(),(long long)work,time(0)-t0);ofstream o(out);for(int i:q){Node&n=N_[i];o<<fen(un(n.x))<<" "<<(int)n.s<<" "<<(int)n.d<<" "<<(int)n.pr<<"\n";}return 0;}if(un2&&B<SB)break;}}}
#include <pthread.h>
static int ga;static char**gv;static int rc;

int main(int a,char**v){init();zinit();for(int s=0;s<25;s++)for(int k=0;k<12;k++)ZM[s][k]=Z[ms(s)][k];S=v[1][0]=='b';ifstream f(v[2],ios::binary);ofstream o(v[3],ios::binary);Node n;long c1=0,c2=0,c3=0;map<int,int>h;while(f.read((char*)&n,sizeof n)){if(n.st==1)c1++;else if(n.st==2){c2++;h[TB::men(un(n.x))]++;if(n.fb>=200000)c3++;}else continue;U k=h2(un(n.x)).k();o.write((char*)&k,8);o.write((char*)&n.s,4);}printf("settled %ld lost %ld soft %ld\n",c1,c2,c3);for(auto&z:h)printf("%d:%d ",z.first,z.second);puts("");}
