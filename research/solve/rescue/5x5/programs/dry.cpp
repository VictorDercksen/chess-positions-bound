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
struct Node{K1 x;int par,bu;int8_t s,d,pr,st;};struct Ed{int p,nx;};struct Bu{int n,up,lv;};
#pragma pack(pop)
static vector<Node> N_;static vector<Ed> ED;static vector<Bu> BU;static Map H;static vector<int> stk,rq;static U refd,soft,over,hooked,rech,hinted;
static const int LV[8]={7,8,9,10,12,14,16,18};static const double LB[8]={3e3,8e3,2e4,5e4,1.5e5,4e5,1e6,3e6};
struct Hook{vector<TTE> tt;U mask;Hook(int lg):tt(1ull<<lg),mask((1ull<<lg)-1){}
 static int ev(const Pos&x){int e=Eng::ev(x);if(x.t!=S)e=-e;e+=-25*__builtin_popcount(x.o[S^1])-10*__builtin_popcount(x.o[S]);return x.t==S?e:-e;}
 int known(const Pos&x,HH h,int ply){B32 op=x.o[S^1];int g=0;if(!(op&(op-1)))g=1;else if(TB::men(x)<=5){int v=tv(x);g=(x.t==S?v!=1:v!=3)?1:-1;}else if(x.t==S){int f=H.get(h.k());if(f>=0)g=N_[f].st==2?-1:1;}if(!g)return 0;int s=g>0?25000-ply:-25000+ply;return x.t==S?s:-s;}
 int qs(const Pos&x,int a,int b){int e=ev(x);if(e>=b)return e;if(e>a)a=e;Mv l[200];int n=gen(x,l),sc[200],m=0;for(int i=0;i<n;i++)if((x.o[x.t^1]>>l[i].d&1)||l[i].pr==Q){sc[m]=Eng::ord(x,l[i]);l[m++]=l[i];}
  for(int i=0;i<m;i++){int j=i;for(int k=i+1;k<m;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;int s=-qs(y,-b,-a);if(s>e){e=s;if(s>a){a=s;if(s>=b)return s;}}}return e;}
 int go(const Pos&x,HH h,int d,int a,int b,int ply){if(ply){int k=known(x,h,ply);if(k)return k;}if(d<=0)return qs(x,a,b);bool ic=chk(x,x.t);TTE&t=tt[h.a&mask];Mv hm{-1,0,0,0};if(t.k==h.a){hm=t.m;if(t.d>=d&&ply&&abs(t.s)<20000){int s=t.s;if(t.f==0||(t.f==1&&s>=b)||(t.f==2&&s<=a))return s;}}
  Mv l[200];int n=gen(x,l),sc[200],best=-32000,a0=a,lg=0;Mv bm=hm;for(int i=0;i<n;i++)sc[i]=(l[i].s==hm.s&&l[i].d==hm.d&&l[i].pr==hm.pr)?1<<20:Eng::ord(x,l[i]);
  for(int i=0;i<n;i++){int j=i;for(int k=i+1;k<n;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;lg++;HH q=upd(h,x,l[i]);int s;if(lg==1)s=-go(y,q,d-1,-b,-a,ply+1);else{s=-go(y,q,d-1,-a-1,-a,ply+1);if(s>a&&s<b)s=-go(y,q,d-1,-b,-a,ply+1);}
   if(s>best){best=s;bm=l[i];if(s>a){a=s;if(s>=b)break;}}}
  if(!lg){if(!ic)return x.t==S?25000-ply:-25000+ply;return -30000+ply;}tt[h.a&mask]={h.a,(int16_t)best,(int8_t)d,(int8_t)(best>=b?1:best<=a0?2:0),bm};return best;}
};
static Hook*HK;
struct RP{Pos x;U h;int f;};
static bool replies(const Pos&y,HH hy,vector<RP>&r,int&nw){Mv l[200];Pos z[200];r.clear();nw=0;B32 opp=y.o[S^1];if(!(opp&(opp-1)))return true;if(TB::men(y)<=5)return tv(y)!=3;int n=legal(y,l,z);for(int i=0;i<n;i++){B32 o=z[i].o[S^1];if(!(o&(o-1)))continue;if(TB::men(z[i])<=5){if(tv(z[i])==1)return false;continue;}HH h=upd(hy,y,l[i]);int f=H.get(h.k());if(f>=0&&N_[f].st==2)return false;if(f<0)nw++;r.push_back({z[i],h.k(),f});if(h.b<h.a)r.back().x.t|=2;}return true;}
static void refute(int i){if(N_[i].st==2)return;N_[i].st=2;refd++;for(int e=N_[i].par;e>=0;e=ED[e].nx){int p=ED[e].p;if(N_[p].st==1){N_[p].st=0;rq.push_back(p);}}}
static unordered_map<U,Mv> hint;static unordered_set<U> bad;
static int add(const RP&q,int par,int bu){int f=N_.size();Pos c=q.x;bool m=c.t&2;c.t=S;if(m)c=mir(c);int n=TB::men(c),lv=bu>=0?BU[bu].lv:8;while(lv>0&&n<=LV[lv-1]){lv--;BU.push_back({0,bu,lv});bu=BU.size()-1;}for(int b=bu;b>=0;b=BU[b].up)BU[b].n++;N_.push_back({pk(c),-1,bu,-1,0,0,0});H.put(q.h,f);if(!bad.empty()&&bad.count(q.h)){N_[f].st=2;}else stk.push_back(f);(void)par;return f;}
static void expand(int i){Pos x=un(N_[i].x);HH hx=h2(x);Mv l[200];Pos y[200];int n=legal(x,l,y);if(!n){if(chk(x,S))refute(i);else N_[i].st=1;return;}
 static vector<vector<RP>> R(200);int nw[200],ok[200];int any=0,b=-1;for(int j=0;j<n;j++){ok[j]=replies(y[j],upd(hx,x,l[j]),R[j],nw[j]);any+=ok[j];if(ok[j]&&!nw[j]){b=j;break;}}
 if(b<0&&!any){refute(i);return;}
 if(b<0&&!hint.empty()){auto it=hint.find(hx.k());if(it!=hint.end()){for(int j=0;j<n;j++)if(ok[j]&&l[j].s==it->second.s&&l[j].d==it->second.d&&l[j].pr==it->second.pr){b=j;hinted++;}}}
 if(b<0){static map<int,int> fm;static int fn=0;fm[TB::men(x)]++;fn++;N_[i].st=1;N_[i].s=-1;soft++;return;}
 if(b<0){double fr=0;for(int q=N_[i].bu;q>=0;q=BU[q].up)fr=max(fr,BU[q].n/(LB[BU[q].lv]*LM));if(fr>1){over++;refute(i);return;}int mn=TB::men(x),D=DEP+max(fr>.5?3:fr>.2?2:fr>.05?1:0,mn>=17?5:mn>=15?4:mn>=13?3:mn>=11?1:0),bs=0,s0=N_[i].st;
  for(int d=2;d<=D;d++){N_[i].st=2;bs=HK->go(x,hx,d,-32000,32000,0);N_[i].st=s0;if(bs>20000||bs<-20000)break;}
  if(bs>20000)hooked++;if(bs<-TH-25*__builtin_popcount(x.o[S^1])-10*__builtin_popcount(x.o[S])){soft++;refute(i);return;}
  Mv q=HK->tt[hx.a&HK->mask].m;for(int j=0;j<n;j++)if(ok[j]&&l[j].s==q.s&&l[j].d==q.d&&l[j].pr==q.pr)b=j;if(b<0){soft++;refute(i);return;}}
 N_[i].s=l[b].s;N_[i].d=l[b].d;N_[i].pr=l[b].pr;N_[i].st=1;bool dead=false;for(auto&c:R[b]){int f=c.f;if(f<0)f=H.get(c.h);if(f<0)f=add(c,i,N_[i].bu);ED.push_back({i,N_[f].par});N_[f].par=ED.size()-1;dead|=N_[f].st==2;}
 if(dead){N_[i].st=0;rq.push_back(i);}}
static void save(const string&f){ofstream o(f+".tmp",ios::binary);for(auto&n:N_)if(n.st){U h=h2(un(n.x)).k();o.write((char*)&h,8);o.write((char*)&n.s,4);}o.close();rename((f+".tmp").c_str(),f.c_str());}
static volatile int sig=0;
static void chain(){if(stk.empty())return;vector<int> c;int i=stk.back();while(i>=0){c.push_back(i);int p=-1;for(int e=N_[i].par;e>=0;e=ED[e].nx)p=ED[e].p;if(p>=i)break;i=p;}reverse(c.begin(),c.end());fprintf(stderr,"current line, %zu long\n",c.size());for(size_t j=0;j<c.size()&&j<30;j++){Node&n=N_[c[j]];fprintf(stderr,"  #%d (+%zu) %s move %c%d%c%d st %d ev %d\n",c[j],N_.size()-c[j],fen(un(n.x)).c_str(),'a'+n.s%5,n.s/5+1,'a'+n.d%5,n.d/5+1,n.st,Eng::ev(un(n.x)));}}
int main(int a,char**v){signal(SIGUSR1,[](int){sig=1;});init();zinit();for(int s=0;s<25;s++)for(int k=0;k<12;k++)ZM[s][k]=Z[ms(s)][k];S=v[1][0]=='b';DEP=atoi(v[2]);TH=atoi(v[3]);LM=atof(v[4]);string out=v[5],cp=v[6];Pos r=parse(a>7?v[7]:START);
 tb.layout(2);{ifstream f("tb.bin",ios::binary);for(auto&q:tb.v)f.read((char*)q.data(),q.size());if(!f)return puts("no tb.bin"),1;}for(size_t c=0;c<T5.cf.size();c++){ifstream f("t5/"+to_string(c),ios::binary);T5.v[c].resize((TB5::NN+3)/4);f.read((char*)T5.v[c].data(),T5.v[c].size());if(!f)return puts("missing table"),1;}
 {ifstream f(cp,ios::binary);U h;Mv m;bool kb=!getenv("FORGET");while(f.read((char*)&h,8)&&f.read((char*)&m,4)){int st=m.pr;m.pr=m.k;m.k=0;if(st==2){if(kb)bad.insert(h);}else hint[h]=m;}fprintf(stderr,"checkpoint: %zu moves, %zu refuted\n",hint.size(),bad.size());}
 HK=new Hook(22);vector<RP> root;{HH h=h2(r);if(r.t==S)root.push_back({r,h.k(),-1});else{Mv l[200];Pos y[200];int n=legal(r,l,y);for(int i=0;i<n;i++){h=h2(y[i]);root.push_back({y[i],h.k(),-1});}}for(auto&q:root){HH g=h2(q.x);if(g.b<g.a)q.x.t|=2;add(q,-1,-1);}}
 size_t nr=N_.size();U it=0;time_t t0=time(0),tc=t0,tp=t0;auto pr=[&](){size_t big=0;for(auto&n:N_)big+=n.bu<0||BU[n.bu].lv>0;fprintf(stderr,"%lds nodes %zu open %zu refuted %llu soft %llu over %llu hooked %llu hinted %llu edges %zu men>7 %zu stack:",time(0)-t0,N_.size(),stk.size(),(long long)refd,(long long)soft,(long long)over,(long long)hooked,(long long)hinted,ED.size(),big);for(size_t j=0;j<stk.size()&&j<14;j++)fprintf(stderr," %d",stk[j]);fprintf(stderr,"\n");};
 while(!stk.empty()||!rq.empty()){int i;if(!rq.empty()){i=rq.back();rq.pop_back();rech++;}else{i=stk.back();stk.pop_back();}if(N_[i].st!=0)continue;expand(i);
  if((++it&255)==0){if(sig){sig=0;chain();}time_t t=time(0);if(t-tp>=60){tp=t;pr();}if(t-tc>=900){tc=t;}}
  for(size_t k=0;k<nr;k++)if(N_[k].st==2){printf("REFUTED root %zu %s; nodes %zu\n",k,fen(un(N_[k].x)).c_str(),N_.size());return 1;}}
 pr();vector<char> s(N_.size());vector<int> q;for(size_t k=0;k<nr;k++){s[k]=1;q.push_back(k);}for(size_t h=0;h<q.size();h++){Node&n=N_[q[h]];if(n.st!=1)return puts("BAD"),2;if(n.s<0)continue;Pos x=un(n.x),y;Mv l[200];Pos z[200];int c=legal(x,l,z),j=0;while(j<c&&!(l[j].s==n.s&&l[j].d==n.d&&l[j].pr==n.pr))j++;if(j==c)return puts("BAD move"),2;y=z[j];vector<RP> R;int w;if(!replies(y,h2(y),R,w)||w)return puts("BAD2"),2;for(auto&c:R)if(!s[c.f]){s[c.f]=1;q.push_back(c.f);}}
 map<int,int> mm,mf;for(int i:q){mm[TB::men(un(N_[i].x))]++;if(N_[i].s<0)mf[TB::men(un(N_[i].x))]++;}for(auto&z:mm)printf("%d men: %d, unexplored %d\n",z.first,z.second,mf[z.first]);printf("DRY closed: %zu positions (of %zu visited), refuted %llu, %lds\n",q.size(),N_.size(),(long long)refd,time(0)-t0);if(0){ofstream o(out);for(int i:q){Node&n=N_[i];o<<fen(un(n.x))<<" "<<(int)n.s<<" "<<(int)n.d<<" "<<(int)n.pr<<"\n";}}
}
