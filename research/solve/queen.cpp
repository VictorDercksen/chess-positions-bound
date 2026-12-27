// Exact count of a subset of V1 in which the side to move mates a cornered king with a protected queen on the diagonal neighbour T.
// run from the root of the repository. usage: queen CONFIG LOSER(0|1)            count (one side to move, times the orbit of the king pair)
//        queen CONFIG LOSER test < boards    text boards from mem1; prints the accepted ones (predicate written separately from the count)
// Only first configurations of a class are used, only the first free window, and only table rows with u <= 2, u1 <= 1.
#include "research/check_v1/my.hpp"
#include <iostream>
#include <sstream>
#include <ctime>
#include <array>
typedef unsigned __int128 U; static string str(U x){if(!x)return "0";string s;while(x){s+=char('0'+(int)(x%10));x/=10;}reverse(s.begin(),s.end());return s;}
// ---- material state: per colour q<=1 r<=2 n<=2 d<=3 l<=3 t<=15, 13 bits each
struct S{int q[2],r[2],n[2],d[2],l[2],t[2];};
static u64 enc(const S&s){u64 k=0;for(int c=0;c<2;c++)k=k<<13|(u64)(s.q[c]|s.r[c]<<1|s.n[c]<<3|s.d[c]<<5|s.l[c]<<7|s.t[c]<<9);return k;}
static S dec(u64 k){S s;for(int c=1;c>=0;c--){int x=k&8191;k>>=13;s.q[c]=x&1;s.r[c]=x>>1&3;s.n[c]=x>>3&3;s.d[c]=x>>5&3;s.l[c]=x>>7&3;s.t[c]=x>>9;}return s;}
static bool addMan(S&s,int m,int sq){int c=m>>3,k=m&7;if(k==3){int*x=dark(sq)?s.d:s.l;if(x[c]>=3||x[0]+x[1]>=4)return false;x[c]++;}else{if(s.t[c]>=15)return false;s.t[c]++;if(k==1)s.q[c]=1;if(k==2)s.r[c]=min(2,s.r[c]+1);if(k==4)s.n[c]=min(2,s.n[c]+1);}return true;}
static bool addS(S&a,const S&b){for(int c=0;c<2;c++){a.q[c]=min(1,a.q[c]+b.q[c]);a.r[c]=min(2,a.r[c]+b.r[c]);a.n[c]=min(2,a.n[c]+b.n[c]);a.d[c]+=b.d[c];a.l[c]+=b.l[c];a.t[c]+=b.t[c];if(a.d[c]>3||a.l[c]>3||a.t[c]>15)return false;}return a.d[0]+a.d[1]<=4&&a.l[0]+a.l[1]<=4;}
struct Map{vector<u64>k;vector<U>v;size_t n=0,m;Map(size_t c=1<<10){m=c;k.assign(m,~0ull);v.assign(m,0);}
 void add(u64 x,U y){u64 h=x*0x9E3779B97F4A7C15ull;size_t i=(h^h>>29)&(m-1);while(k[i]!=~0ull&&k[i]!=x)i=(i+1)&(m-1);if(k[i]==~0ull){k[i]=x;n++;v[i]=y;if(n*2>m){Map z(m*2);for(size_t j=0;j<m;j++)if(k[j]!=~0ull)z.add(k[j],v[j]);*this=move(z);}}else v[i]+=y;}};
// ---- geometry of one job
static const Conf*C;static int W_,KK_,OO,TT,LC,WC;static u64 BoxK,BoxO;static vector<int> TR[8]; // rays from TT
static bool isT(u64 b,int s){return b>>s&1;}
static bool allowed(int s,int m){if(!m)return true;if((m&7)==4){if(isT(KN[KK_],s)&&(m>>3)==WC)return false;if(isT(KN[OO],s)&&(m>>3)==LC)return false;if(isT(KN[TT],s)&&(m>>3)==LC)return false;}return true;} // V1 knights, and no knight of the loser takes on TT
static bool atkT(int m,int d,int col){return m&&(m>>3)==col&&lineP(m&7,d);}
static const int MEN[8]={1,2,3,4,9,10,11,12};
// ---- table of ray states as a minimal automaton. symbol = char, tempo
struct Dfa{vector<map<pair<char,int>,int>> tr;vector<array<int,3>> leaf;int root;map<string,int> memo,sig;const map<string,Row>*T;int n;set<string> pre;
 int cls(const Row&r){int t=r.u==0?0:(r.u<=2&&(r.u1==0||(r.u1==1&&(r.acc&8)))?1:-1);int X=__builtin_popcountll(r.X);if(t<0||X>7)return -1;return t*8+X;}
 int node(const string&p,int g){string mk=p+"/"+char('0'+max(g,-1)+1);auto it=memo.find(mk);if(it!=memo.end())return it->second;string sg;map<pair<char,int>,int> ch;int lf=-1;
  if((int)p.size()==n){if(g>=0){auto r=T->find(p+"/"+char('0'+g));if(r!=T->end())lf=cls(r->second);}if(lf<0)return memo[mk]=-1;sg="L"+to_string(lf);}
  else{for(char c:string("012345678"))for(int t=0;t<2;t++){if(t&&c!='0')continue;if(!pre.count(p+c))continue;int x=node(p+c,g>=0?g:(t?(int)p.size():-1));if(x>=0){ch[{c,t}]=x;sg+=string(1,c)+char('0'+t)+to_string(x)+",";}}if(ch.empty())return memo[mk]=-1;sg=to_string(p.size())+":"+sg;}
  auto s=sig.find(sg);if(s!=sig.end())return memo[mk]=s->second;int id=tr.size();tr.push_back(ch);leaf.push_back({lf,0,0});sig[sg]=id;return memo[mk]=id;}
 void build(const map<string,Row>&t,int rays){T=&t;n=rays;for(auto&x:t)for(int i=0;i<=n;i++)pre.insert(x.first.substr(0,i));root=node("",-1);}};
// ray progress while walking along a ray of a king: 0 no man yet; 1 '0' no tempo; 2 '0' tempo; 3 adjacent own line man, next square not seen; 4+j first man at distance j (2..7) of another kind
static int rayStep(int st,int j,int m,int d,int own,int L){ // j = distance 1.., returns -1 if not allowed
 if(st==3)return m?1:2;if(st)return st;if(!m)return 0;bool lp=lineP(m&7,d),o=(m>>3)==own;if(!o&&lp)return -1;if(o&&lp)return j==1?(L>=2?3:1):2;return j==1?1:4+j;}
static bool raySym(int st,int L,int n,pair<char,int>&y){if(st==0){if(L<n)return false;y={'8',0};}else if(st==1||st==3)y={'0',0};else if(st==2)y={'0',1};else y={char('0'+st-4),0};return true;}
// ---- flags around TT: P 0..2, bit SokP, bit Sok, status of three long rays (0 closed, 1 open, 2 open behind a queen)
struct F{int P,sp,sk,o[3];};
static int packF(const F&f){return f.P|f.sp<<2|f.sk<<3|f.o[0]<<4|f.o[1]<<6|f.o[2]<<8;}
static F unF(int x){return {x&3,x>>2&1,x>>3&1,{x>>4&3,x>>6&3,x>>8&3}};}
static vector<int> LR; // directions of the long rays
static void canon(F&f){if(f.sp||(f.sk&&f.P>=2)){f.sp=1;f.sk=0;f.P=0;for(int&x:f.o)if(x==2)x=0;}} // the mate is certain: forget the details
static bool seeLong(F&f,int i,int m){if(!m||!f.o[i])return true;int d=LR[i];if(f.o[i]==1){if(atkT(m,d,LC))return false;if(atkT(m,d,WC)){f.P=min(2,f.P+1);if((m&7)==1){f.o[i]=2;return true;}}f.o[i]=0;return true;}
 f.o[i]=0;if(atkT(m,d,LC))return true;if(atkT(m,d,WC))f.sp=1;else f.sk=1;return true;}
static bool seeShort(F&f,int d,int m){if(atkT(m,d,LC))return false;if(atkT(m,d,WC)){f.P=min(2,f.P+1);if((m&7)==1)f.sk=1;}return true;}
// what a square means for TT: kind 0 nothing, 1 TT itself, 2 short ray, 3 long ray, 4 knight square
struct Mean{int k,x;};static Mean MN[64];
static bool see(F&f,int s,int m){auto&e=MN[s];if(e.k==1)return !m||(m>>3)==LC;if(e.k==2)return seeShort(f,e.x,m);if(e.k==3)return seeLong(f,e.x,m);if(e.k==4&&m==(WC*8|4))f.P=min(2,f.P+1);return true;}
static int CP[3],ENDC[3]; // number of squares of the long ray inside C0 that follow directly; ENDC: the ray ends there
static int finish(const F&f){ // -1 no; else set of long rays that must be stopped by a harmless man (or end) in C0
 int need=0;for(int i=0;i<3;i++)if(f.o[i]==1){if(!CP[i])return -1;need|=1<<i;}if(f.sp||(f.sk&&f.P>=2))return need;if(f.P>=2)for(int i=0;i<3;i++)if(f.o[i]==2&&CP[i])return need|1<<i;return -1;}
static void setup(int id,int w){C=&CF[id];W_=w;KK_=w?C->b:C->a;OO=w?C->a:C->b;LC=w;WC=1-w;int kx=KK_%8,ky=KK_/8;if((kx!=0&&kx!=7)||(ky!=0&&ky!=7)){puts("not a corner");exit(1);}TT=(kx?6:1)+8*(ky?6:1);BoxK=BoxO=0;
 for(int i=0;i<nr[KK_];i++)for(int t=0;t<C->L[w][i];t++)BoxK|=1ull<<RAY[KK_][RI[KK_][i]].s[t];for(int i=0;i<nr[OO];i++)for(int t=0;t<C->L[1-w][i];t++)BoxO|=1ull<<RAY[OO][RI[OO][i]].s[t];
 for(int j=0;j<id;j++)if(CF[j].a==C->a&&CF[j].b==C->b&&CF[j].T[0].size()&&CF[j].T[1].size()){puts("not the first configuration");exit(1);}
 if(isT(BoxO,TT)||isT(C->C0,TT)||(BoxK&BoxO)){puts("overlap");exit(1);}for(auto&m:MN)m={0,0};MN[TT]={1,0};for(int s=0;s<64;s++)if(isT(KN[TT],s))MN[s]={4,0};
 for(int d=0;d<8;d++){const Ray&r=RAY[TT][d];if(!r.n||r.s[0]==KK_)continue;if(r.n==1)MN[r.s[0]]={2,d};else{int i=LR.size();LR.push_back(d);int t=0;while(t<r.n&&!isT(C->C0,r.s[t])&&!isT(BoxO,r.s[t])&&r.s[t]!=OO){MN[r.s[t]]={3,i};t++;}CP[i]=0;while(t<r.n&&isT(C->C0,r.s[t])){MN[r.s[t]]={5,i*8+CP[i]};CP[i]++;t++;}ENDC[i]=t==r.n;}}
 if(LR.size()!=3){puts("rays");exit(1);}}
static bool full(int s){for(int m:MEN)if(!allowed(s,m))return false;return true;}
static bool plain(int s){return !MN[s].k&&full(s);} // any content allowed, no meaning for TT
struct Key{int type,big,need,sd,sl;bool operator<(const Key&o)const{return tie(type,big,need,sd,sl)<tie(o.type,o.big,o.need,o.sd,o.sl);}};
static void walkKing(int k,int w,const Dfa&A,bool flags,vector<int> rest,map<Key,Map>&out){
 if(A.tr.size()>=4096){puts("automaton too large");exit(1);}int last[3]={-1,-1,-1};for(int i=0;i<3;i++)for(int t=0;t<RAY[TT][LR[i]].n;t++)if(MN[RAY[TT][LR[i]].s[t]].k==3)last[i]=RAY[TT][LR[i]].s[t];bool fl_ok[64];for(int s=0;s<64;s++)fl_ok[s]=full(s);Map cur;S z{};F f0{0,0,0,{1,1,1}};cur.add(enc(z)|(u64)(flags?packF(f0):0)<<30|(u64)A.root<<40,1);
 auto step=[&](int s,bool sk,bool inRay,function<int(int,int)> ray){Map o(1<<14);for(size_t i=0;i<cur.m;i++)if(cur.k[i]!=~0ull){u64 K=cur.k[i];int rs=K>>26&15,fl=K>>30&1023;
   bool set=!inRay||rs==1||rs==2||rs>=4;bool dead=flags&&MN[s].k==3&&fl_ok[s]&&unF(fl).o[MN[s].x]==0; // the line towards TT is already closed
   if(set&&(sk||dead)){o.add(K+(1ull<<(dark(s)?56:52)),cur.v[i]);continue;} // the state of the line is settled
   S a=dec(K&((1<<26)-1));u64 hi=K>>40<<40;for(int j=-1;j<8;j++){int m=j<0?0:MEN[j];if(!allowed(s,m))continue;int r2=ray(rs,m);if(r2<0)continue;int g=fl;if(flags){F f=unF(fl);if(!see(f,s,m))continue;canon(f);if(MN[s].k==3&&last[MN[s].x]==s&&!CP[MN[s].x]){int&x=f.o[MN[s].x];if(x==1)continue;x=0;}g=packF(f);}S b=a;if(m&&!addMan(b,m,s))continue;o.add(enc(b)|(u64)r2<<26|(u64)g<<30|hi,cur.v[i]);}}cur=move(o);if(getenv("TR"))fprintf(stderr,"%c%d:%zu ",'a'+s%8,s/8+1,cur.n);if(cur.n>45000000){fprintf(stderr,"too many states at square %d: %zu\n",s,cur.n);exit(1);}};
 for(int i=0;i<nr[k];i++){const Ray&y=RAY[k][RI[k][i]];int L=C->L[w][i];for(int t=0;t<L;t++)step(y.s[t],plain(y.s[t]),true,[&](int st,int m){return rayStep(st,t+1,m,y.d,w,L);});
  Map o(1<<14);for(size_t q=0;q<cur.m;q++)if(cur.k[q]!=~0ull){u64 K=cur.k[q];pair<char,int> sy;if(!raySym(K>>26&15,L,y.n,sy))continue;auto&t=A.tr[K>>40&4095];auto it=t.find(sy);if(it==t.end())continue;o.add((K&((1ull<<26)-1))|(K&(1023ull<<30))|(u64)it->second<<40|(K>>52<<52),cur.v[q]);}cur=move(o);}
 {Map o(1<<14);for(size_t q=0;q<cur.m;q++)if(cur.k[q]!=~0ull){u64 K=cur.k[q];int c=A.leaf[K>>40&4095][0];o.add((K&((1ull<<40)-1))|(u64)(c/8*2+(c%8>2))<<40|(K>>52<<52),cur.v[q]);}cur=move(o);}
 for(int s:rest){step(s,false,false,[](int st,int){return st;});}
 for(size_t q=0;q<cur.m;q++)if(cur.k[q]!=~0ull){u64 K=cur.k[q];int c=K>>40&4095;int nd=flags?finish(unF(K>>30&1023)):0;if(nd<0)continue;out[{c/2,c%2,nd,(int)(K>>56&15),(int)(K>>52&15)}].add(K&((1<<26)-1),cur.v[q]);}}
static vector<pair<S,U>> region(int need){ // C0 with the first window good and the long rays in need stopped
 vector<int> sq;for(int s=0;s<64;s++)if(isT(C->W[0],s))sq.push_back(s);size_t nw=sq.size();for(int p=0;p<2;p++)for(int s=0;s<64;s++)if(isT(C->C0,s)&&!isT(C->W[0],s)&&(MN[s].k==5)==(p==0))sq.push_back(s);stable_sort(sq.begin()+nw,sq.end(),[](int a,int b){auto f=[](int s){return MN[s].k==5?MN[s].x/8:9;};return f(a)<f(b);});
 // ray memory: 4 bits per ray: 0 no man, else 1+2*index+attacker of the nearest man so far (index <= 6)
 Map cur;S z{};cur.add(enc(z),1);for(size_t i=0;i<sq.size();i++){int s=sq[i];Map o(1<<16);for(size_t q=0;q<cur.m;q++)if(cur.k[q]!=~0ull){u64 K=cur.k[q];S a=dec(K&((1<<26)-1));for(int j=-1;j<8;j++){int m=j<0?0:MEN[j];if(!allowed(s,m))continue;S b=a;if(m&&!addMan(b,m,s))continue;u64 e=K>>26;if(m&&MN[s].k==5){int r=MN[s].x/8,ix=MN[s].x%8;if(need>>r&1){int c=e>>(4*r)&15;if(!c||(c-1)/2>ix){e&=~(15ull<<(4*r));e|=(u64)(1+2*ix+atkT(m,LR[r],LC))<<(4*r);}}}o.add(enc(b)|e<<26,cur.v[q]);}}
  for(int r=0;r<3;r++)if(need>>r&1){bool lastq=MN[s].k==5&&MN[s].x/8==r;for(size_t u=i+1;u<sq.size();u++)if(MN[sq[u]].k==5&&MN[sq[u]].x/8==r)lastq=false;if(!lastq)continue; // line r is decided: keep the good ones, forget the memory
   Map p(1<<14);for(size_t q=0;q<o.m;q++)if(o.k[q]!=~0ull){int c=o.k[q]>>(26+4*r)&15;if(c?(c-1)%2==0:ENDC[r]==1)p.add(o.k[q]&~(15ull<<(26+4*r)),o.v[q]);}o=move(p);}
  if(i<nw){Map p(1<<14);for(size_t q=0;q<o.m;q++)if(o.k[q]!=~0ull){S a=dec(o.k[q]&((1<<26)-1));if(a.t[0]+a.t[1]+a.d[0]+a.d[1]+a.l[0]+a.l[1]<=5&&a.d[0]+a.d[1]<=3&&a.l[0]+a.l[1]<=3)p.add(o.k[q],o.v[q]);}o=move(p);}
  cur=move(o);}
 Map r(1<<14);for(size_t q=0;q<cur.m;q++)if(cur.k[q]!=~0ull){u64 e=cur.k[q]>>26;bool ok=!e;if(ok)r.add(cur.k[q]&((1<<26)-1),cur.v[q]);}
 vector<pair<S,U>> v;for(size_t q=0;q<r.m;q++)if(r.k[q]!=~0ull)v.push_back({dec(r.k[q]),r.v[q]});return v;}
static bool c0ok(const S&s,int c,int type){if(s.q[c]+s.r[c]<1)return false;return type==0||(s.t[c]>=3&&s.n[c]>=1);}
static int msymm(int s,int g){int x=s%8,y=s/8;if(g&1)x=7-x;if(g&2)y=7-y;if(g&4)swap(x,y);return y*8+x;}
int main(int ac,char**av){initg();load("research/lower/classV1.txt");int id=atoi(av[1]),w=atoi(av[2]);setup(id,w);clock_t t0=clock();
 if(ac>3){string l;long n=0,h=0;while(getline(cin,l)){if(stoi(l.substr(l.rfind(' ')+1))!=id)continue;n++;int bd[64]={},r=7,f=0;for(char ch:l){if(ch==' ')break;if(ch=='/'){r--;f=0;}else if(isdigit(ch))f+=ch-'0';else{int k=string(" QRBNK").find(toupper(ch));bd[8*r+f]=k+(islower(ch)?8:0);f++;}}
   bool hit=false;static int last_o[64],last_t[2],last_b;bool seen=false;for(int g=0;g<8&&!seen;g++)for(int cs=0;cs<2&&!seen;cs++){int o[64];{int kw=0,kb=0;for(int s=0;s<64;s++){if(bd[s]==5)kw=s;if(bd[s]==13)kb=s;}int A=msymm(cs?kb:kw,g),B=msymm(cs?kw:kb,g);if(A!=C->a||B!=C->b)continue;seen=true;for(int s=0;s<64;s++)o[msymm(s,g)]=bd[s]?(cs?bd[s]^8:bd[s]):0;}int me=memConf(*C,o);if(me!=1){cerr<<"not a member in this view\n";break;}
     // the predicate, from the description
     string s0=rayState(*C,0,o),s1=rayState(*C,1,o);const Row&r0=C->T[0].at(s0),&r1=C->T[1].at(s1);const Row*R[2]={&r0,&r1};int cn[2][5]={},nn=0,wm=0,wd=0,wl=0,X=0;for(int s=0;s<64;s++)if(o[s]&&isT(C->C0,s)){nn++;cn[o[s]>>3][o[s]&7]++;if(isT(C->W[0],s)){wm++;if((o[s]&7)==3)(dark(s)?wd:wl)++;}}
     bool ok=wm<=5&&wd<=3&&wl<=3;for(int i=0;i<2;i++){const Row&q=*R[i];int x=__builtin_popcountll(q.X);X+=x;if(x>7)ok=false;if(q.u>2||q.u1>1||(q.u1==1&&!(q.acc&8)))ok=false;if(cn[i][1]+cn[i][2]<1)ok=false;if(q.u>0&&(cn[i][1]+cn[i][2]+cn[i][4]<3||cn[i][4]<1))ok=false;}
     {int b0=__builtin_popcountll(r0.X)>2,b1=__builtin_popcountll(r1.X)>2;if(b0&&b1)ok=false;if(nn>C->A0-(b0||b1?9:4))ok=false;}if(!ok)break;
     if(o[TT]&&(o[TT]>>3)==WC)break;int P=0;vector<int> kind(8,0);bool bad=false; // per direction: 1 protector, 2 queen with harmless behind, 3 queen with protector behind, 4 queen behind unusable
     for(int s=0;s<64;s++)if(isT(KN[TT],s)&&(o[s]&7)==4&&o[s]!=0){if((o[s]>>3)==LC)bad=true;else if(isT(BoxK,s))P++;}
     for(int d=0;d<8;d++){const Ray&y=RAY[TT][d];if(!y.n||y.s[0]==KK_)continue;int t=0;bool inC=false,out=false;auto next=[&](int&t)->int{while(t<y.n){if(isT(C->C0,y.s[t]))inC=true;else if(inC||isT(BoxO,y.s[t])||y.s[t]==OO){out=true;return 0;}if(o[y.s[t]])return o[y.s[t]];t++;}return 0;};
       int m=next(t);if(out){bad=true;break;}if(!m)continue;if(atkT(m,d,LC)){bad=true;break;}if(!atkT(m,d,WC)||inC)continue;P++;kind[d]=1;if((m&7)!=1)continue;t++;int m2=next(t);if(out){kind[d]=4;continue;}if(m2&&atkT(m2,d,LC))kind[d]=4;else if(m2&&!inC&&atkT(m2,d,WC))kind[d]=3;else kind[d]=2;}
     if(bad)break;bool good=false;for(int d=0;d<8;d++)if(kind[d]==3||(kind[d]==2&&P>=2))good=true;if(good){hit=true;copy(o,o+64,last_o);for(int i=0;i<2;i++)last_t[i]=R[i]->u>0;last_b=(__builtin_popcountll(r0.X)>2)+(__builtin_popcountll(r1.X)>2);}}
   if(hit){int*o=last_o;F f{0,0,0,{1,1,1}};bool alive=true;auto vis=[&](int s){if(!see(f,s,o[s]))alive=false;canon(f);};for(int s=0;s<64;s++)if(isT(BoxK,s)&&MN[s].k!=3)vis(s);for(int i=0;i<3;i++)for(int t=0;t<RAY[TT][LR[i]].n;t++){int s=RAY[TT][LR[i]].s[t];if(MN[s].k==3)vis(s);}int nd=alive?finish(f):-1;cerr<<"CLS "<<nd<<" "<<last_t[W_]<<last_t[1-W_]<<" "<<last_b<<"\n";}
   if(hit){h++;string b=l.substr(0,l.find(' '));cout<<b<<" ? - - 0 1\n";}}cerr<<id<<" "<<w<<" members "<<n<<" accepted "<<h<<"\n";return 0;}
 Dfa A,B;A.build(C->T[w],nr[KK_]);B.build(C->T[1-w],nr[OO]);fprintf(stderr,"automata %zu %zu\n",A.tr.size(),B.tr.size());
 vector<pair<int,vector<int>>> lim;vector<int> rest;int cD=0,cL=0;for(int i=0;i<3;i++)for(int t=0;t<RAY[TT][LR[i]].n;t++){int s=RAY[TT][LR[i]].s[t];if(MN[s].k!=3)break;if(!isT(BoxK,s))rest.push_back(s);}for(int s=0;s<64;s++)if(s!=KK_&&s!=OO&&!isT(C->C0,s)&&!isT(BoxK,s)&&!isT(BoxO,s)&&!count(rest.begin(),rest.end(),s)){if(plain(s))(dark(s)?cD:cL)++;else if(MN[s].k==4||!MN[s].k){vector<int> mk;for(int m:MEN)if(allowed(s,m))mk.push_back(m);lim.push_back({s,mk});}else rest.push_back(s);}
 auto&lim_=lim;for(auto&q:lim)if(q.second.size()<6){puts("square with other limits");return 1;}
 map<Key,Map> PK,PO;walkKing(KK_,w,A,true,rest,PK);walkKing(OO,1-w,B,false,{},PO);size_t a=0,b=0;set<int> needs;int mD=0,mL=0,oD=0,oL=0;for(auto&x:PK)a+=x.second.n,needs.insert(x.first.need),mD=max(mD,x.first.sd),mL=max(mL,x.first.sl);for(auto&x:PO)b+=x.second.n,oD=max(oD,x.first.sd),oL=max(oL,x.first.sl);mD+=oD;mL+=oL;fprintf(stderr,"near mated king %zu, other king %zu states, plain %d+%d, skipped up to %d+%d, needs %zu, %.0fs\n",a,b,cD,cL,mD,mL,needs.size(),(clock()-t0)/1e6);
 // H[t] = number of ways to fill the region and f plain squares such that everything together is allowed; t = material so far.
 const size_t N=(size_t)324<<16;vector<U> H,G,T2;auto cap=[](const S&s,int c){return s.q[c]*9+s.r[c]*3+s.n[c];};U tot=0;
 auto idx=[&](const S&s){return ((size_t)(cap(s,0)*18+cap(s,1))<<16)|(s.d[0]<<14|s.d[1]<<12|s.l[0]<<10|s.l[1]<<8|s.t[0]<<4|s.t[1]);};
 auto more=[&](vector<U>&X,bool dk,bool k0=true,bool k1=true){ // k0, k1: knights of this colour allowed
  // one plain square of the given colour in front
  for(int c0=0;c0<18;c0++)for(int c1=0;c1<18;c1++){size_t base=(size_t)(c0*18+c1)<<16;int q0=c0/9,r0=c0/3%3,n0=c0%3,q1=c1/9,r1=c1/3%3,n1=c1%3;size_t up[6]={(size_t)((9+r0*3+n0)*18+c1)<<16,(size_t)((q0*9+min(2,r0+1)*3+n0)*18+c1)<<16,(size_t)((q0*9+r0*3+min(2,n0+1))*18+c1)<<16,(size_t)(c0*18+9+r1*3+n1)<<16,(size_t)(c0*18+q1*9+min(2,r1+1)*3+n1)<<16,(size_t)(c0*18+q1*9+r1*3+min(2,n1+1))<<16};
   for(int b=0;b<256;b++){int d0=b>>6,d1=b>>4&3,l0=b>>2&3,l1=b&3;if(d0+d1>4||l0+l1>4){for(int t=0;t<256;t++)T2[base|b<<8|t]=0;continue;}size_t B0=b<<8;U*o=&T2[base|B0];const U*x=&X[base|B0];const U*u0=&X[up[0]|B0],*u1=&X[up[1]|B0],*u2=&X[up[2]|B0],*v0=&X[up[3]|B0],*v1=&X[up[4]|B0],*v2=&X[up[5]|B0];
    int e0=dk?d0:l0,e1=dk?d1:l1;const U*y0=e0<3&&e0+e1<4?&X[base|(size_t)(b+(dk?64:4))<<8]:0,*y1=e1<3&&e0+e1<4?&X[base|(size_t)(b+(dk?16:1))<<8]:0;
    for(int t0_=0;t0_<16;t0_++)for(int t1=0;t1<16;t1++){int t=t0_<<4|t1;U h=x[t];if(t0_<15)h+=u0[t+16]+u1[t+16]+(k0?u2[t+16]:0);if(t1<15)h+=v0[t+1]+v1[t+1]+(k1?v2[t+1]:0);if(y0)h+=y0[t];if(y1)h+=y1[t];o[t]=h;}}}X.swap(T2);};
 struct Ent{U v;unsigned i;};static uint16_t CA[324][324];static int16_t DA[256][256];
 for(int x=0;x<324;x++)for(int y=0;y<324;y++){auto one=[](int a,int b){return min(1,a/9+b/9)*9+min(2,a/3%3+b/3%3)*3+min(2,a%3+b%3);};CA[x][y]=one(x/18,y/18)*18+one(x%18,y%18);}
 for(int x=0;x<256;x++)for(int y=0;y<256;y++){int d0=(x>>6)+(y>>6),d1=(x>>4&3)+(y>>4&3),l0=(x>>2&3)+(y>>2&3),l1=(x&3)+(y&3);DA[x][y]=d0>3||d1>3||l0>3||l1>3||d0+d1>4||l0+l1>4?-1:d0<<6|d1<<4|l0<<2|l1;}
 map<Key,vector<Ent>> LK,LO;for(int side=0;side<2;side++){auto&P=side?PO:PK;auto&L=side?LO:LK;while(!P.empty()){auto it=P.begin();auto&v=L[it->first];v.reserve(it->second.n);for(size_t i=0;i<it->second.m;i++)if(it->second.k[i]!=~0ull)v.push_back({it->second.v[i],(unsigned)idx(dec(it->second.k[i]))});P.erase(it);}}
 H.resize(N);G.resize(N);T2.resize(N);
 for(int need:needs){if(getenv("SKIP")&&strchr(getenv("SKIP"),char(48+need)))continue;auto R=region(need);fprintf(stderr,"region need %d: %zu states %.0fs\n",need,R.size(),(clock()-t0)/1e6);
  for(int ty=0;ty<4;ty++)for(int bg=0;bg<2;bg++){int tk=ty&1,to=ty>>1,mt[2]={LC==0?tk:to,LC==0?to:tk},lim=C->A0-(bg?9:4);
   // collect the pairs of this variant by the number of skipped squares
   map<pair<int,int>,vector<pair<vector<Ent>*,vector<Ent>*>>> J;
   for(auto&x:LK)if(x.first.type==tk&&x.first.need==need)for(auto&y:LO)if(y.first.type==to&&x.first.big+y.first.big==bg)J[{x.first.sd+y.first.sd,x.first.sl+y.first.sl}].push_back({&x.second,&y.second});if(J.empty())continue;
   fill(H.begin(),H.end(),0);for(auto&p:R){const S&s=p.first;int n0=s.t[0]+s.d[0]+s.l[0],n1=s.t[1]+s.d[1]+s.l[1];if(n0+n1>lim||!c0ok(s,0,mt[0])||!c0ok(s,1,mt[1]))continue;
    size_t cp=(size_t)(((1-s.q[0])*9+(2-s.r[0])*3+2-s.n[0])*18+(1-s.q[1])*9+(2-s.r[1])*3+2-s.n[1])<<16; // smallest caps that are enough
    for(int d0=max(0,1-s.d[0]);d0+s.d[0]<=3;d0++)for(int d1=max(0,1-s.d[1]);d1+s.d[1]<=3&&d0+d1+s.d[0]+s.d[1]<=4;d1++)for(int l0=max(0,1-s.l[0]);l0+s.l[0]<=3;l0++)for(int l1=max(0,1-s.l[1]);l1+s.l[1]<=3&&l0+l1+s.l[0]+s.l[1]<=4;l1++)
     for(int nw=11;nw<=15;nw++){int a0=nw-n0-d0-l0,a1=26-nw-n1-d1-l1;if(a0<0||a1<0||a0>15||a1>15)continue;H[cp|(size_t)(d0<<14|d1<<12|l0<<10|l1<<8|a0<<4|a1)]+=p.second;}}
   for(int c=0;c<2;c++)for(int dim=0;dim<3;dim++){int st=dim==0?9:dim==1?3:1,sz=dim==0?2:3;for(int o=0;o<18;o++)for(int val=1;val<sz;val++)for(int u=0;u<18;u++)if(u/st%sz==val){size_t i=(size_t)(c?o*18+u:u*18+o)<<16,j=(size_t)(c?o*18+u-st:(u-st)*18+o)<<16;for(int e=0;e<65536;e++)H[i+e]+=H[j+e];}}
   for(int i=0;i<cD;i++)more(H,true);for(int i=0;i<cL;i++)more(H,false);for(auto&q:lim_)more(H,dark(q.first),count(q.second.begin(),q.second.end(),4),count(q.second.begin(),q.second.end(),12));
   int xd=0;for(auto&x:J)xd=max(xd,x.first.first);
   for(int fd=0;fd<=xd;fd++){int xl=-1;for(auto&x:J)if(x.first.first==fd)xl=max(xl,x.first.second);if(xl>=0){G=H;for(int fl=0;fl<=xl;fl++){auto it=J.find({fd,fl});if(it!=J.end())for(auto&pr:it->second)for(auto&q:*pr.second){const uint16_t*ca=CA[q.i>>16];const int16_t*da=DA[q.i>>8&255];unsigned tq=q.i&255;U h=0;for(auto&p:*pr.first){int e=da[p.i>>8&255];unsigned tt=(p.i&255)+tq;if(e<0||((p.i&15)+(tq&15))>15||tt>255)continue;h+=p.v*G[(size_t)ca[p.i>>16]<<16|(unsigned)e<<8|tt];}tot+=h*q.v;}if(fl<xl)more(G,false);}}if(fd<xd)more(H,true);}
   fprintf(stderr," need %d types %d%d big %d: sum %s %.0fs\n",need,tk,to,bg,str(tot).c_str(),(clock()-t0)/1e6);}}
 printf("config %d loser %d: %s (one king pair), times orbit %d = %s   %.0fs\n",id,w,str(tot).c_str(),C->orb,str(tot*(U)C->orb).c_str(),(clock()-t0)/1e6);}
