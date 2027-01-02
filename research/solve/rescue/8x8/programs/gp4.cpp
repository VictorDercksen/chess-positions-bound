// Sound forced-mate prover. Rules: base game (no clocks; infinite play is a draw).
// df-pn prover for forced mates, all moves of both sides. usage: pns run|cert EXPANSIONS < fens
#include <bits/stdc++.h>
using namespace std; typedef uint64_t U; typedef unsigned long long ull;
enum{P,N,B,R,Q,K};
static U RAY[8][64],NA[64],KA[64],PA[2][64];
static const int DF[8]={1,0,1,-1,-1,0,-1,1},DR[8]={0,1,1,1,0,-1,-1,-1}; // 0..3 positive dirs: E,N,NE,NW ; 4..7 negative: W,S,SW,SE
static void init(){for(int s=0;s<64;s++){int f=s%8,r=s/8;for(int d=0;d<8;d++){U b=0;for(int k=1;k<8;k++){int x=f+k*DF[d],y=r+k*DR[d];if(x<0||x>7||y<0||y>7)break;b|=1ull<<(8*y+x);}RAY[d][s]=b;}
 for(int dx=-2;dx<=2;dx++)for(int dy=-2;dy<=2;dy++){int x=f+dx,y=r+dy;if(x<0||x>7||y<0||y>7)continue;U b=1ull<<(8*y+x);if(abs(dx*dy)==2)NA[s]|=b;if(max(abs(dx),abs(dy))==1)KA[s]|=b;}
 for(int c=0;c<2;c++)for(int dx=-1;dx<=1;dx+=2){int x=f+dx,y=r+(c?-1:1);if(x>=0&&x<8&&y>=0&&y<8)PA[c][s]|=1ull<<(8*y+x);}}}
static inline U ray(int d,int s,U o){U a=RAY[d][s],b=a&o;if(!b)return a;int t=d<4?__builtin_ctzll(b):63-__builtin_clzll(b);return a^RAY[d][t];}
static inline U rook(int s,U o){return ray(0,s,o)|ray(1,s,o)|ray(4,s,o)|ray(5,s,o);}
static inline U bish(int s,U o){return ray(2,s,o)|ray(3,s,o)|ray(6,s,o)|ray(7,s,o);}
struct Pos{U pc[2][6];U oc[2];uint8_t t,cr;int8_t ep;}; // cr bits KQkq =1,2,4,8
struct Mv{uint8_t s,d,p,k;}; // p promo kind or 0 ; k moving kind
static inline bool att(const Pos&p,int c,int s){U o=p.oc[0]|p.oc[1];const U*x=p.pc[c];return (NA[s]&x[N])||(KA[s]&x[K])||(PA[c^1][s]&x[P])||((x[R]|x[Q])&rook(s,o))||((x[B]|x[Q])&bish(s,o));}
static inline bool chk(const Pos&p,int c){return att(p,c^1,__builtin_ctzll(p.pc[c][K]));}
static inline Pos mk(const Pos&p,Mv m){Pos q=p;int c=p.t,e=c^1;U s=1ull<<m.s,d=1ull<<m.d;q.pc[c][m.k]^=s;q.oc[c]^=s|d;q.pc[c][m.p?m.p:m.k]|=d;
 if(q.oc[e]&d){q.oc[e]^=d;for(int k=0;k<6;k++)q.pc[e][k]&=~d;}
 else if(m.k==P&&(m.s%8)!=(m.d%8)){U x=1ull<<(m.s/8*8+m.d%8);q.oc[e]&=~x;q.pc[e][P]&=~x;}
 if(m.k==K&&m.s%8==4&&(m.d%8==6||m.d%8==2)&&(m.s/8==m.d/8)){int b=m.s/8*8;U a=m.d%8==6?1ull<<(b+7)|1ull<<(b+5):1ull<<b|1ull<<(b+3);q.pc[c][R]^=a;q.oc[c]^=a;}
 auto T=[&](int n){return m.s==n||m.d==n;};
 if(q.cr){if(T(4)||T(7))q.cr&=~1;if(T(4)||T(0))q.cr&=~2;if(T(60)||T(63))q.cr&=~4;if(T(60)||T(56))q.cr&=~8;}
 q.ep=-1;if(m.k==P&&abs(m.d-m.s)==16)q.ep=(m.s+m.d)/2;q.t=e;return q;}
static int gen(const Pos&p,Mv*l){int n=0,c=p.t;U own=p.oc[c],opp=p.oc[c^1],o=own|opp;
 for(int k=N;k<=K;k++)for(U b=p.pc[c][k];b;b&=b-1){int s=__builtin_ctzll(b);U a=k==N?NA[s]:k==K?KA[s]:k==B?bish(s,o):k==R?rook(s,o):rook(s,o)|bish(s,o);for(a&=~own;a;a&=a-1)l[n++]={(uint8_t)s,(uint8_t)__builtin_ctzll(a),0,(uint8_t)k};}
 int up=c?-8:8;for(U b=p.pc[c][P];b;b&=b-1){int s=__builtin_ctzll(b);U a=PA[c][s]&(opp|(p.ep>=0?1ull<<p.ep:0));int d=s+up;if(!(o>>d&1)){a|=1ull<<d;if(s/8==(c?6:1)&&!(o>>(d+up)&1))a|=1ull<<(d+up);}
  for(;a;a&=a-1){int t=__builtin_ctzll(a);if(t/8==(c?0:7))for(int k:{Q,N,R,B})l[n++]={(uint8_t)s,(uint8_t)t,(uint8_t)k,P};else l[n++]={(uint8_t)s,(uint8_t)t,0,P};}}
 int b=c?56:0;if(p.pc[c][K]>>(b+4)&1){if((p.cr>>(2*c)&1)&&!(o>>(b+5)&3)&&!att(p,c^1,b+4)&&!att(p,c^1,b+5))l[n++]={(uint8_t)(b+4),(uint8_t)(b+6),0,K};
  if((p.cr>>(2*c+1)&1)&&!(o>>(b+1)&7)&&!att(p,c^1,b+4)&&!att(p,c^1,b+3))l[n++]={(uint8_t)(b+4),(uint8_t)(b+2),0,K};}
 return n;}
static ull nodes,lim;
static bool anyLegal(const Pos&p){Mv l[400];int n=gen(p,l);for(int i=0;i<n;i++)if(!chk(mk(p,l[i]),p.t))return true;return false;}
static ull perft(const Pos&p,int d){Mv l[400];int n=gen(p,l);ull r=0;for(int i=0;i<n;i++){Pos q=mk(p,l[i]);if(chk(q,p.t))continue;r+=d<=1?1:perft(q,d-1);}return r;}
static Pos parse(const string&f){Pos p;memset(&p,0,sizeof p);istringstream i(f);string b,t,c,e;i>>b>>t>>c>>e;int r=7,x=0;for(char h:b){if(h=='/'){r--;x=0;}else if(isdigit(h))x+=h-'0';else{int k=string("pnbrqk").find(tolower(h));int c=isupper(h)?0:1;p.pc[c][k]|=1ull<<(8*r+x);p.oc[c]|=1ull<<(8*r+x);x++;}}
 p.t=t=="b";for(char h:c){size_t z=string("KQkq").find(h);if(z!=string::npos)p.cr|=1<<z;}p.ep=e=="-"?-1:(e[0]-'a')+8*(e[1]-'1');return p;}
static string sq(int s){return string(1,'a'+s%8)+char('1'+s/8);}
static string uci(Mv m){string r=sq(m.s)+sq(m.d);if(m.p)r+="pnbrqk"[m.p];return r;}
static string fen(const Pos&p){string r;for(int y=7;y>=0;y--){int e=0;for(int x=0;x<8;x++){int s=8*y+x;char h=0;for(int c=0;c<2;c++)for(int k=0;k<6;k++)if(p.pc[c][k]>>s&1)h=c?"pnbrqk"[k]:"PNBRQK"[k];if(!h)e++;else{if(e)r+=char('0'+e);e=0;r+=h;}}if(e)r+=char('0'+e);if(y)r+='/';}
 r+=p.t?" b ":" w ";string c;for(int i=0;i<4;i++)if(p.cr>>i&1)c+="KQkq"[i];r+=c.empty()?"-":c;r+=" "+(p.ep<0?string("-"):sq(p.ep));return r;}

static const uint32_t INF=1u<<30; static U Z[64][13],ZT,ZC[16],ZE[65];
static U hsh(const Pos&p){U h=p.t?ZT:0;for(int c=0;c<2;c++)for(int k=0;k<6;k++)for(U b=p.pc[c][k];b;b&=b-1)h^=Z[__builtin_ctzll(b)][1+k+6*c];return h^ZC[p.cr]^ZE[p.ep+1];}
struct E{U k;uint32_t pn,dn;}; static const size_t TS=1<<21; static vector<E>TT; static U salt;static long MAXT=2000000; static int ATT; static ull ex,lim2;
static E*look(U k){k^=salt;size_t i=k&(TS-1);for(int j=0;j<4;j++)if(TT[i^j].k==k)return &TT[i^j];return 0;}
static void put(U k,uint32_t pn,uint32_t dn){k^=salt;size_t i=k&(TS-1);int b=0;ull bw=~0ull;for(int j=0;j<4;j++){E&e=TT[i^j];if(e.k==k){e.pn=pn;e.dn=dn;return;}ull w=(e.k==0)?0:(e.pn==0?1ull<<40:e.dn==0?1ull<<39:min(e.pn,1u<<20)+min(e.dn,1u<<20));if(w<bw)bw=w,b=j;}TT[i^b]={k,pn,dn};}
static unordered_map<U,Mv> PR; // proved positions with the winner's move (or a marker)
struct Ch{Pos p;U h;Mv m;}; static vector<U> path;
static int kids(const Pos&p,vector<Ch>&v){Mv l[400];int n=gen(p,l);v.clear();for(int i=0;i<n;i++){Pos x=mk(p,l[i]);if(!chk(x,p.t))v.push_back({x,hsh(x),l[i]});}return v.size();}
static int nlegal(const Pos&p){Mv l[400];int n=gen(p,l),r=0;for(int i=0;i<n;i++)r+=!chk(mk(p,l[i]),p.t);return r;}
static void init(const Pos&p,U h){ // first estimate for a node that is not in the table
 if(p.t!=ATT){bool c=chk(p,p.t);if(c){int n=nlegal(p);if(!n){put(h,0,INF);PR.emplace(h,Mv{0,0,0,9});}else put(h,n,1);}else put(h,24,1);}
 else put(h,1,1);}
static void mid(const Pos&p,U h,uint32_t tp,uint32_t td){vector<Ch>v;kids(p,v);ex++;bool att=p.t==ATT;
 if(v.empty()){bool c=chk(p,p.t);if(!att&&c){put(h,0,INF);PR.emplace(h,Mv{0,0,0,9});}else put(h,INF,0);return;}
 for(auto&c:v)if(!look(c.h))init(c.p,c.h);
 path.push_back(h);
 while(true){uint32_t b1=INF,b2=INF,mx=0,cnt=0;int bi=-1;bool allz=true; // att: pn=min, dn=max+count ; def: dn=min, pn=max+count
  for(size_t i=0;i<v.size();i++){E*e=look(v[i].h);uint32_t pn=1,dn=1;if(e)pn=e->pn,dn=e->dn;else if(PR.count(v[i].h))pn=0,dn=INF;for(U q:path)if(q==v[i].h){pn=INF;dn=0;}
   uint32_t a=att?pn:dn,s=att?dn:pn;if(a<b1){b2=b1;b1=a;bi=i;}else if(a<b2)b2=a;if(s){cnt++;mx=max(mx,s);}}
  uint32_t S=cnt?min(INF,mx>=INF?INF:mx+cnt-1):0;uint32_t pn=att?b1:S,dn=att?S:b1;
  if(pn>=tp||dn>=td||ex>=lim2||path.size()>90||pn==0||dn==0){if(pn==0)PR.emplace(h,att?v[bi].m:Mv{0,0,0,8});put(h,pn,dn);break;}
  E*e=look(v[bi].h);uint32_t cs=e?(att?e->dn:e->pn):1;uint32_t T1=min(att?tp:td,b2>=INF?INF:b2+1+b2/4),T2=att?td:tp;uint32_t rest=S-cs;T2=T2>=INF?INF:(mx==cs?T2-(cnt-1):T2-(cnt-1));if((int)T2<1)T2=1;(void)rest;
  mid(v[bi].p,v[bi].h,att?T1:T2,att?T2:T1);}
 path.pop_back();}
static bool prove(const Pos&p,int att,ull budget){ATT=att;salt=((U)rand()<<32)^((U)rand()<<8)^rand()^0x9E3779B97F4A7C15ull;ex=0;lim2=budget;path.clear();U h=hsh(p);if(p.t!=ATT||1)init(p,h);mid(p,h,INF,INF);E*e=look(h);return e&&e->pn==0;}
static long tsize;
static bool tree(const Pos&p,ostream&o,int d){if(++tsize>MAXT||d>400)return false;auto it=PR.find(hsh(p));if(it==PR.end())return false;vector<Ch>v;kids(p,v);if(p.t==ATT){Mv m=it->second;for(auto&c:v)if(c.m.s==m.s&&c.m.d==m.d&&c.m.p==m.p){o<<"(m "<<uci(m)<<" ";if(!tree(c.p,o,d+1))return false;o<<")";return true;}return false;}
 if(v.empty()){o<<"#";return chk(p,p.t);}o<<"(r";for(auto&c:v){o<<" "<<uci(c.m)<<" ";if(!tree(c.p,o,d+1))return false;}o<<")";return true;}

// ---- engine-guided prover: Stockfish suggests the winner's moves, proof-number search closes the short wins
#include <unistd.h>
static FILE*fo=0,*fi=0;static int SFN=40000;static ull asked=0,spent=0;static double T0,TL;
static int MPV=getenv("MPV")?atoi(getenv("MPV")):3;static int RA=getenv("RA")?atoi(getenv("RA")):8;static double EF=getenv("EF")?atof(getenv("EF")):1;static int EM=getenv("EM")?atoi(getenv("EM")):3000000;static double now(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static void ostart(){int a[2],b[2];if(pipe(a)||pipe(b))exit(5);if(!fork()){dup2(a[0],0);dup2(b[1],1);close(a[1]);close(b[0]);execl("/home/claude/sf/sfbin","sf",(char*)0);_exit(1);}close(a[0]);close(b[1]);fo=fdopen(a[1],"w");fi=fdopen(b[0],"r");fprintf(fo,"setoption name Hash value 64\nsetoption name MultiPV value %d\nisready\n",MPV);fflush(fo);char l[9999];while(fgets(l,9999,fi))if(!strncmp(l,"readyok",7))break;}
struct Adv{int n=0;int nd=0;int sc[3];string m[3],rp[3];};static unordered_map<U,Adv> AD;
static const Adv&ask(const Pos&p,U h,int nodes){auto it=AD.find(h);if(it!=AD.end()&&(nodes<it->second.nd*RA||(it->second.n&&abs(it->second.sc[0])>20000)))return it->second;if(!fo)ostart();asked++;fprintf(fo,"position fen %s 0 1\ngo nodes %d\n",fen(p).c_str(),nodes);fflush(fo);Adv A;char l[9999];while(true){if(!fgets(l,9999,fi)){exit(6);}if(!strncmp(l,"bestmove",8))break;istringstream i(l);string t;int k=0,sc=0;string mv,rp;while(i>>t){if(t=="multipv")i>>k;else if(t=="score"){string u;int c;i>>u>>c;sc=u=="cp"?c:c>0?30000-c:-30000-c;}else if(t=="pv"){i>>mv;rp.clear();i>>rp;break;}}if(k>=1&&k<=3&&!mv.empty()){A.sc[k-1]=sc;A.m[k-1]=mv;A.rp[k-1]=rp;A.n=max(A.n,k);}}{A.nd=nodes;return AD[h]=A;}}
static unordered_map<U,string> RP;static int BF=getenv("BF")?atoi(getenv("BF")):6;static unordered_map<U,ull> FB;static unordered_set<U> INP;static ull BASE=1000;
static bool quick(const Pos&p,U h,ull b){salt=((U)rand()<<32)^((U)rand()<<8)^rand()^0x9E3779B97F4A7C15ull;ex=0;lim2=b;path.clear();init(p,h);mid(p,h,INF,INF);spent+=ex+20;return PR.count(h);}
static ull simn=0,simok=0;static int SIMQ=getenv("SIMQ")?atoi(getenv("SIMQ")):60,SIMT=getenv("SIMT")?atoi(getenv("SIMT")):3;
static bool sim(const Pos&p,U h,const Pos&q,int d,int&fuel){if(PR.count(h))return true;if(INP.count(h)||d>200||--fuel<0)return false;spent+=2;vector<Ch>v;kids(p,v);
 if(p.t==ATT){auto it=PR.find(hsh(q));if(it!=PR.end()&&it->second.k<8){Mv m=it->second;for(auto&c:v)if(c.m.s==m.s&&c.m.d==m.d&&c.m.p==m.p&&c.m.k==m.k){if(sim(c.p,c.h,mk(q,m),d+1,fuel)){PR.emplace(h,c.m);return true;}break;}}
  return SIMQ&&quick(p,h,SIMQ);}
 if(v.empty()){if(!chk(p,p.t))return false;PR.emplace(h,Mv{0,0,0,9});return true;}
 if((int)v.size()>0){vector<Ch>w;kids(q,w);for(auto&c:v){if(PR.count(c.h))continue;bool ok=false,f=false;for(auto&x:w)if(x.m.s==c.m.s&&x.m.d==c.m.d&&x.m.p==c.m.p&&x.m.k==c.m.k){f=true;if(PR.count(x.h))ok=sim(c.p,c.h,x.p,d+1,fuel);break;}if(!ok&&!f&&SIMQ)ok=quick(c.p,c.h,SIMQ);if(!ok)return false;}}
 PR.emplace(h,Mv{0,0,0,8});return true;}
static bool win(const Pos&p,U h,ull B,int d){if(PR.count(h))return true;if(INP.count(h)||d>120||now()-T0>TL)return false;auto f=FB.find(h);if(f!=FB.end()&&f->second>=B)return false;
 ull s0=spent;ull done=f==FB.end()?0:f->second;if(done<BASE*8||B>done*8){static int QF=getenv("QF")?atoi(getenv("QF")):6,QM=getenv("QM")?atoi(getenv("QM")):40000;ull q=min<ull>(max<ull>(B/QF,100),QM);if(quick(p,h,q))return true;}
 vector<Ch>v;kids(p,v);if(v.empty()){FB[h]=~0ull;return false;}
 INP.insert(h);struct G{U h;~G(){INP.erase(h);}}g{h};bool ok=false;
 if(p.t==ATT){int nn=max<double>(SFN,min<double>(EM,B*EF));ull a0=asked;const Adv A=ask(p,h,nn);if(asked!=a0)spent+=nn/10;vector<int> c;for(int k=0;k<A.n;k++){if(A.sc[k]<150||(A.sc[k]<A.sc[0]-300&&A.sc[0]<2000))continue;for(size_t i=0;i<v.size();i++)if(uci(v[i].m)==A.m[k])c.push_back(i);}
  if(c.empty()){FB[h]=max(FB[h],B*4);return false;}
  for(int r=0;r<2&&!ok;r++)for(size_t k=0;k<c.size()&&!ok;k++){ull u=spent-s0;if(u>=B)break;ull b=r==0?(k==0?B/2:B/6):B-u;b=min(b,B-u);for(int j=0;j<A.n;j++)if(uci(v[c[k]].m)==A.m[j])RP[v[c[k]].h]=A.rp[j];if(win(v[c[k]].p,v[c[k]].h,b,d+1)){PR.emplace(h,v[c[k]].m);ok=true;}if(r&&k==0)break;}}
 else{static int PF=getenv("PF")?atoi(getenv("PF")):4;vector<Ch*> done1;bool lead=false;if(BF){auto it=RP.find(h);if(it!=RP.end())for(size_t i=0;i<v.size();i++)if(uci(v[i].m)==it->second){swap(v[0],v[i]);lead=true;break;}}for(auto&c:v)if(PR.count(c.h))done1.push_back(&c);ull part=max<ull>(100,B/(PF*v.size()));for(;;part*=3){bool all=true,dead=false;for(auto&c:v){if(PR.count(c.h))continue;ull u=spent-s0;if(u>=B){all=false;break;}ull b=min<ull>(lead&&&c==&v[0]?part*BF:part,B-u);if(SIMT){bool y=false;int t=0;for(size_t i=done1.size();i-->0&&t<SIMT&&!y;t++){int fuel=2000;simn++;y=sim(c.p,c.h,done1[i]->p,d+1,fuel);}if(y){simok++;continue;}}if(win(c.p,c.h,b,d+1)){done1.push_back(&c);}else{all=false;if(lead&&&c==&v[0]){if(FB.count(c.h)&&FB[c.h]>=B*2)dead=true;break;}if(FB.count(c.h)&&FB[c.h]>=B*2){dead=true;break;}}}
   if(all){PR.emplace(h,Mv{0,0,0,8});ok=true;break;}if(dead||spent-s0>=B||part>=B||now()-T0>TL)break;}}
 if(!ok)FB[h]=max(FB.count(h)?FB[h]:0,B);return ok;}
int main(int a,char**v){init();mt19937_64 g(5);for(auto&q:Z)for(U&x:q)x=g();ZT=g();for(U&x:ZC)x=g();for(U&x:ZE)x=g();TT.resize(TS);TL=atof(v[1]);if(a>2)SFN=atoi(v[2]);string s;
 while(getline(cin,s)){Pos p=parse(s);U h=hsh(p);T0=now();asked=spent=0;string res="?",cert;PR.clear();AD.clear();RP.clear();FB.clear();ostringstream o;
  const Adv&A=ask(p,h,1000000);int sc=A.n?A.sc[0]:0;if(abs(sc)>=250){ATT=sc>0?p.t:p.t^1;for(ull B=20000;now()-T0<TL;B*=3){if(win(p,h,B,0)){res=ATT==p.t?"W":"L";break;}if(FB.count(h)&&FB[h]==~0ull)break;}
   if(res!="?"){tsize=0;if(!tree(p,o,0))res="F";cert=o.str();}}
  cout<<fen(p)<<"\t"<<res<<"\t"<<sc<<" "<<asked<<" "<<spent<<" "<<PR.size()<<" "<<tsize<<" "<<simn<<"/"<<simok<<" "<<now()-T0<<"\t"<<cert<<endl;tsize=0;}}
