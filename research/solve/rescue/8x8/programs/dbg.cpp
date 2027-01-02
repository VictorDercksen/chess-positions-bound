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
static bool prove(const Pos&p,int att,ull budget){ATT=att;PR.clear();salt=((U)rand()<<32)^((U)rand()<<8)^rand()^0x9E3779B97F4A7C15ull;ex=0;lim2=budget;path.clear();U h=hsh(p);if(p.t!=ATT||1)init(p,h);mid(p,h,INF,INF);E*e=look(h);return e&&e->pn==0;}
static long tsize;
static bool tree(const Pos&p,ostream&o,int d){if(++tsize>MAXT||d>400){cerr<<"limit "<<tsize<<" "<<d<<"\n";return false;}auto it=PR.find(hsh(p));if(it==PR.end()){cerr<<"missing d="<<d<<" "<<fen(p)<<" att="<<(p.t==ATT)<<" chk="<<chk(p,p.t)<<" n="<<nlegal(p)<<"\n";return false;}vector<Ch>v;kids(p,v);if(p.t==ATT){Mv m=it->second;for(auto&c:v)if(c.m.s==m.s&&c.m.d==m.d&&c.m.p==m.p){o<<"(m "<<uci(m)<<" ";if(!tree(c.p,o,d+1))return false;o<<")";return true;}return false;}
 if(v.empty()){o<<"#";return chk(p,p.t);}o<<"(r";for(auto&c:v){o<<" "<<uci(c.m)<<" ";if(!tree(c.p,o,d+1))return false;}o<<")";return true;}
int main(int a,char**v){init();mt19937_64 g(5);for(auto&q:Z)for(U&x:q)x=g();ZT=g();for(U&x:ZC)x=g();for(U&x:ZE)x=g();TT.resize(TS);string m=v[1],s;ull bud=atoll(v[2]);
 while(getline(cin,s)){Pos p=parse(s);string res="?";ull t=0;string cert;if(!anyLegal(p))res=chk(p,p.t)?"L":"S";else for(ull b=100;b<=bud&&res=="?";b*=10){if(prove(p,p.t,b))res="W";t+=ex;if(res=="?"){if(prove(p,p.t^1,b))res="L";t+=ex;}}
  if(m=="cert"){string c;if(res=="W"||res=="L"){ostringstream o;tsize=0;if(!tree(p,o,0))res="F";c=o.str();}cout<<fen(p)<<"\t"<<res<<"\t0\t"<<c<<"\n";}
  else{istringstream i(s);string x;for(int j=0;j<6;j++)i>>x;cout<<res<<" 0 "<<x<<" "<<t<<endl;}}}
