// Sound forced-mate prover. Rules: base game (no clocks; infinite play is a draw).
// usage: mate perft FEN depth | mate run FULL CHK BUDGET < fens   | mate cert ... prints strategy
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
static bool lost(const Pos&p,int k,int full);
static map<string,string>*CERT=0; static string fen(const Pos&p);static string uci(Mv m);
// attacker to move mates in <=k moves. quiet attacker moves are tried only while k<=full.
static bool win(const Pos&p,int k,int full,Mv*best=0){Mv l[400];int n=gen(p,l);if(nodes>lim)return false;static thread_local vector<int> dummy;
 int nc=0;Pos ch[400];Mv cm[400];Pos*q=ch; vector<pair<Pos,Mv>> quiet;
 for(int i=0;i<n;i++){Pos x=mk(p,l[i]);nodes++;if(chk(x,p.t))continue;if(chk(x,x.t)){q[nc]=x;cm[nc++]=l[i];}else if(k>=2&&k<=full)quiet.push_back({x,l[i]});}
 for(int i=0;i<nc;i++)if(!anyLegal(q[i])){if(best)*best=cm[i];return true;}
 for(int j=2;j<=k;j++){
  for(int i=0;i<nc;i++)if(lost(q[i],j-1,full)){if(best)*best=cm[i];return true;}
  if(j<=full)for(auto&x:quiet)if(lost(x.first,j-1,full)){if(best)*best=x.second;return true;}
  if(nodes>lim)return false;}
 return false;}
// side to move has at least one legal move or is mated; every legal move loses to a mate in <=k
static bool lost(const Pos&p,int k,int full){Mv l[400];int n=gen(p,l);int c=0;Pos q[400];
 for(int i=0;i<n;i++){Pos x=mk(p,l[i]);nodes++;if(!chk(x,p.t))q[c++]=x;}
 if(!c)return chk(p,p.t); if(k<=0)return false;
 for(int j=1;j<=k;j++){bool ok=true;for(int i=0;i<c;i++)if(!win(q[i],j,full)){ok=false;swap(q[i],q[0]);break;}if(ok)return true;if(nodes>lim)return false;}
 return false;}
static Pos parse(const string&f){Pos p;memset(&p,0,sizeof p);istringstream i(f);string b,t,c,e;i>>b>>t>>c>>e;int r=7,x=0;for(char h:b){if(h=='/'){r--;x=0;}else if(isdigit(h))x+=h-'0';else{int k=string("pnbrqk").find(tolower(h));int c=isupper(h)?0:1;p.pc[c][k]|=1ull<<(8*r+x);p.oc[c]|=1ull<<(8*r+x);x++;}}
 p.t=t=="b";for(char h:c){size_t z=string("KQkq").find(h);if(z!=string::npos)p.cr|=1<<z;}p.ep=e=="-"?-1:(e[0]-'a')+8*(e[1]-'1');return p;}
static string sq(int s){return string(1,'a'+s%8)+char('1'+s/8);}
static string uci(Mv m){string r=sq(m.s)+sq(m.d);if(m.p)r+="pnbrqk"[m.p];return r;}
static string fen(const Pos&p){string r;for(int y=7;y>=0;y--){int e=0;for(int x=0;x<8;x++){int s=8*y+x;char h=0;for(int c=0;c<2;c++)for(int k=0;k<6;k++)if(p.pc[c][k]>>s&1)h=c?"pnbrqk"[k]:"PNBRQK"[k];if(!h)e++;else{if(e)r+=char('0'+e);e=0;r+=h;}}if(e)r+=char('0'+e);if(y)r+='/';}
 r+=p.t?" b ":" w ";string c;for(int i=0;i<4;i++)if(p.cr>>i&1)c+="KQkq"[i];r+=c.empty()?"-":c;r+=" "+(p.ep<0?string("-"):sq(p.ep));return r;}
static void tree(const Pos&p,int k,int full,bool att_,ostream&o){ // S-expression certificate
 if(att_){Mv b;for(int j=1;j<=k;j++){nodes=0;if(win(p,j,full,&b)){o<<"(m "<<uci(b)<<" ";tree(mk(p,b),j-1,full,false,o);o<<")";return;}}o<<"FAIL";}
 else{Mv l[400];int n=gen(p,l);vector<pair<Mv,Pos>>v;for(int i=0;i<n;i++){Pos x=mk(p,l[i]);if(!chk(x,p.t))v.push_back({l[i],x});}
  if(v.empty()){o<<"#";return;}o<<"(r";for(auto&x:v){o<<" "<<uci(x.first)<<" ";tree(x.second,k,full,true,o);}o<<")";}}
int main(int a,char**v){init();string m=v[1];
 if(m=="perft"){Pos p=parse(v[2]);cout<<perft(p,atoi(v[3]))<<"\n";return 0;}
 int full=atoi(v[2]),deep=atoi(v[3]);ull bud=atoll(v[4]);string s;
 while(getline(cin,s)){if(s.empty())continue;Pos p=parse(s);string res="?";int kk=0;ull tot=0;nodes=0;lim=bud;
  if(!anyLegal(p))res=chk(p,p.t)?"L":"S";
  else for(int k=1;k<=deep&&res=="?";k++){nodes=0;if(win(p,k,full)){res="W";kk=k;}tot+=nodes;if(res!="?")break;nodes=0;if(lost(p,k,full)){res="L";kk=k;}tot+=nodes;if(tot>bud)break;}
  if(m=="cert"){cout<<fen(p)<<"\t"<<res<<"\t"<<kk<<"\t";if(res=="W"||(res=="L"))tree(p,kk,full,res=="W",cout);cout<<"\n";}
  else {istringstream i(s);string x;for(int j=0;j<6;j++)i>>x;cout<<res<<" "<<kk<<" "<<x<<" "<<tot<<"\n";}}
}
