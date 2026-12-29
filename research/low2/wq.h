// Openings as programs of quiet moves. prog frame nw seconds c outfile [seed]
// A short game with all captures, then men move one after the other (tempo men on both sides).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned short M; typedef vector<int> VI;
enum{P=1,N,B,R,Q,K};
static mt19937_64 rng; double rnd(){return (rng()>>11)*(1.0/9007199254740992.0);} int ri(int n){return rng()%n;}
template<class T> T& pick(vector<T>&v){return v[ri(v.size())];}
template<class T> void shuf(vector<T>&v){shuffle(v.begin(),v.end(),rng);}
M bt(int c,int k){return 1<<(k+6*c);} const M ANY[2]={0x3c,0x3c<<6};
bool dk(int s){return (s/8+s%8)%2==0;}
struct Fail{int l;};
bool adj(int a,int b){return abs(a%8-b%8)<=1&&abs(a/8-b/8)<=1;}  // tempo men that slide go one square 
#define FAIL throw Fail{__LINE__}
int D8[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}},NDD[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
int sh(int s,int dx,int dy){int x=s%8+dx,y=s/8+dy;return x>=0&&x<8&&y>=0&&y<8?8*y+x:-1;}
VI RAY[8][64],NBR[64],KBR[64],PA[2][64];
void init(){for(int s=0;s<64;s++){for(int d=0;d<8;d++){int t=s;while((t=sh(t,D8[d][0],D8[d][1]))>=0)RAY[d][s].push_back(t);t=sh(s,D8[d][0],D8[d][1]);if(t>=0)KBR[s].push_back(t);t=sh(s,NDD[d][0],NDD[d][1]);if(t>=0)NBR[s].push_back(t);}
 for(int c=0;c<2;c++)for(int dx:{1,-1}){int t=sh(s,dx,c==0?-1:1);if(t>=0)PA[c][s].push_back(t);}}}
bool calm(const M*A,int c,int k){int o=1-c;M n=bt(o,N),q=bt(o,Q),kb=bt(o,K),p=bt(o,P);
 for(int t:NBR[k])if(A[t]&n)return false; for(int t:KBR[k])if(A[t]&kb)return false; for(int t:PA[o][k])if(A[t]&p)return false;
 for(int d=0;d<8;d++){M m=q|bt(o,d<4?R:B);for(int t:RAY[d][k]){if(A[t]&m)return false;if(!(A[t]&1))break;}} return true;}
struct Tm{int a,a1,ka,c,c1,kc;bool operator==(const Tm&o)const{return a==o.a&&a1==o.a1&&ka==o.ka&&c==o.c&&c1==o.c1&&kc==o.kc;}
 bool has(int s)const{return s==a||s==a1||s==c||s==c1;}};
bool safeT(M*A,const Tm&T,const int*KS){if(A[T.a]!=1||A[T.a1]!=1||A[T.c]!=1||A[T.c1]!=1)return false;bool ok=true;
 for(int x:{T.a,T.a1}){A[x]=bt(0,T.ka);for(int y:{T.c,T.c1}){A[y]=bt(1,T.kc);ok=calm(A,0,KS[0])&&calm(A,1,KS[1]);A[y]=1;if(!ok)break;}A[x]=1;if(!ok)return false;}return true;}
void hops(const M*A,const Tm*T,int k,int x,VI&o){o.clear();auto fr=[&](int t){return A[t]==1&&!(T&&T->has(t));};
 if(k==N){for(int t:NBR[x])if(fr(t))o.push_back(t);return;} if(k==K){for(int t:KBR[x])if(fr(t))o.push_back(t);return;}
 for(int d=(k==B?4:0);d<(k==R?4:8);d++)for(int t:RAY[d][x]){if(!fr(t))break;o.push_back(t);}}
int sym(char f,int s){int x=s%8,y=s/8;switch(f){case'A':return s;case'B':return 8*y+7-x;case'C':return 8*(7-y)+x;case'D':return 63-s;case'E':return 8*x+y;case'F':return 8*x+7-y;case'G':return 8*(7-x)+y;}return 8*(7-x)+7-y;}
int mskA(int n){switch(n){case 0:return 0x40;case 56:return 0x1000;case 1:case 8:return 0x33c;case 9:return 0x53c;case 57:case 48:return 0xf0c;case 49:return 0xf14;case 10:case 17:return 0xe3d;case 50:case 41:return 0xf39;}return 0xf3d;}
typedef set<int> SI;
struct Par{int p[64];Par(){fill(p,p+64,-2);}bool has(int s)const{return p[s]!=-2;}VI way(int z)const{VI r;while(p[z]>=0){r.push_back(z);z=p[z];}reverse(r.begin(),r.end());return r;}};
string js(const VI&v){string r="[";for(size_t i=0;i<v.size();i++)r+=(i?",":"")+to_string(v[i]);return r+"]";}
const char KC[]="?PNBRQK"; string kn(int k){return string("\"")+KC[k]+"\"";}
struct S{M A[64];Tm T;int KS[2];vector<string> ins;int cost=0;int w1,w1_,w2,w2_,wd,b1,b1_,b2,b2_,bd,wk,bk;int A0[64];VI wins;int why=0;
 void frame(char f){auto g=[&](int s){return sym(f,s);};w1=g(1);w1_=g(2);w2=g(8);w2_=g(16);wd=g(9);b1=g(57);b1_=g(58);b2=g(48);b2_=g(40);bd=g(49);wk=g(0);bk=g(56);for(int q=0;q<64;q++)A0[g(q)]=mskA(q);
  for(int o:{4,12,20,28,36,3,11,19,27,35,18}){int m=99;for(int q:cells(o))m=min(m,g(q));wins.push_back(m);}}
 static VI cells(int o){VI r;for(int j=0;j<4;j++)for(int i=0;i<4;i++)r.push_back(o+8*j+i);return r;}
 VI pawns(int c){VI r;for(int x=0;x<64;x++)if(A[x]==bt(c,P))r.push_back(x);return r;}
 vector<pair<int,int>> known(int c){vector<pair<int,int>> r;for(int x=0;x<64;x++)for(int k=N;k<=Q;k++)if(A[x]==bt(c,k))r.push_back({x,k});return r;}
 Par reach(M m,int x,int k,int c,const SI&av={}){Par r;r.p[x]=-1;deque<int> q{x};int ks[2]={KS[0],KS[1]};VI h;while(!q.empty()){int u=q.front();q.pop_front();hops(A,&T,k,u,h);shuf(h);for(int y:h){if(r.has(y)||av.count(y))continue;A[y]=m;if(k==K)ks[c]=y;bool ok=safeT(A,T,ks);A[y]=1;if(ok){r.p[y]=u;q.push_back(y);}}}return r;}
 int move(int x,int k,const SI&goal,const SI&av={}){if(goal.count(x))return x;int c=A[x]<128&&A[x]!=bt(1,P)?0:1;if(A[x]>=128)c=1;M m=A[x];A[x]=1;Par r=reach(m,x,k,c,av);int z=-1;double best=1e9;
  for(int y:goal)if(r.has(y)&&!(k==B&&dk(y)!=dk(x))){double v=r.way(y).size()+2*rnd();if(v<best)best=v,z=y;}
  if(z<0){A[x]=m;return -1;}A[z]=m;if(k==K)KS[c]=z;VI w=r.way(z);cost+=w.size();ins.push_back(string("[\"")+(k==K?"kg":"go")+"\","+to_string(c)+","+kn(k)+","+to_string(x)+","+js(w)+"]");return z;}
 bool push(int c,int x){int y=x+(c==0?8:-8);if(A[y]!=1||T.has(y)||y/8==0||y/8==7)return false;A[x]=1;A[y]=bt(c,P);if(!safeT(A,T,KS)){A[y]=1;A[x]=bt(c,P);return false;}cost++;ins.push_back("[\"pu\","+to_string(c)+","+to_string(x)+","+to_string(y)+"]");return true;}
 string all(){VI v(A,A+64);return js(v);}
 string ways4(Par*pr,int t){string r="{";for(int k=N;k<=Q;k++)r+=(k>N?",":"")+kn(k)+":"+js(pr[k].way(t));return r+"}";}
 template<class F,class G> bool promo(int c,int x,F ok,G score){int y=x+(c==0?8:-8);if(A[y]!=1||T.has(y)){why=1;return false;}A[x]=1;Par pr[6];
  for(int k=N;k<=Q;k++){A[y]=bt(c,k);bool g=safeT(A,T,KS);A[y]=1;if(!g){A[x]=bt(c,P);why=2;return false;}pr[k]=reach(bt(c,k),y,k,c);}
  int z=-1;double best=1e9;bool any=false;for(int t=0;t<64;t++){if(!(pr[N].has(t)&&pr[B].has(t)&&pr[R].has(t)&&pr[Q].has(t)&&ok(t)&&dk(t)==dk(y)))continue;any=true;A[t]=ANY[c];bool g=safeT(A,T,KS);A[t]=1;if(!g)continue;double v=score(t)+rnd();if(v<best)best=v,z=t;}
  if(z<0){A[x]=bt(c,P);why=any?2:3;return false;}A[z]=ANY[c];cost+=8;ins.push_back("[\"pr\","+to_string(c)+","+to_string(x)+","+to_string(y)+","+ways4(pr,z)+","+to_string(z)+","+all()+"]");return true;}
 template<class F,class G> int gwalk(int x,int c,F ok,G score){Par pr[6];A[x]=1;for(int k=N;k<=Q;k++)pr[k]=reach(bt(c,k),x,k,c);int z=-1;double best=1e9;for(int t=0;t<64;t++)if(t!=x&&pr[N].has(t)&&pr[B].has(t)&&pr[R].has(t)&&pr[Q].has(t)&&ok(t)&&dk(t)==dk(x)){double v=score(t)+rnd();if(v<best)best=v,z=t;}
  if(z<0){A[x]=ANY[c];return -1;}A[z]=ANY[c];cost+=8;ins.push_back("[\"gw\","+to_string(c)+","+to_string(x)+","+ways4(pr,z)+","+to_string(z)+","+all()+"]");return z;}
 static string tms(const Tm&T){return to_string(T.a)+","+to_string(T.a1)+","+kn(T.ka)+","+to_string(T.c)+","+to_string(T.c1)+","+kn(T.kc);}
 bool retempo(const SI&av,const Tm*want=nullptr){A[T.a]=bt(0,T.ka);A[T.c]=bt(1,T.kc);vector<array<int,3>> cd[2];VI h;
  for(int c=0;c<2;c++){for(auto&u:known(c)){hops(A,nullptr,u.second,u.first,h);for(int y:h){if(want){int a=c?want->c:want->a,b=c?want->c1:want->a1,k=c?want->kc:want->ka;if(u.first!=a||y!=b||u.second!=k)continue;}else if(av.count(u.first)||av.count(y))continue;if(u.second!=N&&!adj(u.first,y))continue;cd[c].push_back({u.first,y,u.second});}}}
  if(!cd[0].empty()&&!cd[1].empty())for(int n=0;n<200;n++){auto&u=pick(cd[0]);auto&v=pick(cd[1]);if(u[0]==v[0]||u[0]==v[1]||u[1]==v[0]||u[1]==v[1])continue;A[u[0]]=1;A[v[0]]=1;Tm t{u[0],u[1],u[2],v[0],v[1],v[2]};if(safeT(A,t,KS)){if(!(t==T)){T=t;cost++;ins.push_back("[\"tm\","+tms(T)+"]");}return true;}A[u[0]]=bt(0,u[2]);A[v[0]]=bt(1,v[2]);}
  A[T.a]=1;A[T.c]=1;return false;}
 void show(){for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=8*y+x;char ch=A[s]==1?'.':'?';for(int k=P;k<=K;k++){if(A[s]==bt(0,k))ch=KC[k];if(A[s]==bt(1,k))ch=tolower(KC[k]);}if(A[s]==ANY[0])ch='+';if(A[s]==ANY[1])ch='-';if(s==T.a)ch='T';if(s==T.c)ch='t';putchar(ch);}puts("");}puts("");}
};
