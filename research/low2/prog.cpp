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
// ---- the game: positions with rights and en passant
struct Pos{int b[64];int t;bool cr;int ep;}; // b: 0 or k+8*c ; only quiet moves, pawn captures; cr: any right left (checked at the end by king moves)
M msk(int v){return v?bt(v>>3,v&7):1;}
bool legalPos(const Pos&p,int mover){M A[64];int k=-1;for(int s=0;s<64;s++){A[s]=msk(p.b[s]);if(p.b[s]==K+8*mover)k=s;}return calm(A,mover,k);}
struct Start{vector<array<int,3>> caps;vector<array<int,2>> L;int n1,t1;M A[64];Tm T;int KS[2];};
Start start(int nw){Start r;int nb=28-nw,wc=16-nb;vector<int> cols;for(int i=0;i<4;i++)cols.push_back(i<wc?0:1);shuf(cols);
 for(int i=0;i<4;i++){int a=2*i,f=2*i+1;if(rng()&1)swap(a,f);r.caps.push_back({cols[i],a,f});}shuf(r.caps);
 VI fl[2];for(auto&c:r.caps){fl[c[0]].push_back(c[2]);fl[c[0]].push_back(c[2]);fl[1-c[0]].push_back(c[1]);}
 for(int c=0;c<2;c++){int d=0;for(int f:fl[c])d+=dk((c==0?56:0)+f);if(min(d,(int)fl[c].size()-d)<2)FAIL;}
 Pos p;memset(p.b,0,sizeof p.b);int h[8]={R,N,B,Q,K,B,N,R};for(int x=0;x<8;x++){p.b[x]=h[x];p.b[56+x]=h[x]+8;p.b[8+x]=P;p.b[48+x]=P+8;}p.t=0;
 auto play=[&](int x,int y){Pos q=p;q.b[y]=q.b[x];q.b[x]=0;q.t^=1;if((p.b[x]>>3)!=p.t||!legalPos(q,p.t))FAIL;p=q;r.L.push_back({x,y});};
 auto free1=[&](int s){return p.b[s]==0;};
 auto filler=[&](){vector<array<int,2>> o;for(int x=0;x<64;x++)if(p.b[x]==N+8*p.t)for(int y:NBR[x])if(free1(y)){Pos q=p;q.b[y]=q.b[x];q.b[x]=0;if(legalPos(q,p.t))o.push_back({x,y});}if(o.empty())FAIL;auto m=pick(o);play(m[0],m[1]);};
 for(auto&c:r.caps){int co=c[0],o=1-co,a=c[1],f=c[2];auto s2=[&](int q,int x){return q==0?8+x:48+x;};auto s4=[&](int q,int x){return q==0?24+x:32+x;};
  int mv[3][3]={{co,s2(co,a),s4(co,a)},{o,s2(o,f),s4(o,f)},{co,s4(co,a),s4(o,f)}};
  for(int i=0;i<3;i++){auto*m=mv[i];if(p.t!=m[0])filler();if(i<2){if(!free1(m[2])||!free1((m[1]+m[2])/2))FAIL;}else if(p.b[m[2]]!=P+8*o)FAIL;play(m[1],m[2]);}}
 bool kd[2]={false,false};for(int n=0;n<14&&!(kd[0]&&kd[1]);n++){int c=p.t;if(!kd[c]){vector<array<int,2>> o;for(int x=0;x<64;x++)if(p.b[x]==K+8*c)for(int y:KBR[x])if(free1(y)){Pos q=p;q.b[y]=q.b[x];q.b[x]=0;if(legalPos(q,c))o.push_back({x,y});}if(!o.empty()){auto m=pick(o);play(m[0],m[1]);kd[c]=true;continue;}}filler();}
 if(!kd[0]||!kd[1])FAIL;
 M A[64];for(int s=0;s<64;s++){A[s]=msk(p.b[s]);if(p.b[s]==K)r.KS[0]=s;if(p.b[s]==K+8)r.KS[1]=s;}
 vector<array<int,3>> cd[2];VI hh;for(int c=0;c<2;c++){for(int x=0;x<64;x++)for(int k=N;k<=Q;k++)if(A[x]==bt(c,k)){hops(A,nullptr,k,x,hh);for(int y:hh)if(k==N||adj(x,y))cd[c].push_back({x,y,k});}shuf(cd[c]);}
 int tries=0;for(auto&u:cd[0])for(auto&v:cd[1]){if(u[0]==v[0]||u[0]==v[1]||u[1]==v[0]||u[1]==v[1])continue;if(++tries>400)FAIL;memcpy(r.A,A,sizeof A);r.A[u[0]]=1;r.A[v[0]]=1;Tm T{u[0],u[1],u[2],v[0],v[1],v[2]};if(!safeT(r.A,T,r.KS))continue;
  int side=p.t;auto&w=side==0?v:u;for(int s=0;s<64;s++){int q=p.b[s];if(!q||(q>>3)!=side)continue;int k=q&7;if(k!=Q&&k!=K&&k!=R)continue;if(T.has(s))continue;M b[64];memcpy(b,r.A,sizeof b);M m=b[s];b[s]=1;
   auto okk=[&](int z){b[z]=m;int ks[2]={r.KS[0],r.KS[1]};if(k==K)ks[side]=z;bool g=safeT(b,T,ks);b[z]=1;return g;};VI h1,h2,h3;hops(b,&T,k,s,h1);for(int y:h1){if(!okk(y))continue;hops(b,&T,k,y,h2);for(int z:h2){if(z==s||!okk(z))continue;hops(b,&T,k,z,h3);if(!count(h3.begin(),h3.end(),s))continue;
     r.n1=r.L.size();r.t1=p.t;r.T=T;play(s,y);play(w[0],w[1]);play(y,z);play(w[1],w[0]);play(z,s);return r;}}}}
 FAIL;}
struct Sol{S s;string out;};
int CC=6;
SI ran(){SI r;for(int i=0;i<64;i++)r.insert(i);return r;}
S solve(char fr,int nw,string&out){Start st;bool okst=false;for(int i=0;i<2000&&!okst;i++){try{st=start(nw);okst=true;}catch(Fail&){}}if(!okst)FAIL;
 S s;memcpy(s.A,st.A,sizeof s.A);s.T=st.T;s.KS[0]=st.KS[0];s.KS[1]=st.KS[1];s.frame(fr);
 SI near{s.wk,s.w1,s.w2,s.wd,s.bk,s.b1,s.b2,s.bd},retr{s.w1_,s.w2_,s.b1_,s.b2_},nr=near;nr.insert(retr.begin(),retr.end());int budget=500;
 auto ahead=[&](int c,int x){VI r;int d=c==0?8:-8;for(int y=x+d;y>=0&&y<64;y+=d)r.push_back(y);return r;};
 auto ways=[&](){SI w;for(int c=0;c<2;c++)for(int x:s.pawns(c))for(int y:ahead(c,x))w.insert(y);return w;};
 auto un=[&](SI a,const SI&b){a.insert(b.begin(),b.end());return a;};
 auto comp=[&](const SI&a){SI r;for(int i=0;i<64;i++)if(!a.count(i))r.insert(i);return r;};
 auto kick=[&](int x,const SI&av){M m=s.A[x];for(int c=0;c<2;c++){if(m==ANY[c]){SI w=ways(),e=un(nr,av);return s.gwalk(x,c,[&](int t){return !e.count(t)&&(ANY[c]&~s.A0[t])==0;},[&](int t){return w.count(t)?3.0:0.0;})>=0;}
   for(int k=N;k<=K;k++)if(m==bt(c,k)){SI g=comp(av);if(k!=K){g.erase(s.wk);g.erase(s.bk);}return s.move(x,k,g)>=0;}}return false;};
 auto perturb=[&](const SI&lock){if(--budget<0)FAIL;int c=ri(2);if(rnd()<.25){VI l;for(int x:s.pawns(c))if(!lock.count(x))l.push_back(x);if(!l.empty())s.push(c,pick(l));return;}
  vector<pair<int,int>> l;for(auto&u:s.known(c))if(!lock.count(u.first))l.push_back(u);if(!lock.count(s.KS[c])){l.push_back({s.KS[c],K});l.push_back({s.KS[c],K});}if(l.empty())return;auto u=pick(l);M m=s.A[u.first];s.A[u.first]=1;Par r=s.reach(m,u.first,u.second,c);s.A[u.first]=m;VI z;for(int y=0;y<64;y++)if(r.has(y)&&y!=u.first&&!lock.count(y)&&!(u.second==B&&dk(y)!=dk(u.first)))z.push_back(y);if(!z.empty())s.move(u.first,u.second,SI{pick(z)});};
 auto freeq=[&](VI sq,const SI&lock){SI q(sq.begin(),sq.end());for(int n=0;n<12;n++){bool t=false;for(int x:sq)if(s.T.has(x))t=true;if(t){if(!s.retempo(un(q,lock)))perturb(lock);continue;}VI b;for(int x:sq)if(s.A[x]!=1)b.push_back(x);if(b.empty())return true;if(!kick(pick(b),un(q,lock)))perturb(lock);}return false;};
 SI lowc;{for(int q:S::cells(pick(s.wins)))lowc.insert(q);}
 auto drive=[&](int c,int x,const SI*stop,const SI&lock){for(int n=0;n<60;n++){if(stop&&!stop->count(x))return;int y=x+(c==0?8:-8);if(s.A[y]!=1||s.T.has(y)){if(s.A[y]==bt(0,P)||s.A[y]==bt(1,P))FAIL;freeq({y},lock);continue;}
   if(y/8==0||y/8==7){SI w=ways();if(s.promo(c,x,[&](int t){return !nr.count(t)&&(ANY[c]&~s.A0[t])==0;},[&](int t){return (lowc.count(t)?2.0:0.0)+(w.count(t)?3.0:0.0);}))return;
     if(--budget<0)FAIL;SI f;for(int q:ahead(c,x))f.insert(q);bool tl=false;for(int q:lock)if(s.T.has(q))tl=true;
     if(!tl&&rnd()<.25)s.retempo(un(f,lock));
     if(s.why==2&&!lock.count(s.KS[1-c])&&rnd()<.8){int k=s.KS[1-c];M m=s.A[k];s.A[k]=1;Par r=s.reach(m,k,K,1-c);s.A[k]=m;VI z;for(int u=0;u<64;u++)if(r.has(u)&&u!=k)z.push_back(u);if(!z.empty()){s.move(k,K,SI{pick(z)});continue;}}
     if(s.why==3&&rnd()<.8){SI e(NBR[y].begin(),NBR[y].end());e.insert(KBR[y].begin(),KBR[y].end());VI ex;bool tt=false;for(int u:e){if(s.T.has(u))tt=true;if(s.A[u]!=1&&u!=x&&!lock.count(u))ex.push_back(u);}if(tt&&!tl&&rnd()<.5){s.retempo(un(un(f,lock),e));continue;}if(!ex.empty()){int u=pick(ex);if(s.A[u]==bt(0,P))s.push(0,u);else if(s.A[u]==bt(1,P))s.push(1,u);else{e.insert(y);kick(u,e);}continue;}}
     perturb(lock);}
   else if(s.push(c,x))x=y;else perturb(lock);}FAIL;};
 auto blocked=[&](int c,int x,int lim){VI a=ahead(c,x);for(int i=0;i<(int)a.size()&&i<lim;i++)if(s.A[a[i]]==bt(c,P))return true;return false;};
 for(int g=0;g<40;g++){vector<pair<int,int>> l;for(int c=0;c<2;c++)for(int x:s.pawns(c))if(near.count(ahead(c,x).back())&&!blocked(c,x,9))l.push_back({c,x});if(l.empty())break;auto u=pick(l);drive(u.first,u.second,nullptr,{});}
 for(int g=0;;g++){if(g>40)FAIL;vector<pair<int,int>> l,l2;for(int c=0;c<2;c++)for(int x:s.pawns(c))if(nr.count(x)){l2.push_back({c,x});if(!blocked(c,x,3))l.push_back({c,x});}if(l2.empty())break;if(l.empty())l=l2;auto u=pick(l);drive(u.first,u.second,&nr,{});}
 SI lock;int o0=ri(2);int fin[2][2];
 for(int oi=0;oi<2;oi++){int c=oi^o0;int k=c?s.bk:s.wk,e1=c?s.b1:s.w1,r1=c?s.b1_:s.w1_,e2=c?s.b2:s.w2,r2=c?s.b2_:s.w2_,d=c?s.bd:s.wd;int g;SI av=near;for(int q:{k,e1,e2,d})av.erase(q);
  for(g=0;g<80;g++){if(s.KS[c]==k)break;if(s.A[k]!=1||s.T.has(k)){freeq({k},lock);continue;}if(s.move(s.KS[c],K,SI{k},av)<0)perturb(lock);}if(s.KS[c]!=k)FAIL;lock.insert(k);
  if(rng()&1){swap(e1,e2);swap(r1,r2);}int wq[3]={e1,d,e2};for(int i=0;i<3;i++){int q=wq[i];int kd=i==0?R:0;bool done=false;for(g=0;g<60&&!done;g++){if(s.A[q]!=1||s.T.has(q)){if(!s.T.has(q))for(int kk=N;kk<=Q;kk++)if(s.A[q]==bt(c,kk)&&(!kd||kk==kd)&&!(bt(c,kk)&~s.A0[q]))done=true;if(!done)freeq({q},lock);continue;}
     bool t=false;for(int z:nr)if(s.T.has(z))t=true;if(t)s.retempo(un(nr,lock));vector<pair<int,int>> l;for(auto&u:s.known(c))if(!lock.count(u.first)&&(!kd||u.second==kd)&&!(bt(c,u.second)&~s.A0[q]))l.push_back(u);shuf(l);bool mv=false;for(auto&u:l)if(s.move(u.first,u.second,SI{q})>=0){mv=true;break;}if(!mv)perturb(lock);}
   if(!done){bool ok=false;for(int kk=N;kk<=Q;kk++)if(s.A[q]==bt(c,kk)&&(!kd||kk==kd)&&!s.T.has(q))ok=true;if(!ok)FAIL;}lock.insert(q);}
  fin[c][0]=e1;fin[c][1]=r1;}
 Tm W{fin[0][0],fin[0][1],R,fin[1][0],fin[1][1],R};int g;for(g=0;g<80;g++){VI b;for(int x:{W.a1,W.c1})if(s.A[x]!=1||s.T.has(x))b.push_back(x);if(!b.empty()){freeq(b,lock);continue;}if(s.retempo({},&W))break;perturb(lock);}if(!(s.T==W))FAIL;lock.insert(W.a1);lock.insert(W.c1);
 for(g=0;g<40;g++){vector<pair<int,int>> l;for(int c=0;c<2;c++)for(int x:s.pawns(c))if(!blocked(c,x,9))l.push_back({c,x});if(l.empty())break;auto u=pick(l);drive(u.first,u.second,nullptr,lock);}
 for(g=0;;g++){if(g>100)FAIL;bool bad=false;for(int c=0;c<2&&!bad;c++)for(auto&u:s.known(c))if(bt(c,u.second)&~s.A0[u.first]){bad=true;SI z;for(int t=0;t<64;t++)if((s.A0[t]&bt(c,u.second))&&!near.count(t))z.insert(t);if(s.move(u.first,u.second,z)<0)perturb(lock);break;}if(bad)continue;
  int bn=99,bo=0;for(int o:s.wins){int n=0;bool t=false;for(int q:S::cells(o)){n+=s.A[q]!=1;t|=s.T.has(q);}if(!t&&n<bn)bn=n,bo=o;}if(bn<=CC)break;VI cv=S::cells(bo);SI cs(cv.begin(),cv.end());vector<array<int,3>> l;for(int c=0;c<2;c++)for(auto&u:s.known(c))if(cs.count(u.first))l.push_back({u.first,u.second,c});if(l.empty())FAIL;auto u=pick(l);SI z;for(int t=0;t<64;t++)if((s.A0[t]&bt(u[2],u[1]))&&!near.count(t)&&!cs.count(t))z.insert(t);if(s.move(u[0],u[1],z)<0)perturb(lock);}
 if(!(s.T==W))FAIL;
 for(int x=0;x<64;x++)if((s.A[x]&~s.A0[x])&&!s.T.has(x))FAIL;
 string o="{\"frame\":\""+string(1,fr)+"\",\"nw\":"+to_string(nw)+",\"game\":[";for(size_t i=0;i<st.L.size();i++)o+=(i?",":"")+js({st.L[i][0],st.L[i][1]});
 o+="],\"n1\":"+to_string(st.n1)+",\"t1\":"+to_string(st.t1)+",\"A0\":"+js(VI(st.A,st.A+64))+",\"T0\":["+S::tms(st.T)+"],\"K0\":"+js({st.KS[0],st.KS[1]})+",\"ins\":[";for(size_t i=0;i<s.ins.size();i++)o+=(i?",":"")+s.ins[i];o+="],\"A9\":"+s.all()+",\"T9\":["+S::tms(s.T)+"]}";out=o;return s;}
int main(int ac,char**av){init();char fr=av[1][0];int nw=atoi(av[2]);double lim=atof(av[3]);CC=atoi(av[4]);long sd0=ac>6?atol(av[6]):1;map<int,int> why;int tr=0,ok=0,best=1<<30;int nin=0;S bs;string bo;clock_t t0=clock();
 while(double(clock()-t0)/CLOCKS_PER_SEC<lim){rng.seed(sd0*1000003ULL+fr*131+nw*17+tr);tr++;string o;try{S s=solve(fr,nw,o);ok++;if(s.cost<best){best=s.cost;bs=s;bo=o;nin=s.ins.size();}}catch(Fail&f){why[f.l]++;}}
 printf("%c %d tries %d found %d best cost %d instructions %d fails",fr,nw,tr,ok,ok?best:0,nin);for(auto&u:why)printf(" %d:%d",u.first,u.second);puts("");if(ok){ofstream(av[5])<<bo;bs.show();}}
