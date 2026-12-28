// own king walk among edge pairs (distance >= 4), only own Q, R, N next to the kings, no unknown squares allowed when the king moves
#include "st2.hpp"
static mt19937 rg(12345);
static bool encOwn(int a,int b,S&s){s=S();s.K[0]=a;s.K[1]=b;for(int i=0;i<2;i++)FOR(q,KG[s.K[i]]&~CO)putMan(s,q,i,11);s.U=0;if(!region(s))return false;return room(s,0)&&safeS(s);}
static string why;static map<string,int> W;
// a side has at least 7 Q,R,N; used at most: neighbours of k (5) + 2
static bool stepTry(int a,int b,int c,int t,int nst){S s;if(!encOwn(a,b,s)){why="start";return false;}int k=s.K[c],o=s.K[1-c];if(!(KG[k]>>t&1)||max(abs((t&7)-(o&7)),abs((t>>3)-(o>>3)))<4)return false;bool corner=CO>>t&1;
 vector<int> stored;if(nst){int id[4]={0,1,2,3};shuffle(id,id+4,rg);u64 av=KG[t]|KG[a]|KG[b]|B1(t);for(int i=0;i<4&&(int)stored.size()<nst;i++){int cc=id[i]&1,dk=id[i]>>1;vector<int> z;FOR(q,s.emp()&~av&(dk?DARK:~DARK))z.push_back(q);shuffle(z.begin(),z.end(),rg);for(int q:z){if(!harmless(s,cc,4,q)||!send(s,cc,2,q))continue;S v=s;putMan(v,q,cc,4);if(!region(v)||!safeS(v))continue;v.U=0;if(pop(v.R)<pop(s.R)&&(s.R&~v.R)){S w=s;w.F|=B1(q);/* squares that fell out of R must be cleared */S y=v;y.U=s.R&~v.R;clearU(y);if(y.U)continue;}s=v;stored.push_back(q);break;}}}
 if(corner&&(s.F>>t&1)){why="corner";return false;}if(corner&&!(s.emp()>>t&1)){why="corner";return false;}
 vector<S> st;if(!corner){st=exch(s,c,t,8,0);if(st.empty()){why="knight to t";return false;}}else st={s};
 vector<int> nn;FOR(q,KG[t]&~KG[k]&~B1(k)&~CO)nn.push_back(q);
 why="new neighbours";for(auto&s1:st){sort(nn.begin(),nn.end());do{S v=s1;bool g=true;for(int q:nn)if(!(v.F>>q&1)&&!sendAll(v,c,q,11)){g=false;break;}if(!g)continue;
   if(!corner){if(!absorbFrozen(v,t)){why="knight leaves";continue;}if(!region(v))continue;clearU(v);}
   v.X=NA[t]|B1(t);if(!region(v)||!room(v,0)){why="room without knight squares";continue;}clearU(v);if(v.U){why="unknown squares left";continue;}if(!safeS(v))continue;
   bool kn=false;FOR(q,NA[t]&v.F)if(v.m[q].k[1-c]>>3&1)kn=true;if(kn){why="hostile knight";continue;}
   if(v.F>>t&1)continue;v.K[c]=t;v.X=0;{S z=v;/* R was built without NA[t]; the old knight squares are free */if(!safeS(z)){why="king step";continue;}}if(!region(v)||!safeS(v)){why="region after step";continue;}clearU(v);
   if(!(CO>>k&1)){S y=v;if(!sendAll(y,c,k,11)){y=v;if(!sendAll(y,c,k,8)){why="fill behind";continue;}}v=y;}
   bool g2=true;FOR(q,KG[k]&v.F&~KG[t])if(g2&&!absorbFrozen(v,q))g2=false;if(!g2){why="old neighbours";continue;}if(!region(v))continue;clearU(v);for(int q:stored)if(g2&&!absorbFrozen(v,q))g2=false;if(!g2){why="stored bishop";continue;}if(!region(v))continue;clearU(v);if(v.U||!safeS(v)){why="not clean at the end";continue;}
   S e;if(!encOwn(v.K[0],v.K[1],e)||(v.R&~e.R)||(v.F!=e.F)){why="end state";continue;}return true;}while(next_permutation(nn.begin(),nn.end()));}return false;}
static bool step(int a,int b,int c,int t){if(stepTry(a,b,c,t,0))return true;string w=why;if(w=="start")return false;for(int i=0;i<40;i++)if(stepTry(a,b,c,t,1+i%4))return true;why=w;return false;}
int main(){init();auto edge=[](int s){int x=s&7,y=s>>3;return x==0||x==7||y==0||y==7;};map<array<int,4>,char> memo;map<int,vector<int>> adj;long ns=0,nt=0;
 // verified steps for canonical representatives under the 8 symmetries and exchange of colours
 auto canonStep=[&](int a,int b,int c,int t){array<int,4> best={99,0,0,0};for(int g=0;g<8;g++){int p=symq(a,g),q=symq(b,g),u=symq(t,g);array<int,4> x=c==0?array<int,4>{p,q,0,u}:array<int,4>{q,p,0,u};best=min(best,x);}return best;};
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edge(a)&&edge(b)&&max(abs((a&7)-(b&7)),abs((a>>3)-(b>>3)))>=4)for(int c=0;c<2;c++)FOR(t,KG[c?b:a]){if(!edge(t))continue;auto k=canonStep(a,b,c,t);auto it=memo.find(k);if(it==memo.end()){why="";bool ok=step(k[0],k[1],0,k[3]);it=memo.emplace(k,ok).first;nt++;ns+=ok;if(!ok&&why!="")W[why]++;}if(it->second){int p=a*64+b,q=c?a*64+t:t*64+b;adj[p].push_back(q);adj[q].push_back(p);}}
 printf("canonical steps tried %ld, verified %ld\n",nt,ns);for(auto&w:W)printf("  %s %d\n",w.first.c_str(),w.second);
 set<int> r={0*64+56};vector<int> q={56};for(size_t i=0;i<q.size();i++)for(int n:adj[q[i]])if(r.insert(n).second)q.push_back(n);printf("ordered pairs connected with (a1,a8): %zu\n",r.size());
 ifstream f("../v2/pairs18.txt");int a,b,ok=0,n=0;while(f>>a>>b){n++;int im=0,tot=0;set<int> s;for(int g=0;g<8;g++)for(int w=0;w<2;w++){int x=symq(a,g),y=symq(b,g);if(w)swap(x,y);s.insert(x*64+y);}for(int p:s)tot++,im+=r.count(p);S st;bool o=encOwn(a,b,st);S e;u64 R0=encR(a,b);printf("%s%s images %d of %d, room %d; region of stage 2 inside %d\n",sq(a).c_str(),sq(b).c_str(),im,tot,o,!(R0&~st.R));ok+=im==tot&&o;}
 printf("classes ok %d of %d\n",ok,n);
 // stage 4
 S s;encOwn(0,56,s);auto x=exch(s,0,8,3,0);printf("a1a8 |R| %d men %d; Q or R to a2: %zu\n",pop(s.R),nmax(s),x.size());for(auto&y:x){auto z=exch(y,1,48,3,0);if(z.empty())continue;S v=z[0];v.X=B1(16)|B1(40);bool g=region(v);clearU(v);u64 w1=0,w2=0;for(int y2=0;y2<4;y2++)for(int x2=5;x2<8;x2++)w1|=B1(y2*8+x2),w2|=B1((y2+4)*8+x2);bool in1=false;for(int i:v.w)in1|=WI[i]==w1;printf("a7 too; without a3, a6: region %d |R| %d room %d unknown %d safe %d window f1h4 in R %d\n%s",g,pop(v.R),room(v,0),pop(v.U),safeS(v),in1,pic(v).c_str());break;}
}
