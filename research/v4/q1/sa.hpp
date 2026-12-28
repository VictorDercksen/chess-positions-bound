#pragma once
// stage A for a skeleton: geometry, free region, peeling, closing
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;static inline int pc(u64 x){return __builtin_popcountll(x);}static inline int lz(u64 x){return __builtin_ctzll(x);}
static const int dx8[8]={1,0,-1,0,1,-1,-1,1},dy8[8]={0,1,0,-1,1,1,-1,-1};static const int KNw[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};static const u64 DK=0xAA55AA55AA55AA55ull;
static u64 KNA[64],KA[64],WM[200];static int nWM;static u64 LKL[200],LKH[200];static vector<int> LK[200];static int RAYS[64][8][8],RL_[64][8];
static void ini(){for(int s=0;s<64;s++){KNA[s]=KA[s]=0;for(auto&k:KNw){int x=s%8+k[0],y=s/8+k[1];if(x>=0&&y>=0&&x<8&&y<8)KNA[s]|=1ull<<(y*8+x);}for(int d=0;d<8;d++){int x=s%8+dx8[d],y=s/8+dy8[d];if(x>=0&&y>=0&&x<8&&y<8)KA[s]|=1ull<<(y*8+x);int n=0;while(x>=0&&y>=0&&x<8&&y<8){RAYS[s][d][n++]=y*8+x;x+=dx8[d];y+=dy8[d];}RL_[s][d]=n;}}
 for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){u64 m=0;for(int i=0;i<W;i++)for(int j=0;j<H;j++)m|=1ull<<((y+j)*8+x+i);WM[nWM++]=m;}}for(int i=0;i<nWM;i++)for(int j=0;j<nWM;j++)if(i!=j&&pc(WM[i]&WM[j])>=9)LK[i].push_back(j);}
// kinds 0 Q 1 R 2 B 3 N
static inline u64 slide(int k,int s,u64 pass){if(k==3)return KNA[s];u64 d=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL_[s][e];i++){u64 b=1ull<<RAYS[s][e][i];if(!(b&pass))break;d|=b;}return d;}
// all squares z (occupied or not) from which a man of kind k reaches `from` by moves with stops in `stop`, passing `pass`; = squares hit from the closure
static u64 back(int k,u64 from,u64 pass,u64 stop){// closure of stop squares connected with from, then all squares attacked from it
  u64 seen=from,fr=from,hit=0;while(fr){int s=lz(fr);fr&=fr-1;u64 a;if(k==3)a=KNA[s];else{a=0;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int i=0;i<RL_[s][e];i++){u64 b=1ull<<RAYS[s][e][i];a|=b;if(!(b&pass))break;}}hit|=a;u64 n=a&stop&~seen;seen|=n;fr|=n;}return hit|seen;}
static u64 flood(int k,u64 from,u64 pass,u64 stop){u64 seen=from,fr=from;while(fr){int s=lz(fr);fr&=fr-1;u64 d=slide(k,s,pass)&stop&~seen;seen|=d;fr|=d;}return seen;}
struct Reg{u64 R;vector<int> w;};
static void regions(u64 M,vector<Reg>&out){out.clear();static bool f[200],v[200];for(int i=0;i<nWM;i++)f[i]=!(WM[i]&~M),v[i]=false;for(int i=0;i<nWM;i++)if(f[i]&&!v[i]){Reg r;r.R=0;vector<int> S={i};v[i]=true;while(!S.empty()){int w=S.back();S.pop_back();r.w.push_back(w);r.R|=WM[w];for(int j:LK[w])if(f[j]&&!v[j])v[j]=true,S.push_back(j);}out.push_back(r);}}
// how many end windows with a full strip of 3 own squares can be cut off one after the other (at most tm), rest linked
static int cuts(const Reg&r,int tm){vector<int> w=r.w;int t=0;while(t<tm&&w.size()>1){bool f=false;for(size_t i=0;i<w.size()&&!f;i++){u64 o=0;for(size_t j=0;j<w.size();j++)if(j!=i)o|=WM[w[j]];if(pc(WM[w[i]]&~o)!=3)continue;vector<int> z=w;z.erase(z.begin()+i);// linked?
      vector<char> v(z.size(),0);vector<int> S={0};v[0]=1;size_t c=1;while(!S.empty()){int a=S.back();S.pop_back();for(size_t j=0;j<z.size();j++)if(!v[j]&&pc(WM[z[a]]&WM[z[j]])>=9){v[j]=1;c++;S.push_back(j);}}if(c<z.size())continue;w=z;f=true;}if(!f)break;t++;}return t;}
struct SA{bool ok;u64 R,E;int need[2];u64 Cn;int rounds;};
// d[i][r]: distance of the first man on ray r of king i, 0 = none
struct Ctx{int K[2];u64 G,OP,op1[2][2],R,NS,oo,od;struct Ry{int i,s,o,r;}q[16];int nq;};
static void mkctx(Ctx&c,const int*K,const int d[2][8],u64 G,u64 OP,const u64 op1[2][2],u64 R,int need[2]){c.K[0]=K[0];c.K[1]=K[1];c.G=G;c.OP=OP;memcpy(c.op1,op1,sizeof c.op1);c.R=R;c.NS=KNA[K[0]]|KNA[K[1]];c.oo=op1[0][0]|op1[1][0];c.od=op1[0][1]|op1[1][1];c.nq=0;need[0]=need[1]=0;for(int i=0;i<2;i++)for(int r=0;r<8;r++){int L=RL_[K[i]][r];if(L<3)continue;if(d[i][r]?d[i][r]>=3:true){c.q[c.nq++]={i,RAYS[K[i]][r][0],RAYS[K[i]][r][1],r};need[i]++;}}}
// every long line can be closed by an own queen or rook (unknown which) that afterwards has a shuttle square outside R
static bool closable(const Ctx&c,u64 E,u64&Cn){u64 pass=E|c.OP;Cn=0;bool left[16];for(int z=0;z<c.nq;z++)left[z]=true;int nl=c.nq;bool pr=true;while(nl&&pr){pr=false;for(int z=0;z<c.nq;z++)if(left[z]){int i=c.q[z].i;u64 oa=c.op1[i][0]|c.op1[i][1],tg=1ull<<c.q[z].s|1ull<<c.q[z].o,com=tg&pass;u64 sR=(E|oa)&~c.op1[1-i][0]&pass,sQ=sR&~c.op1[1-i][1];com&=flood(1,c.R,pass,sR);if(com)com&=flood(0,c.R,pass,sQ);if(!com)continue;u64 pick=0;for(u64 t=com;t;t&=t-1){int x=lz(t);if((slide(1,x,pass)&sR&~c.R)&&(slide(0,x,pass)&sQ&~c.R)){pick=1ull<<x;break;}}if(!pick)continue;pass&=~pick;Cn|=pick;left[z]=false;nl--;pr=true;}}return nl==0;}
// a man of colour co may not stop where he attacks the king of the other colour
static u64 peelround(const Ctx&c,u64 E,u64 todo){u64 all=todo;for(int co=0;co<2;co++)for(int k=0;k<4&&all;k++){u64 st=k==3?(E|c.OP)&~KNA[c.K[1-co]]:(E|c.OP)&~(k<2?c.op1[1-co][0]:0)&~(k==0||k==2?c.op1[1-co][1]:0);all&=back(k,c.R,E|c.OP,st&~c.R);}return all;}
static bool peelsTo(const Ctx&c,u64 S){u64 E=c.R,t=S&~E;while(t){u64 a=peelround(c,E,t);if(!a)return false;E|=a;t&=~a;}return true;}
static bool stageA(const int*K,const int d[2][8],u64&G,u64&OP,u64 op1[2][2],const Reg&rg,SA&o,int maxr,bool prune=true){Ctx c;mkctx(c,K,d,G,OP,op1,rg.R,o.need);u64 E=c.R,todo=~(1ull<<K[0]|1ull<<K[1]|G|OP|c.R);for(int rd=0;;rd++){u64 Cn;if(closable(c,E,Cn)){o.ok=true;o.R=c.R;o.rounds=rd;if(prune)for(u64 q=E&~c.R;q;){int z=63-__builtin_clzll(q);q&=~(1ull<<z);u64 T=E&~(1ull<<z),C2;if(closable(c,T,C2)&&peelsTo(c,T)){E=T;Cn=C2;}}o.E=E;o.Cn=Cn;return true;}if(rd>=maxr)return false;u64 a=peelround(c,E,todo);if(!a)return false;E|=a;todo&=~a;}}
