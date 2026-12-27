// referee's engine: controlled states on the 8x8 board. squares a1=0..h8=63. kinds 0 Q 1 R 2 B 3 N
#pragma once
#include <bits/stdc++.h>
using namespace std;typedef uint64_t u64;typedef unsigned char u8;
#define B1(s) (1ull<<(s))
static inline int pop(u64 x){return __builtin_popcountll(x);} static inline int low(u64 x){return __builtin_ctzll(x);}
#define FOR(s,x) for(u64 _b##s=(x),s;_b##s&&(s=low(_b##s),true);_b##s&=_b##s-1)
static u64 NA[64],KG[64];static int RY[64][8][8],RN[64][8];static const u64 CO=0x8100000000000081ull,DARK=0xAA55AA55AA55AA55ull;
static vector<u64> WI;static vector<vector<int>> WL;
static void init(){int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1};for(int s=0;s<64;s++){int x=s&7,y=s>>3;NA[s]=KG[s]=0;for(int t=0;t<64;t++){int a=abs((t&7)-x),b=abs((t>>3)-y);if(a*b==2)NA[s]|=B1(t);if(max(a,b)==1)KG[s]|=B1(t);}for(int d=0;d<8;d++){int n=0,a=x+dx[d],b=y+dy[d];while(a>=0&&a<8&&b>=0&&b<8){RY[s][d][n++]=b*8+a;a+=dx[d];b+=dy[d];}RN[s][d]=n;}}
 // same order as "horizontal 4x3 first, row by row" (the text does not fix the order)
 for(int o=0;o<2;o++){int w=o?3:4,h=o?4:3;for(int y=0;y+h<=8;y++)for(int x=0;x+w<=8;x++){u64 m=0;for(int i=0;i<w;i++)for(int j=0;j<h;j++)m|=B1((y+j)*8+x+i);WI.push_back(m);}}WL.resize(WI.size());for(size_t i=0;i<WI.size();i++)for(size_t j=0;j<WI.size();j++)if(i!=j&&pop(WI[i]&WI[j])==9)WL[i].push_back(j);}
// a man on a frozen square: possible kinds if white, if black
struct Man{u8 k[2];};
struct S{int K[2];u64 F=0,U=0,R=0,X=0;/* X: squares kept out of the region */u64 Hn=0;/* unknown squares, man there known to be harmless for the king next to it */Man m[64];vector<int> w;
 u64 kings()const{return B1(K[0])|B1(K[1]);}u64 emp()const{return ~(F|U|R|kings());}};
static inline bool lineAtt(int d,int kind){return d<4?(kind==0||kind==1):(kind==0||kind==2);}
static u64 visible(const S&s){u64 v=0;for(int i=0;i<2;i++)for(int d=0;d<8;d++)for(int j=0;j<RN[s.K[i]][d];j++){int q=RY[s.K[i]][d][j];if((s.F|s.kings())>>q&1)break;v|=B1(q);}return v;}
static bool safeS(const S&s){for(int i=0;i<2;i++){for(int d=0;d<8;d++)for(int j=0;j<RN[s.K[i]][d];j++){int q=RY[s.K[i]][d][j];if(s.kings()>>q&1)break;if(s.F>>q&1){for(int k=0;k<4;k++)if((s.m[q].k[1-i]>>k&1)&&lineAtt(d,k))return false;break;}if(s.U>>q&1){if(s.Hn>>q&1)break;return false;}if(s.R>>q&1)return false;}
  FOR(q,NA[s.K[i]]&s.F)if(s.m[q].k[1-i]>>3&1)return false;if(NA[s.K[i]]&s.R)return false;}if(KG[s.K[0]]>>s.K[1]&1)return false;return true;}
// linked regions of free windows; pick: old==0 -> largest (first), else largest that shares a window with old
static bool region(S&s){u64 bad=s.F|s.kings()|visible(s)|NA[s.K[0]]|NA[s.K[1]]|s.X;int n=WI.size();vector<char> fr(n),seen(n,0);for(int i=0;i<n;i++)fr[i]=!(WI[i]&bad);u64 best=0;vector<int> bw;u64 old=s.R;for(int i=0;i<n;i++)if(fr[i]&&!seen[i]){vector<int> c,q={i};seen[i]=1;u64 r=0;bool sh=!old;while(!q.empty()){int e=q.back();q.pop_back();c.push_back(e);r|=WI[e];if(old&&!(WI[e]&~old))sh=true;for(int j:WL[e])if(fr[j]&&!seen[j]){seen[j]=1;q.push_back(j);}}if(sh&&pop(r)>pop(best)){best=r;bw=c;}}
 if(!best)return false;s.U=(s.U|(old&~best))&~best;s.R=best;s.w=bw;return true;}
static inline int nmax(const S&s){return 26-pop(s.F);}static inline bool room(const S&s,int extra){return nmax(s)+extra<=pop(s.R)-8;}
// squares from which a man (colour c, kind k) would attack the hostile king
static u64 hit(const S&s,int c,int k){int kq=s.K[1-c];if(k==3)return NA[kq];u64 a=0;for(int d=0;d<8;d++)if(lineAtt(d,k))for(int j=0;j<RN[kq][d];j++){int q=RY[kq][d][j];if((s.F|B1(s.K[c]))>>q&1){break;}a|=B1(q);}return a;}
// moves of a man standing on z over empty squares; result: set of squares where it can stop (empty squares) and first region squares met
static void oneMove(const S&s,int k,int z,u64 E,u64&stop,u64&reg){stop=reg=0;if(k==3){stop=NA[z]&E;reg=NA[z]&s.R;return;}for(int d=0;d<8;d++)if(lineAtt(d,k))for(int j=0;j<RN[z][d];j++){int q=RY[z][d][j];if(s.R>>q&1){reg|=B1(q);break;}if(!(E>>q&1))break;stop|=B1(q);}}
// can the man (c,k) that starts on z (z itself counted as empty after it left) get into the region
static bool enters(const S&s,int z,int c,int k){u64 E=s.emp()&~B1(z),bad=hit(s,c,k),seen=B1(z),fr=B1(z);while(fr){int q=low(fr);fr&=fr-1;u64 st,rg;oneMove(s,k,q,E,st,rg);if(rg)return true;st&=~bad&~seen;seen|=st;fr|=st;}return false;}
// squares outside R that a man (c,k) reaches from R (reversed moves are the same)
static u64 reachOut(const S&s,int c,int k){u64 E=s.emp(),bad=hit(s,c,k),seen=0,fr=0;FOR(r,s.R){if(k==3){fr|=NA[r]&E;continue;}for(int d=0;d<8;d++)if(lineAtt(d,k))for(int j=0;j<RN[r][d];j++){int q=RY[r][d][j];if(!(E>>q&1))break;fr|=B1(q);}}fr&=~bad;seen=fr;while(fr){int q=low(fr);fr&=fr-1;u64 st,rg;oneMove(s,k,q,E,st,rg);st&=~bad&~seen;seen|=st;fr|=st;}return seen;}
static bool sendSimple(const S&s,int c,int k,int t){if(!(reachOut(s,c,k)>>t&1))return false;u64 st,rg;oneMove(s,k,t,s.emp(),st,rg);return (st&~hit(s,c,k))!=0;}
static u64 clearU(S&s){// take the men of unknown squares into R as long as possible (any colour, any kind)
 u64 got=0;if(!room(s,0))return 0;/* nmax counts them already */for(bool ch=true;ch;){ch=false;FOR(z,s.U){bool ok=true;for(int c=0;c<2&&ok;c++)for(int k=0;k<4&&ok;k++)ok=enters(s,z,c,k);if(ok){s.U&=~B1(z);got|=B1(z);ch=true;}}}return got;}
static int usedP=0;static int REV=0;
static bool send(const S&s,int c,int k,int t,bool give=true){if(sendSimple(s,c,k,t))return true;if(!give)return false;// give up one region square p next on a line from t (it is emptied first)
 u64 st,rg;S n=s;n.R=0;{u64 E=(s.emp()|s.R);u64 dummy;S z=s;z.R=0;oneMove(z,k,t,E,st,dummy);}FOR(p,st&s.R&~hit(s,c,k)){S v=s;v.X|=B1(p);if(!region(v)||!room(v,0))continue;clearU(v);if(v.U>>p&1||!safeS(v))continue;if(sendSimple(v,c,k,t)){usedP++;return true;}}(void)rg;return false;}
static void putMan(S&s,int t,int c,int kinds){s.F|=B1(t);s.U&=~B1(t);s.m[t].k[c]=kinds;s.m[t].k[1-c]=0;}
static bool harmless(const S&s,int c,int kinds,int t){for(int k=0;k<4;k++)if(kinds>>k&1){S v=s;if(hit(v,c,k)>>t&1)return false;}return true;}
static int adjKinds(int z,int kq){int dx=abs((z&7)-(kq&7)),dy=abs((z>>3)-(kq>>3));if(!dx||!dy)return 12;if(dx==dy)return 10;return 15;}// hostile man on a line of kq that does not attack it: N,B / N,R
static bool absorbFrozen(S&s,int z){if(!room(s,1))return false;S t=s;t.F&=~B1(z);if(!safeS(t))return false;for(int c=0;c<2;c++)for(int k=0;k<4;k++)if(s.m[z].k[c]>>k&1)if(!enters(t,z,c,k))return false;s=t;return true;}
static string sq(int s){return string(1,'a'+(s&7))+char('1'+(s>>3));}
static string pic(const S&s){string r;for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int q=y*8+x;r+=q==s.K[0]?'K':q==s.K[1]?'k':s.F>>q&1?(s.m[q].k[0]&&s.m[q].k[1]?'?':s.m[q].k[0]?'w':'b'):s.U>>q&1?'u':s.R>>q&1?'.':'_';}r+='\n';}return r;}
// stage 1 (points 3 to 5 of the definition). nb[q]: bit i: first man of king i
struct Res{int code;int m[2],h[2],o[2];u64 Z,R;vector<int> w;string why;int gave;};
static u64 encR(int a,int b,S*out=0){S s;s.K[0]=a;s.K[1]=b;for(int i=0;i<2;i++)FOR(q,KG[s.K[i]]&~CO){s.F|=B1(q);s.m[q].k[i]=15;s.m[q].k[1-i]=adjKinds(q,s.K[i]);}if(!region(s))return 0;s.U=~(s.F|s.R|s.kings());s.Hn=(KG[a]|KG[b])&CO;if(out)*out=s;return s.R;}
static Res stage1(int a,int b,u64 G,const u8*nb,bool give=true){Res r;r.code=0;r.gave=0;for(int i=0;i<2;i++)r.m[i]=r.h[i]=r.o[i]=0;S s;s.K[0]=a;s.K[1]=b;s.F=G;FOR(q,G){for(int c=0;c<2;c++){int k=15;if(nb[q]>>(1-c)&1)k&=adjKinds(q,s.K[1-c]);if(NA[s.K[1-c]]>>q&1)k&=7;s.m[q].k[c]=k;}}
 u64 vis=visible(s);if(!region(s)){r.code=1;return r;}s.U=~(s.F|s.R|vis|s.kings());if(!safeS(s)){r.code=2;return r;}r.R=s.R;r.w=s.w;if(!room(s,0)){r.code=3;return r;}clearU(s);r.Z=~(s.U|s.F|vis|s.kings());
 for(;;){bool prog=false;u64 need[2];for(int c=0;c<2;c++)need[c]=KG[s.K[c]]&~s.F&~CO;
  FOR(q,s.F&~KG[a]&~KG[b]&G)if(s.F>>q&1){if(absorbFrozen(s,q)){region(s);clearU(s);prog=true;}}
  if(!need[0]&&!need[1])break;if(prog)continue;
  for(int ps=0;ps<3&&!prog;ps++)for(int c_=0;c_<2&&!prog;c_++)for(u64 _n=need[c_^REV],t;_n;){int c=c_^REV;t=REV?63-__builtin_clzll(_n):low(_n);_n&=~B1(t);if(s.U>>t&1)continue;int km=ps==0?11:ps==1?9:3;bool ok=harmless(s,c,km,t);int u0=usedP;for(int k=0;k<4&&ok;k++)if(km>>k&1)ok=send(s,c,k,t,give);if(!ok){continue;}if(usedP>u0)r.gave++;putMan(s,t,c,km);r.m[c]++;if(ps==1)r.h[c]++;if(ps==2)r.o[c]++;if(!region(s)||!safeS(s)){r.code=5;return r;}clearU(s);prog=true;break;}
  if(!prog){r.code=4;r.why=pic(s);return r;}}
 static map<int,u64> ER;auto it=ER.find(a*64+b);if(it==ER.end())it=ER.emplace(a*64+b,encR(a,b)).first;if(s.R&~it->second){r.code=6;return r;}return r;}
static int symq(int s,int g){int x=s&7,y=s>>3;if(g&1)x=7-x;if(g&2)y=7-y;if(g&4)swap(x,y);return y*8+x;}
