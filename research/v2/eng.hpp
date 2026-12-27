#pragma once
#include "sa.hpp"
// controlled states of stage B/C.  F: frozen men; for each: colour 0/1/2 (2 unknown), nk = bit i: known not to attack king i along lines
struct St{u64 H=0;/* unknown squares whose man, if any, is known not to attack the king next to it */int K[2];u64 F,U,R;/* frozen, unknown squares, region */unsigned char col[64],nk[64];vector<int> w;/* windows of R */};
static inline bool vis_ok(const St&S,u64 vis[2]){// lines: visible squares; false if a line meets an unknown square, a region square or a man that may attack
  for(int i=0;i<2;i++){vis[i]=0;for(int e=0;e<8;e++)for(int j=0;j<RL_[S.K[i]][e];j++){int q=RAYS[S.K[i]][e][j];u64 b=1ull<<q;if(b&(1ull<<S.K[1-i]))break;if(S.F&b){if(!(S.nk[q]>>i&1))return false;break;}if((S.U&S.H)&b)break;if((S.U|S.R)&b)return false;vis[i]|=b;}}return true;}
// may a man of kind k (0 Q 1 R 2 B 3 N) on z attack king i, when only frozen men and kings block
static bool att(const St&S,int k,int z,int i){int t=S.K[i];if(k==3)return KNA[t]>>z&1;for(int e=(k==2?4:0);e<(k==1?4:8);e++)for(int j=0;j<RL_[t][e];j++){int q=RAYS[t][e][j];if(q==z)return true;if((S.F|1ull<<S.K[1-i])>>q&1)break;}return false;}
static u64 stops(const St&S,int k,int c){// squares where a man of kind k and colour c (2 = unknown) may stop
  u64 b=S.F|S.U|1ull<<S.K[0]|1ull<<S.K[1],r=0;for(u64 q=~b;q;q&=q-1){int z=lz(q);bool ok=true;for(int i=0;i<2;i++)if(c!=i&&att(S,k,z,i))ok=false;if(ok)r|=1ull<<z;}return r;}
static inline u64 passes(const St&S){return ~(S.F|S.U|1ull<<S.K[0]|1ull<<S.K[1]);}
// recompute the region: free windows that avoid frozen, unknown? (unknown squares may be swallowed), visible squares, knight squares.  keeps the component that shares a window with the old one
static bool regrow(St&S){u64 vis[2];St T=S;T.U=0;u64 oldR=S.R;T.R=0;// visibility with frozen men only
  u64 v=0;for(int i=0;i<2;i++)for(int e=0;e<8;e++)for(int j=0;j<RL_[S.K[i]][e];j++){int q=RAYS[S.K[i]][e][j];u64 b=1ull<<q;if(b&(1ull<<S.K[1-i]))break;if(S.F&b)break;v|=b;}(void)vis;
  u64 M=~(S.F|v|1ull<<S.K[0]|1ull<<S.K[1]|KNA[S.K[0]]|KNA[S.K[1]]);vector<Reg> rs;regions(M,rs);int bi=-1,bc=-1;for(size_t i=0;i<rs.size();i++){int cm=0;for(int w:rs[i].w)if(!(WM[w]&~oldR))cm++;if(cm>0&&pc(rs[i].R)>bc)bc=pc(rs[i].R),bi=i;}if(bi<0)return false;
  S.U|=oldR&~rs[bi].R;S.R=rs[bi].R;S.w=rs[bi].w;S.U&=~S.R;return true;}
static int maxmen(const St&S){return 26-pc(S.F);}
// kinds that an unknown neutral man on z can have when its colour is co (it does not attack the kings it is known to be neutral to)
static int kindsOf(const St&S,int z,int co){int m=15;for(int i=0;i<2;i++)if(i!=co&&(S.nk[z]>>i&1)){int dx=abs(z%8-S.K[i]%8),dy=abs(z/8-S.K[i]/8);if(dx==0||dy==0)m&=~3;else if(dx==dy)m&=~5;}return m;}
static bool absorbable(const St&S,int z,int c){for(int co=0;co<2;co++)if(c==2||c==co)for(int k=0;k<4;k++)if(c!=2||(kindsOf(S,z,co)>>k&1)){u64 st=stops(S,k,co)&~S.R;if(!(back(k,S.R,passes(S),st)>>z&1))return false;}return true;}
static void absorbU(St&S){bool ch=true;if(maxmen(S)>pc(S.R)-8)return;while(ch){ch=false;u64 all=S.U;for(int co=0;co<2;co++)for(int k=0;k<4&&all;k++)all&=back(k,S.R,passes(S),stops(S,k,co)&~S.R);if(all){S.U&=~all;ch=true;}}}
static bool safe(const St&S){u64 v[2];return vis_ok(S,v);}
static bool absorbF(St&S,int z){// remove a frozen man into the region
  if(maxmen(S)+1>pc(S.R)-8)return false;St T=S;T.F&=~(1ull<<z);if(!safe(T))return false;St Q=S;Q.F&=~(1ull<<z);Q.U|=1ull<<z;/* his own square is a start only */if(!absorbable(Q,z,S.col[z]))return false;S=T;return true;}
// squares that a man of kind k, colour c can reach from the region
static u64 outs(const St&S,int k,int c){u64 st=stops(S,k,c);return flood(k,S.R,passes(S),st);}
static bool shuttle(const St&S,int k,int c,int t){return slide(k,t,passes(S)&~S.R)&stops(S,k,c)&~S.R;}
static bool canexit(const St&S,int k,int c,int t){return (outs(S,k,c)>>t&1)&&shuttle(S,k,c,t);}
static void put(St&S,int t,int c,bool straight){S.F|=1ull<<t;S.U&=~(1ull<<t);S.col[t]=c;S.nk[t]=1<<c;(void)straight;}
static int alg(const char*s){return (s[1]-'1')*8+s[0]-'a';}static string nm(int s){return string(1,'a'+s%8)+char('1'+s/8);}
static string show(const St&S){string r;for(int y=7;y>=0;y--){for(int x=0;x<8;x++){int s=y*8+x;u64 b=1ull<<s;r+=s==S.K[0]?'K':s==S.K[1]?'k':S.F&b?(S.col[s]==2?'?':S.col[s]?'b':'w'):S.U&b?'u':S.R&b?'.':'_';}r+='\n';}return r;}
