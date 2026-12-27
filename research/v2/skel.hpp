#pragma once
#include "tw.hpp"
static inline int pc(u64 x){return __builtin_popcountll(x);}
static const int dx8[8]={1,0,-1,0,1,-1,-1,1},dy8[8]={0,1,0,-1,1,1,-1,-1};static const u64 DK=0xAA55AA55AA55AA55ull;// dark: x+y even
struct Win{int rot,x0,y0;u64 m;int sq[12];int par;};static vector<Win> WN;static vector<vector<int>> NB;
static u64 KNA[64],KA[64];
static void initb(){initw();for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){Win w;w.rot=rot;w.x0=x;w.y0=y;w.m=0;w.par=(x+y)&1;for(int s=0;s<12;s++){int a=s%4,b=s/4;w.sq[s]=(y+(rot?a:b))*8+x+(rot?b:a);w.m|=1ull<<w.sq[s];}WN.push_back(w);}}
 int n=WN.size();NB.resize(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){int in=pc(WN[i].m&WN[j].m);if(in>=8)NB[i].push_back(j);}
 for(int s=0;s<64;s++){KNA[s]=KA[s]=0;for(auto&k:KNw){int X=s%8+k[0],Y=s/8+k[1];if(X>=0&&Y>=0&&X<8&&Y<8)KNA[s]|=1ull<<(Y*8+X);}for(int d=0;d<8;d++){int X=s%8+dx8[d],Y=s/8+dy8[d];if(X>=0&&Y>=0&&X<8&&Y<8)KA[s]|=1ull<<(Y*8+X);}}}
static inline unsigned cut(const Win&w,u64 b){unsigned r=0;for(int s=0;s<12;s++)r|=(unsigned)(b>>w.sq[s]&1)<<s;return r;}
struct Skel{int k[2];u64 G,O[2],D[2];// guards, open orthogonal / diagonal squares per king
 u64 gr[2][8];};// guard square per ray (mask, 0 = none)
static Skel skel(int ka,int kb,u64 occ){Skel S;S.k[0]=ka;S.k[1]=kb;S.G=0;for(int i=0;i<2;i++){S.O[i]=S.D[i]=0;for(int d=0;d<8;d++){int X=S.k[i]%8+dx8[d],Y=S.k[i]/8+dy8[d];S.gr[i][d]=0;while(X>=0&&Y>=0&&X<8&&Y<8){u64 b=1ull<<(Y*8+X);if((occ|1ull<<ka|1ull<<kb)&b){if(occ&b){S.G|=b;S.gr[i][d]=b;}break;}(d<4?S.O:S.D)[i]|=b;X+=dx8[d];Y+=dy8[d];}}}return S;}
struct WS{bool in;Fam F;u64 U;/* squares where men stand outside the window: not blocked, not open */u64 zb,zo;};
struct Sys{vector<WS> w;u64 open,blk;};
static Sys mksys(const Skel&S,int maxb){Sys y;y.w.resize(WN.size());u64 K=1ull<<S.k[0]|1ull<<S.k[1];y.blk=K|S.G;u64 oO=S.O[0]|S.O[1],oD=S.D[0]|S.D[1];y.open=oO|oD;
 for(size_t i=0;i<WN.size();i++){auto&w=WN[i];WS&s=y.w[i];s.U=w.m&~y.blk&~y.open;s.in=pc(w.m&y.blk)<=maxb;if(!s.in)continue;unsigned op=cut(w,~y.blk);TP p;p.op=op;p.q=op&cut(w,~(oO|oD));p.o=op&cut(w,~oO);p.d=op&cut(w,~oD);p.n0=op&cut(w,~KNA[S.k[1]]);p.n1=op&cut(w,~KNA[S.k[0]]);p.par=w.par;s.F=famOf(p);
  s.zb=s.zo=0;for(int c=0;c<12;c++){if((s.F.z[2]|s.F.z[3])>>c&1)s.zb|=1ull<<w.sq[c];if((s.F.z[0]|s.F.z[1]|s.F.z[4]|s.F.z[5])>>c&1)s.zo|=1ull<<w.sq[c];}}
 return y;}
