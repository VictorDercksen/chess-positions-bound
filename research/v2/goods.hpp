#pragma once
#include "ops.hpp"
// skeleton -> all neighbours closed.  d[c][e] distance of the first man on line e of king c (0 none)
struct GS{bool ok;int m[2],h[2],o[2];u64 R,Z,G;string why;};
static bool canAll(const St&S,int c,int t,int km){for(int k=0;k<4;k++)if((km>>k&1)&&!canexit2(S,k,c,t))return false;return !((km&3)&&att(S,0,t,1-c))&&!((km&8)&&(KNA[S.K[1-c]]>>t&1));}
static GS goodS(int a,int b,u64 occ1 /* first men */,const unsigned char*nk){GS g;g.ok=false;for(int i=0;i<2;i++)g.m[i]=g.h[i]=g.o[i]=0;St S;S.K[0]=a;S.K[1]=b;S.F=occ1;memset(S.col,2,64);memcpy(S.nk,nk,64);S.R=0;S.U=0;XF=0;g.G=occ1;if(!regrowX(S)){g.why="no region";return g;}
  u64 vis=0;for(int i=0;i<2;i++)for(int e=0;e<8;e++)for(int j=0;j<RL_[S.K[i]][e];j++){int q=RAYS[S.K[i]][e][j];u64 y=1ull<<q;if(y&(1ull<<S.K[1-i]))break;if(S.F&y)break;vis|=y;}
  S.U=~(S.F|S.R|vis|1ull<<a|1ull<<b);if(!safe(S)){g.why="unsafe";return g;}g.R=S.R;if(maxmen(S)>pc(S.R)-8){g.why="capacity";return g;}absorbU(S);g.Z=~(S.U|S.F|vis|1ull<<a|1ull<<b);
  for(int it=0;it<40;it++){bool done=true,prog=false;for(int c=0;c<2;c++)for(u64 q=KA[S.K[c]]&~S.F;q;q&=q-1){int z=lz(q);if((CORN>>z&1))continue;done=false;}
    // hidden unknown first men go into the region
    for(u64 q=S.F&~KA[a]&~KA[b];q;q&=q-1){int z=lz(q);if(S.col[z]!=2)continue;if(absorbF(S,z)){regrowX(S);absorbU(S);prog=true;}}
    if(done){St Z;static map<int,u64> RE;auto it=RE.find(a*64+b);if(it==RE.end()){enc(a,b,Z,false);it=RE.emplace(a*64+b,Z.R).first;}if(S.R&~it->second){g.why="other component";return g;}g.ok=true;return g;}
    if(!prog)for(int ps=0;ps<3&&!prog;ps++)for(int c=0;c<2&&!prog;c++)for(u64 q=KA[S.K[c]]&~S.F&~CORN;q&&!prog;q&=q-1){int z=lz(q);if(S.U>>z&1)continue;int km=ps==0?0b1011:ps==1?0b1001:0b0011;if(!canAll(S,c,z,km))continue;put(S,z,c,true);g.m[c]++;if(ps==1)g.h[c]++;if(ps==2)g.o[c]++;if(!regrowX(S)||!safe(S)){g.why="after fill";return g;}absorbU(S);prog=true;}
    if(!prog){g.why="stuck\n"+show(S);return g;}}
  g.why="loop";return g;}
