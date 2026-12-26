#pragma once
#include "frc.hpp"
// obstacle-free windows only for the core (cap 6), adjacency by overlap in shift-1 (9 or 8 common squares) -> bitmask graph
static u64 ADJ[60];
static void initAdj(){for(int i=0;i<60;i++){ADJ[i]=0;for(int j=0;j<60;j++)if(i!=j){int in=__builtin_popcountll(WN[i].mask&WN[j].mask);if(WN[i].rot==WN[j].rot&&(in==9||in==8)&&abs(WN[i].x0-WN[j].x0)+abs(WN[i].y0-WN[j].y0)==1)ADJ[i]|=1ull<<j; }}
 // rotated windows: overlap 9 (3x3 common) also allowed: N' and w\I are 3-square lines
 for(int i=0;i<60;i++)for(int j=0;j<60;j++)if(WN[i].rot!=WN[j].rot&&__builtin_popcountll(WN[i].mask&WN[j].mask)==9)ADJ[i]|=1ull<<j;}
static inline u64 alive(u64 O){u64 a=0;for(int i=0;i<60;i++)if(!(WN[i].mask&O))a|=1ull<<i;return a;}
static inline u64 comp(u64 al,int s){u64 c=1ull<<s,f=c;while(f){int i=__builtin_ctzll(f);f&=f-1;u64 n=ADJ[i]&al&~c;c|=n;f|=n;}return c;}
static inline u64 cover(u64 c){u64 r=0;while(c){int i=__builtin_ctzll(c);c&=c-1;r|=WN[i].mask;}return r;}
static bool disj(u64 c,int k){if(k==0)return true;u64 t=c;while(__builtin_popcountll(t)>=k){int i=__builtin_ctzll(t);t&=t-1;u64 r=0,u=t;while(u){int j=__builtin_ctzll(u);u&=u-1;if(!(WN[i].mask&WN[j].mask))r|=1ull<<j;}if(disj(r,k-1))return true;}return false;}
struct Res{int code;u64 core,pocketLeft;int parked;};
// n = max number of men in U=~O.  code 0 ok,1 no core/pigeonhole,2 pocket not extractable,3 peel failed
static Res frc(u64 O,int n,bool verbose=false){Res r{0,0,0,0};
  u64 al=alive(O);u64 best=0,bc=0;u64 t=al;while(t){int i=__builtin_ctzll(t);u64 c=comp(al,i);t&=~c;u64 cv=cover(c);if(__builtin_popcountll(cv)>__builtin_popcountll(bc)){bc=cv;best=c;}}
  r.core=bc;if(!bc){r.code=1;return r;}
  if(!disj(best,n/7+1)){r.code=1;return r;}
  // peel
  u64 obst=~bc; int left=n; vector<int> order; u64 parked=0;
  int need=n+4; // colour waste
  while((int)order.size()<need){ int pick=-1;
    // candidates: score = number of alive windows containing the square (small first)
    u64 a=alive(obst); int sc[64];memset(sc,0,sizeof sc);u64 q=a;while(q){int i=__builtin_ctzll(q);q&=q-1;for(int s:WN[i].sq)sc[s]++;}
    vector<pair<int,int>> cand;u64 fr=~obst;while(fr){int s=__builtin_ctzll(fr);fr&=fr-1;cand.push_back({sc[s],s});}sort(cand.begin(),cand.end());
    int remaining=max(0,n-(int)order.size()); // men left at most (waste ignored: conservative below)
    int rem=min(n,need-(int)order.size());
    for(auto&cs:cand){u64 o2=obst|1ull<<cs.second;u64 a2=alive(o2);if(!a2)continue;u64 c=comp(a2,__builtin_ctzll(a2));if(c!=a2)continue;if((cover(c)|o2)!=~0ull)continue;if(!disj(c,(rem-1)/7+1))continue;pick=cs.second;break;}
    if(pick<0)break;obst|=1ull<<pick;parked|=1ull<<pick;order.push_back(pick);}
  r.parked=order.size();if((int)order.size()<need)r.code=3;
  // pockets
  u64 Q=~O&~bc; u64 ex=bc&~parked; // free empty squares
  bool ch=true;while(Q&&ch){ch=false;for(int i=0;i<60&&Q;i++){u64 q=WN[i].mask&Q;if(!q||!(WN[i].mask&ex))continue;TS T=absT(WN[i],relmask(WN[i],~(ex|q)));int d=__builtin_popcountll(q&DARK),l=__builtin_popcountll(q&~DARK);bool ok=d<=3&&l<=3&&d+l<=5;
     for(int a=0;ok&&a<=d;a++)for(int b=0;ok&&b<=l;b++)for(int c=0;ok&&a+b+c<=d+l;c++)if(!T.has(a,b,c))ok=false;
     // capacity of I for the extracted men
     u64 I=WN[i].mask&ex;if(__builtin_popcountll(I&DARK)<d||__builtin_popcountll(I&~DARK)<l||__builtin_popcountll(I)<d+l)ok=false;
     if(ok){Q&=~q;ex|=q;ch=true;}}}
  r.pocketLeft=Q;if(Q&&!r.code)r.code=2;return r;}
