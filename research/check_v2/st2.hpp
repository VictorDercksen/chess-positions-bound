#pragma once
#include "my.hpp"
static int inR=0,inRtight=0;
static bool sendAll(S&s0,int c,int t,int km){if((s0.F|s0.U|s0.kings())>>t&1)return false;if(!harmless(s0,c,km,t))return false;S s=s0;
 if(s.R>>t&1){// target inside R: first give t up (smaller region, capacity, t emptied), then send
  s.X|=B1(t);if(!region(s))return false;if(!room(s,0)){inRtight++;return false;}clearU(s);if(s.U>>t&1||!safeS(s))return false;inR++;}
 for(int k=0;k<4;k++)if((km>>k&1)&&!send(s,c,k,t))return false;s.X=s0.X;putMan(s,t,c,km);if(!region(s)||!safeS(s))return false;clearU(s);s0=s;return true;}
struct Door{map<int,array<int,2>> m;};// square -> kinds that can leave, per colour
// exchange of the man on z (neighbour of king c) for an own man of kinds ink; two own men are used at the same time at most
static vector<S> exch(const S&s,int c,int z,int ink,Door*D){vector<S> out;int d=-1;for(int e=0;e<8;e++)if(RN[s.K[c]][e]&&RY[s.K[c]][e][0]==z)d=e;if(d<0||!safeS(s))return out;
 for(int j=0;j<RN[s.K[c]][d];j++){S t=s;int q=-1;if(j){q=RY[s.K[c]][d][j];if((s.F|s.kings())>>q&1)break;if(!sendAll(t,c,q,11))continue;}
  if(!absorbFrozen(t,z))continue;if(!region(t)||!safeS(t))continue;S open=t;clearU(t);bool rm=room(open,0);S res;bool ok=false;
  {S v=t;if(sendAll(v,c,z,ink)&&(q<0||(absorbFrozen(v,q)&&region(v)))){clearU(v);if(safeS(v)){res=v;ok=true;}}}
  if(!ok&&q>=0&&ink==11){// shield Q or R goes q -> z outside R; a knight as shield is replaced by a second knight
   bool g=harmless(t,c,3,z);for(int k=0;k<2&&g;k++){S y=t;y.F&=~B1(q);u64 E=y.emp(),bad=hit(y,c,k),seen=B1(q),fr=B1(q);while(fr){int a=low(fr);fr&=fr-1;u64 st,rg;oneMove(y,k,a,E,st,rg);st&=~bad&~seen;seen|=st;fr|=st;}if(!(seen>>z&1))g=false;}
   if(g){S x=t;x.m[q].k[c]=8;if(sendAll(x,c,z,8)&&absorbFrozen(x,q)){S v=t;v.F&=~B1(q);putMan(v,z,c,11);if(region(v)&&safeS(v)){clearU(v);res=v;ok=true;}}}}
  if(!ok)continue;out.push_back(res);
  if(D&&rm)FOR(u,s.U){auto&e=D->m[u];if(open.U>>u&1){for(int cc=0;cc<2;cc++)for(int k=0;k<4;k++)if(enters(open,u,cc,k))e[cc]|=1<<k;}else e={15,15};}}
 return out;}
static array<int,2> lockedKinds(const S&s,int u){array<int,2> r={15,15};for(int i=0;i<2;i++)if((s.Hn>>u&1)&&(KG[s.K[i]]>>u&1))r[1-i]&=adjKinds(u,s.K[i]);return r;}
// open doors with exchanges of colour c0 (or both if -1); true if a square was freed
static bool settle(S&s,int c0){bool any=false;for(bool pr=true;pr&&s.U;){pr=false;Door D;for(int c=0;c<2;c++)if(c0<0||c==c0)FOR(z,KG[s.K[c]]&s.F)exch(s,c,z,11,&D);for(auto&e:D.m){auto lk=lockedKinds(s,e.first);if(!(lk[0]&~e.second[0])&&!(lk[1]&~e.second[1])&&(s.U>>e.first&1)){s.U&=~B1(e.first);pr=any=true;}}if(pr){region(s);clearU(s);}}return any;}
