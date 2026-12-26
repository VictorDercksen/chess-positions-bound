#pragma once
#include "nodes.hpp"
// Stronger exchange test. Man z (kind kz) leaves capsule square c, man y (kind ky) enters, no other man moves in between.
// All squares used must be empty beforehand; `room` = number of squares of C1|S that can stay occupied, must be >= men.
static bool shortest(int s,int kd,u64 F,u64 St,u64 T,u64&path,int&end){ // path = squares passed or stopped on, without s
  int pre[64];memset(pre,-1,sizeof pre);u64 seg[64];vector<int> q={s};u64 seen=1ull<<s;for(size_t i=0;i<q.size();i++){int u=q[i];if(u!=s&&(T>>u&1)){path=0;end=u;for(int v=u;v!=s;v=pre[v])path|=seg[v];return true;}int x=u&7,y=u>>3;
    if(kd==3){for(int d=0;d<8;d++){int X=x+KX8[d],Y=y+KY8[d];if((X|Y)&~7)continue;int t=Y*8+X;if(!(F>>t&1)||!(St>>t&1)||(seen>>t&1))continue;seen|=1ull<<t;pre[t]=u;seg[t]=1ull<<t;q.push_back(t);}}
    else for(int d=(kd==2);d<8;d+=kd?2:1){int X=x,Y=y;u64 sg=0;while(1){X+=DX8[d];Y+=DY8[d];if((X|Y)&~7)break;int t=Y*8+X;if(!(F>>t&1))break;sg|=1ull<<t;if(!(St>>t&1)||(seen>>t&1))continue;seen|=1ull<<t;pre[t]=u;seg[t]=sg;q.push_back(t);}}}
  return false;}
static int worstRoom;
// kinds that may be stuck on square s; harmless on a line if none of them attacks along it
static int stuckKinds(const Node&N,int s){int k=0;for(auto&f:N.flag)if(f.first==s)k|=1<<f.second;return k;}
static bool harmless(int kinds,bool orth){return !(kinds&(orth?3:5));}
static bool exch2(int k,int o,int c,const Node&N,int men,u64 noY=0,int kym=15,bool noz=false,int Lsh=-1,int kzm=15){int dx=c%8-k%8,dy=c/8-k/8;vector<int> cand;bool clean=true;int X=c%8,Y=c/8;while(1){X+=dx;Y+=dy;if((X|Y)&~7)break;int s=Y*8+X;if(s==o)break;if((N.C1|N.S)>>s&1){cand.push_back(s);continue;}{int sk=stuckKinds(N,s);if(sk&&harmless(sk,dx==0||dy==0)&&sk!=15){cand.push_back(s);continue;}}clean=false;break;}
  u64 F0=N.C1|N.S;if(Lsh>=0){F0&=~(1ull<<Lsh);clean=true;cand.clear();}/* Lsh: a man that does not attack stands (or an empty corner lies) behind c */vector<int> sh;if(clean)sh.push_back(-1);for(int q:cand)sh.push_back(q);
  for(int kz=0;kz<(noz?1:5);kz++)for(int ky=0;ky<4;ky++){if(!(kym>>ky&1)||(!noz&&!(kzm>>min(kz,3)&1)))continue;bool ok=false;for(int q:sh){if(ok)break;u64 F=q<0?F0:F0&~(1ull<<q),nz=kz==3?kni(o):kz==4?kni(k):0,ny=ky==3?kni(o):0;u64 line=0;/* squares of the open line stay free of hostile men; the men that must leave them are counted as holes */if(q<0)for(int t:cand)line|=1ull<<t;else for(int t:cand){if(t==q)break;line|=1ull<<t;}
      // y enters: try several start squares
      u64 T=N.C1&F&~noY;for(int tr=0;tr<6&&T&&!ok;tr++){u64 py;int ey;if(!shortest(c,ky,F,F&~ny,T,py,ey))break;u64 pz=0;int ez;if(noz||shortest(c,min(kz,3),F&~(1ull<<ey),F&~nz,N.C1&F&~py,pz,ez)){u64 used=py|pz|line;int room=pc(F0&~used)+1/*y stands on ey*/-7;/* start window needs at most 7 more holes */if(room>=men){ok=true;worstRoom=min(worstRoom,room-men);}}T&=~(1ull<<ey);}}
    if(!ok)return false;}
  return true;}
