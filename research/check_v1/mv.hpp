#pragma once
#include "l3.hpp"
// tree of quiet moves of one man of kind k (1 Q,2 R,3 B,4 N) from s over the free set fr; cost = number of squares of region R touched. stops forbidden on ns (ending squares), returns for each reachable stop the set of squares touched
struct Tree{int d[64];u64 p[64];};
static void tree(int s,int k,u64 fr,u64 ns,u64 R,Tree&T,bool rev=false){for(int i=0;i<64;i++)T.d[i]=999,T.p[i]=0;bool dn[64]={};T.d[s]=0;T.p[s]=0;
 while(true){int u=-1;for(int i=0;i<64;i++)if(!dn[i]&&T.d[i]<999&&(u<0||T.d[i]<T.d[u]))u=i;if(u<0)break;dn[u]=1;auto rel=[&](int t,u64 path){u64 q=T.p[u]|path;int c=PC(q&R)*20+PC(q);if(c<T.d[t]&&!dn[t]){T.d[t]=c;T.p[t]=q;}};
  if(k==4){u64 m=KN[u]&fr&~ns;while(m){int t=__builtin_ctzll(m);m&=m-1;rel(t,1ull<<t);}}
  else for(int d=0;d<8;d++){if(k==2&&d%2)continue;if(k==3&&d%2==0)continue;u64 q=0;const Ray&r=RAY[u][d];for(int i=0;i<r.n&&(fr>>r.s[i]&1);i++){q|=1ull<<r.s[i];if(!(ns>>r.s[i]&1))rel(r.s[i],q);}}}}
// room: every content of m further men (d,l<=4) can stand on R without the squares Q, with a start window that also counts the square e (occupied by the moving man of colour class any)
static bool room(u64 R,u64 Q,int e,const vector<u64>&W,int m){if(m<=0)return true;for(u64 w:W){int wd=PC(w&~Q&DARK),wl=PC(w&~Q&~DARK),od=PC(R&~w&~Q&DARK),ol=PC(R&~w&~Q&~DARK);bool in=e>=0&&(w>>e&1);int cap=in?4:5,cb=in?2:3;bool all=true;
  for(int d=0;d<=4&&d<=m&&all;d++)for(int l=0;l<=4&&d+l<=m&&all;l++){int o=m-d-l;bool ok=false;for(int a=0;a<=min({cb,d,wd})&&!ok;a++)for(int b=0;b<=min({cb,l,wl})&&a+b<=cap&&!ok;b++){int rd=d-a,rl=l-b;if(rd>od||rl>ol)continue;int out=od-rd+ol-rl;int inw=min(cap-a-b,wd-a+wl-b);if(out+inw>=o)ok=true;}if(!ok)all=false;}
  if(all)return true;}return false;}
static vector<u64> starts(const L3::Sys&S){vector<u64> v;for(int i:S.ws)if(L3::startWin(S,L3::WN[i].m))v.push_back(L3::WN[i].m);return v;}
static string nm(int s){return string(1,'a'+s%8)+char('1'+s/8);} static string nms(u64 b){string s;for(int i=0;i<64;i++)if(b>>i&1)s+=nm(i)+" ";return s;}
