// from a position to a closed state, factorised over the two kings
#pragma once
#include "eng3.hpp"
struct Box{ u64 sq=0; int m[8]; int term[8]; };// term 0 edge, 1 pawn, 2 other king, 3 open (limit reached)
// squares of the lines of king i up to L[e]
static Box mkbox(int k,int o,u64 pawns,const int*L){Box B;for(int e=0;e<8;e++){int j=0,t=0;for(;j<RL[k][e];j++){int z=RY[k][e][j];if(pawns>>z&1){t=1;break;}if(z==o){t=2;break;}if(j>=L[e]){t=3;break;}B.sq|=bb(z);}B.m[e]=j;B.term[e]=t;}return B;}
struct Dem{int d=0,l=0,o=0,qr=0,n=0;};// closings that accept every own man (dark, light square), Q R N only, Q R only, N only
struct Ev{int c,t,lt;u64 O;};static vector<Ev> EV;static u64 G1M=0;// log of the closings: colour, type 0 any own man, 1 QRN, 2 QR, 3 N; square colour; O = squares whose original men are at hand
static inline u64 athand(const St&S,u64 G1,u64 other){return ~((S.U&~S.D)|(S.F&G1)|S.mb|other);}
// close king i: fill all empty neighbours, absorb hidden first men
static bool closeKing(St&S,int i,Dem&D,string*why=0){ int k=S.K[i];
  for(int it=0;it<40;it++){ for(bool ch=true;ch;){ch=false;FOR(z,S.F&~S.mb&~KA[k]&~KA[S.K[1-i]])if(!((S.col0|S.col1)>>z&1)){St T=S;if(removeF(T,z)&&settle(T)){S=T;ch=true;}}}
    u64 e=KA[k]&~S.blk()&~CORN; if(!e)return true; bool pr=false; static const int KM[4]={15,11,3,8};
    // first closings after which no filled squares are left, of these the ones that leave the largest region
    for(int ps=0;ps<2&&!pr;ps++){int bs=-1,bz=-1,bt=0;St B;for(int t=0;t<4&&bs<0;t++)FOR(z,e){St T=S;if((T.R|T.U)>>z&1)continue;if(!put(T,z,i,KM[t])||(!ps&&T.D))continue;int sc=pc(T.R);if(sc>bs)bs=sc,bz=z,bt=t,B=T;}
      if(bs>=0){EV.push_back({i,bt,!(DARK>>bz&1),athand(S,G1M,0)});S=B;pr=true;if(bt==0)(DARK>>bz&1?D.d:D.l)++;else (bt==1?D.o:bt==2?D.qr:D.n)++;}}
    if(!pr){if(why)*why="stuck\n"+show(S);return false;}}
  return false;}
// start of a position: absorb all men that can leave, parking surplus men (any kind) on hidden squares when the region is full.  returns number parked
static int openAll(St&S,int maxp){ int np=0; while(true){ absorbU(S); if(!(S.U&~S.D)||room(S,1+SLACK))return np; Vis v=viss(S); St T=S;T.nb-=20;T.n0-=20; if(!canleave(S,v,S.U&~S.D))return np; if(np>=maxp||!parkAny(S,0))return np; np++; } }
// geometry of a class (a,b,pawns,limits)
struct Geo{int a,b;u64 pw,pb;Box A,B;u64 R0;int kp;bool ok;};
static Geo mkgeo(int a,int b,u64 pw,u64 pb,const int*La,const int*Lb){Geo g;g.a=a;g.b=b;g.pw=pw;g.pb=pb;g.kp=pc(pw|pb);u64 p=pw|pb;g.A=mkbox(a,b,p,La);g.B=mkbox(b,a,p,Lb);g.R0=0;g.ok=!(g.A.sq&(g.B.sq|bb(b)))&&!(g.B.sq&bb(a));for(int e=0;e<8;e++)if(g.A.term[e]==2||g.B.term[e]==2)g.ok=false;return g;}
// start state for closing king i when its first men stand at distance d[e] (0: line empty up to an allowed end).  Box of the other king: blocked, unknown (stage 0) or already closed neighbours (stage 1)
static bool startState(const Geo&g,int i,const int*d,bool otherclosed,St&S){ S=St();S.K[0]=g.a;S.K[1]=g.b;S.P[0]=g.pw;S.P[1]=g.pb;S.n0=26-g.kp;int k=S.K[i],o=S.K[1-i];const Box&X=i?g.B:g.A,&Y=i?g.A:g.B;
  u64 seen=0; for(int e=0;e<8;e++){int m=X.m[e];int n=d[e]?d[e]-1:m;for(int j=0;j<n;j++)seen|=bb(RY[k][e][j]);if(d[e]){u64 b=bb(RY[k][e][d[e]-1]);S.F|=b;S.nk[i]|=b;}}
  u64 h=otherclosed?KA[o]&~S.pw():Y.sq; S.F|=h;S.mb|=h&(otherclosed?CORN:~0ull);S.nk[1-i]|=h;
  if(!regrow(S))return false; S.U=~(S.blk()|S.R|seen); return true;}
