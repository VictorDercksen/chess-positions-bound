#pragma once
#include "exch2.hpp"
// position on the boundary: distance to the nearest corner along the edge (0..3), that corner
static int cdist(int s,int*corner=nullptr){int x=s%8,y=s/8,bx=x<4?0:7,by=y<4?0:7;int d=max(abs(x-bx),abs(y-by));if(x!=0&&x!=7)d=abs(x-bx);else if(y!=0&&y!=7)d=abs(y-by);else d=0;if(corner)*corner=by*8+bx;return d;}
struct WNode{bool ok=false;Node N;u64 stuck=0;int men=0;};
// squares on which some kind of man may be stuck: their men are treated as unknown men that never move (and as possible attackers)
static WNode wnode(int a,int b,const TT&t){WNode w;if(tm_(t)&(nbr(a)|nbr(b)|1ull<<a|1ull<<b))return w;w.N=nodeEval(a,b,tm_(t),2);if(!w.N.ok)return w;
  for(auto&f:w.N.flag)w.stuck|=1ull<<f.first;
  w.N.S&=~w.stuck;w.men=28-pc(nbr(a)|nbr(b)|1ull<<a|1ull<<b);w.ok=true;return w;}
// step a -> a2 of one king, other king b.  See REPORT section king walk.
static bool wstep(int a,int a2,int b,const TT&t,const WNode&P,const WNode&Q){u64 T=tm_(t),A=nbr(a)|1ull<<a,A2=nbr(a2)|1ull<<a2,B=nbr(b)|1ull<<b;if(A2&B)return false;
  if(!isSealed(a,a2)&&!exch2(a,b,a2,P.N,P.men,0,8))return false;       // any man on a2 can be replaced (by a knight)
  u64 both=nbr(a)&nbr(a2);for(int c=0;c<64;c++)if(both>>c&1){bool orth=c%8==a%8||c/8==a/8;/* a hostile bishop (rook) beside a on a row (diagonal) would attack a2: it is exchanged for some own man */bool g=false;for(int ky:{8,1,2,4})if(ky<8||!(kni(b)>>c&1))g=g||exch2(a,b,c,P.N,P.men,0,ky,false,-1,orth?4:2);if(!g)return false;}
  int lx=2*(a%8)-a2%8,ly=2*(a/8)-a2/8;int L=((lx|ly)&~7)?-1:ly*8+lx; // the square behind a: a neighbour of a, so its man does not attack along this line
  if(!isSealed(a2,a)&&!exch2(a2,b,a,Q.N,Q.men,0,8,true,L))return false;       // the square left by the king can be filled
  // no hostile knight may attack a2: stuck men there must not be knights, neighbours of the other king there must be exchangeable
  for(auto&f:P.N.flag)if(f.second==3&&(kni(a2)>>f.first&1))return false;
  for(int c=0;c<64;c++)if((kni(a2)&nbr(b))>>c&1){if(isSealed(b,c))return false;bool g=false;for(int ky:{1,2,4})g=g||exch2(b,a,c,P.N,P.men,0,ky,false,-1,8);if(!g)return false;}
  for(int c=0;c<64;c++)if((kni(a2)&nbr(a))>>c&1){bool g=false;if(!isSealed(a,c))for(int ky:{8,1,2,4})if(ky<8||!(kni(b)>>c&1))g=g||exch2(a,b,c,P.N,P.men,0,ky,false,-1,8);if(!g)return false;}
  u64 fp=P.N.C1|P.N.S;u64 nw=A2&~A;for(int c=0;c<64;c++)if(nw>>c&1&&!(fp>>c&1)){int sk=stuckKinds(P.N,c);bool orth=c%8==a2%8||c/8==a2/8;if(!sk||sk==15||!harmless(sk,orth))return false;} // new neighbour squares are free, or can only hold a harmless stuck man and can otherwise be filled
  // the knight on a2 jumps to e; a free window common to both regions, away from the pattern
  for(int e=0;e<64;e++)if((kni(a2)&~(A|A2|B|T|kni(b))&fp&(Q.N.C1|Q.N.S))>>e&1)for(auto&w:WN)if(!(w.mask&~(P.N.C1&Q.N.C1))&&!(w.mask&(A2|1ull<<e))){
      // room for all men outside the window, the new neighbour squares and e
      if(pc(fp&(Q.N.C1|Q.N.S)&~(w.mask|A2|1ull<<e))+5>=P.men-pc(nw))return true;}
  return false;}
