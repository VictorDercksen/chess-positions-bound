#pragma once
#include "walk.hpp"
// Exchange test with shield colours.  Result per (kind leaving, kind entering): bit 0 = works without shield (whole open line free of hostile men),
// bit 1 = works with an own man as shield on a dark square, bit 2 = on a light square.  A shield square is never a stuck square and never at knight's distance of the other king.
static int shieldModes(int k,int o,int c,const Node&N,int men,int kz,int ky,bool noz,int Lsh){int dx=c%8-k%8,dy=c/8-k/8;vector<int> cand,okq;bool clean=true;int X=c%8,Y=c/8;
  while(1){X+=dx;Y+=dy;if((X|Y)&~7)break;int s=Y*8+X;if(s==o)break;if((N.C1|N.S)>>s&1){cand.push_back(s);if(!(kni(o)>>s&1))okq.push_back(s);continue;}int sk=stuckKinds(N,s);if(sk&&harmless(sk,dx==0||dy==0)&&sk!=15){cand.push_back(s);continue;}clean=false;break;}
  u64 F0=N.C1|N.S;if(Lsh>=0){F0&=~(1ull<<Lsh);clean=true;cand.clear();okq.clear();}
  auto test=[&](int q){u64 F=q<0?F0:F0&~(1ull<<q),nz=kz==3?kni(o):kz==4?kni(k):0,ny=ky==3?kni(o):0,line=0;for(int t:cand){if(t==q)break;line|=1ull<<t;}
    u64 T=N.C1&F;for(int tr=0;tr<6&&T;tr++){u64 py;int ey;if(!shortest(c,ky,F,F&~ny,T,py,ey))break;u64 pz=0;int ez;if(noz||shortest(c,min(kz,3),F&~(1ull<<ey),F&~nz,N.C1&F&~py,pz,ez)){int room=pc(F0&~(py|pz|line))+1-7;if(room>=men)return true;}T&=~(1ull<<ey);}return false;};
  int m=0;if(clean&&test(-1))m|=1;for(int q:okq){int b=DK>>q&1?2:4;if(!(m&b)&&test(q))m|=b;}return m;}
// 0 = fails for some pair of kinds, 1 = works (some shield colour), 2 = works without shield or with shields of both colours for every pair
static int exch3(int k,int o,int c,const Node&N,int men,int kym=15,bool noz=false,int Lsh=-1){int r=2;for(int kz=0;kz<(noz?1:5);kz++)for(int ky=0;ky<4;ky++)if(kym>>ky&1){int m=shieldModes(k,o,c,N,men,kz,ky,noz,Lsh);if(!m)return 0;if(!(m&1)&&(m&6)!=6)r=min(r,1);}return r;}
// all neighbour squares of k that are not closed corners
static int allEx(int k,int o,const WNode&P){int r=2;for(int c=0;c<64;c++)if(nbr(k)>>c&1&&!isSealed(k,c))r=min(r,exch3(k,o,c,P.N,P.men,kni(o)>>c&1?7:15));return r;}
// step in normal form; all neighbours of both kings (except closed corners) hold own men
static int step3(int a,int a2,int b,const TT&t,const WNode&P,const WNode&Q){if(kni(a2)&nbr(b))return 0;if(!wstep(a,a2,b,t,P,Q))return 0;int r=2;if(!isSealed(a,a2))r=min(r,exch3(a,b,a2,P.N,P.men,8));else return 0;
  int lx=2*(a%8)-a2%8,ly=2*(a/8)-a2/8;int L=((lx|ly)&~7)?-1:ly*8+lx;if(!isSealed(a2,a))r=min(r,exch3(a2,b,a,Q.N,Q.men,8,true,L));return min(r,allEx(a,b,P));}
