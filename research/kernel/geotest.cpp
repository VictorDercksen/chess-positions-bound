// check: number of weighted shapes from the DP against direct Monte Carlo evaluation of the same weight on random boards
#include "count.hpp"
int main(){W w;Counter<Dbl> C(w,1,5,false,false);C.C.assign(31*729,Dbl(1.0)); mt19937_64 g(1);
 // compare sum over shapes with exactly: n other men, a white pawns, b black pawns via importance sampling
 for(auto K:vector<array<int,2>>{{0,0},{1,0},{3,3},{4,7},{6,2}}){int R,H;C.bins.assign(31*729,Dbl(0));C.run(K[0],K[1],R,H);double sc=pow(w.AD,R)*pow(w.GD,H);
  for(auto t:vector<array<int,3>>{{20,2,3},{15,4,4},{8,1,1}}){double dp=0;for(int j=0;j<9;j++)dp+=C.bins[C.ci(t[0],8-t[1],8-t[2],j)].v;dp/=sc;
   // sample uniformly placements: K fixed, ek + n men + pawns on distinct squares out of 63
   int N=400000;double sum=0,sum2=0;vector<int>sq;for(int i=0;i<64;i++)if(i!=K[1]*8+K[0])sq.push_back(i);double tot=1;{double l=lgamma(64)-lgamma(64-1-t[0]-t[1]-t[2])-lgamma(t[0]+1)-lgamma(t[1]+1)-lgamma(t[2]+1);tot=exp(l);}
   int T=1+t[0]+t[1]+t[2];for(int it=0;it<N;it++){for(int i=0;i<T;i++)swap(sq[i],sq[i+g()%(63-i)]);char B[8][8];memset(B,0,64);bool ok=true;for(int i=0;i<T;i++){int c=i==0?2:i<=t[0]?1:i<=t[0]+t[1]?3:4;int y=sq[i]/8;if(c>=3&&(y==0||y==7))ok=false;B[y][sq[i]%8]=c;}int kx=K[0],ky=K[1];double W0=0;if(ok){W0=1;B[ky][kx]=9;for(int dx=-1;dx<2;dx++)for(int dy=-1;dy<2;dy++)if(dx||dy){int x=kx+dx,y=ky+dy,s=1;while(x>=0&&x<8&&y>=0&&y<8&&!B[y][x])x+=dx,y+=dy,s++;if(x>=0&&x<8&&y>=0&&y<8){int c=B[y][x];if(c==1)W0*=.75;if(c==2&&s==1)W0=0;if(c==3&&s==1&&dx&&dy==-1)W0=0;}}
      for(int a:{1,2})for(int u:{-1,1})for(int v:{-1,1}){int x=kx+u*a,y=ky+v*(3-a);if(x>=0&&x<8&&y>=0&&y<8&&B[y][x]==1)W0*=.875;}
      if(W0){int word[8],p=0,b=0;for(int x=0;x<8;x++){int q=1;for(int y=0;y<8;y++)if(B[y][x]>=3&&B[y][x]<9)q=2*q+(B[y][x]==3);word[x]=q;}int k=C.K.eval(word);if(k>30-t[0]-t[1]-t[2])W0=0;}}
     sum+=W0;sum2+=W0*W0;}
   double m=sum/N,se=sqrt((sum2/N-m*m)/N);printf("k(%d,%d) n%d w%d b%d  dp %.6e  mc %.6e +- %.1e  z=%.2f\n",K[0],K[1],t[0],t[1],t[2],dp,m*tot,se*tot,(dp-m*tot)/(se*tot));}}}
