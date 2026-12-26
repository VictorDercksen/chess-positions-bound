// pawn part of the joint DP on the full 8x8 board against direct sampling of pawn placements with KAuto.eval.
#include "jdp.h"
int main(int c,char**v){int N=c>1?atoi(v[1]):20000000;PS ps(5,true);KAuto KA(1,5,true);JDP dp(8,8,1,false,ps);dp.freeM=true;dp.wD=dp.wM={1,1,1};mt19937_64 g(7);
 int prs[3][4]={{4,2,1,5},{2,3,6,3},{6,0,3,6}};for(auto&q:prs){JDP::Res res;dp.runKm(q[0],q[1],{{q[2],q[3]}},res);
  map<array<int,4>,double> A,B;double tot=0;for(size_t p=0;p<ps.st[8].size();p++){auto&s=ps.st[8][p];double x=res[0][(size_t)dp.off[8][p]*16];if(x)A[{s.a,s.b,s.f,s.tm}]=x,tot+=x;}
  // sample: a,b uniform in 5..8, then uniform placement on 48 squares; estimate conditional distribution of (f,T) given (a,b)
  double chi=0;int nc=0;double worst=0;for(int a=4;a<=8;a+=2)for(int b=3;b<=8;b+=2){map<array<int,2>,double> h;double ok=0;int n=N/9;for(int t=0;t<n;t++){uint64_t used=0;char bd[64]={0};int left=a+b;while(left){int s=(g()>>20)%48;if(used>>s&1)continue;used|=1ull<<s;bd[(s/6)*8+1+s%6]=left>b?'P':'p';left--;}
     if(bd[q[0]*8+q[1]]||bd[q[2]*8+q[3]])continue;bool bad=false;for(int e:{-1,1})if(q[0]+e>=0&&q[0]+e<8&&q[1]<7&&bd[(q[0]+e)*8+q[1]+1]=='p')bad=true;if(bad)continue;ok++;
     int f=0,w[8];for(int x=0;x<8;x++){int u=0;w[x]=1;for(int y=0;y<8;y++){char z=bd[x*8+y];if(z=='P')u++,w[x]=2*w[x]+1;else if(z=='p'){w[x]*=2;if(u)u--,f++;}}}
     int T=ps.lim(a,b,f,KA.eval(w)),best=0;for(int m=0;m<=15;m++)for(int d=0;d<=15;d++)if(ps.val(a,b,f,m,d,99))best=max(best,m+d);h[{f,min(T,best)}]++;}
    double Z=1;for(int i=0;i<a+b;i++)Z*=(48.-i)/(i<a?a-i:b-(i-a));double sA=0;for(auto&e:A)if(e.first[0]==a&&e.first[1]==b){sA+=e.second;double ex=e.second/Z*n,ob=h.count({e.first[2],e.first[3]})?h[{e.first[2],e.first[3]}]:0;if(ex>30){double z=(ob-ex)/sqrt(ex);chi+=z*z;nc++;worst=max(worst,fabs(z));}}
    double ex=sA/Z*n;chi+=(ok-ex)*(ok-ex)/ex;nc++;for(auto&e:h)if(!A.count({a,b,e.first[0],e.first[1]}))printf("cell missing\n");}
  printf("kings %d%d %d%d: chi2 %.1f for %d cells, largest |z| %.2f\n",q[0],q[1],q[2],q[3],chi,nc,worst);}}
