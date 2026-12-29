// Monte Carlo: colour-bad shapes. random kings (D's king on the edge), a+b pawns on ranks 2-7, n officers, weights as importance. mean of 3/64*4^e per colour, and of 3/32*2^e (total)
#include <bits/stdc++.h>
using namespace std;int main(){mt19937_64 g(7);double WL[3]={.92,.905,.89},WH[3]={.96,.945,.945};for(auto cfg:vector<array<int,2>>{{20,6},{21,5},{22,4},{23,3},{24,2},{25,1}}){double Q[5]={0},W=0,A=0,B=0,P=0;for(int it=0;it<4000000;it++){int km=g()%64,kd;do kd=g()%64;while(!(min({kd/8,7-kd/8,kd%8,7-kd%8})==0)||kd==km||max(abs(kd/8-km/8),abs(kd%8-km%8))<2);int x=kd/8,y=kd%8;int t=(min(x,7-x)+min(y,7-y)==0)?0:(min(x,7-x)+min(y,7-y)==1?1:2);
  char b[64]={};b[km]=b[kd]=1;for(int i=0;i<cfg[1];){int s=g()%64;if(b[s]||s%8==0||s%8==7)continue;b[s]=2;i++;}for(int i=0;i<cfg[0];){int s=g()%64;if(b[s])continue;b[s]=3;i++;}
  static const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};char m[64]={},d[64]={};
  auto fl=[&](int k,int dk,char*o){for(int z=0;z<8;z++){for(int j=1;j<=dk;j++){int u=k/8+j*DX[z],v=k%8+j*DY[z];if(u<0||v<0||u>7||v>7)break;int s=u*8+v;if(b[s]){if(b[s]==3)o[s]=z<4?1:2;break;}}int u=k/8+NX[z],v=k%8+NY[z];if(u>=0&&v>=0&&u<8&&v<8&&b[u*8+v]==3)o[u*8+v]=3;}};fl(km,8,m);fl(kd,4,d);
  double w=1;int e[2]={0,0};for(int s=0;s<64;s++)if(b[s]==3){int c=(s/8+s%8)&1;if(m[s])w*=m[s]==3?.875:.75;if(d[s])w*=d[s]==3?WH[t]:WL[t];if(m[s]&&d[s])e[c]++;if(!m[s]&&!d[s])e[c]--;}
  W+=w;{static const double Z[5]={2,4,8,16,32};for(int q=0;q<5;q++)for(int c=0;c<2;c++)Q[q]+=w*.17605/Z[q]*pow(Z[q],e[c]);}if(e[0]+e[1]>0)B+=w*3/32*pow(2,e[0]+e[1]);}
 printf("n %d  z=2,4,8,16,32: ",cfg[0]);for(double q:Q)printf(" %.2e",q/W);puts("");
 }}
