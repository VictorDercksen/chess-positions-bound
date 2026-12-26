#include "dp.h"
// brute force over all shapes on a small board, straight from the definitions
static const int KD8[8][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{1,-1},{-1,1},{-1,-1}};
int main(int c,char**v){int F=atoi(v[1]),R=atoi(v[2]),DK=atoi(v[3]);int n=F*R;DP dp(F,R,DK,8,15,40);mt19937 g(5);uniform_real_distribution<double>U(.3,1.3);double worst=0;int cnt=0;int step=c>4?atoi(v[4]):1;
 for(int a=0;a<n;a++)for(int b=0;b<n;b++){int af=a/R,ar=a%R,bf=b/R,br=b%R;if(max(abs(af-bf),abs(ar-br))<=1)continue;if((cnt++)%step)continue;Wt D{U(g),U(g),U(g),U(g)},M{U(g),U(g),U(g),U(g)};auto res=dp.run(af,ar,bf,br,D,M);
  map<array<int,6>,double> B;vector<int> sq;for(int i=0;i<n;i++)if(i!=a&&i!=b)sq.push_back(i);vector<char> bd(n,0);bd[a]='K';bd[b]='k';long tot=1;for(size_t i=0;i<sq.size();i++)tot*=5;
  for(long t=0;t<tot;t++){long q=t;bool ok=true;for(int s:sq){int x=q%5;q/=5;bd[s]=".PpMD"[x];if((x==1||x==2)&&(s%R==0||s%R==R-1)){ok=false;break;}}if(!ok)continue;
   int pM=0,pD=0,mM=0,mD=0,f=0;double w=1;for(int s=0;s<n;s++){char h=bd[s];pM+=h=='P';pD+=h=='p';if(h=='M'){mM++;w*=((s/R+s%R-bf-br)&1)?1/M.x:M.x;}if(h=='D'){mD++;w*=((s/R+s%R-af-ar)&1)?1/D.x:D.x;}}
   for(int x=0;x<F;x++){int u=0;for(int y=0;y<R;y++){char h=bd[x*R+y];if(h=='P')u++;else if(h=='p'&&u){u--;f++;}}}
   auto at=[&](int x,int y)->char{return x<0||y<0||x>=F||y>=R?0:bd[x*R+y];};
   if(at(af-1,ar+1)=='p'||at(af+1,ar+1)=='p')continue;
   int no=0,ng=0,nh=0,pc=(at(bf-1,br-1)=='P')+(at(bf+1,br-1)=='P');if(pc>1)continue;
   for(int i=0;i<8;i++){for(int k=1;;k++){char h=at(af+k*KD8[i][0],ar+k*KD8[i][1]);if(!h)break;if(h!='.'){if(h=='D')w*=i<4?D.o:D.g;break;}}
     for(int k=1;k<=DK;k++){char h=at(bf+k*KD8[i][0],br+k*KD8[i][1]);if(!h)break;if(h!='.'){if(h=='M')(i<4?no:ng)++;break;}}}
   for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)if(abs(x*y)==2){if(at(af+x,ar+y)=='D')w*=D.h;if(at(bf+x,br+y)=='M')nh++;}
   auto P=[&](int o,int g,int h){return pow(M.o,o)*pow(M.g,g)*pow(M.h,h);};array<int,6> k{0,pM,pD,f,mM,mD};
   if(pc){k[0]=SP;B[k]+=w*P(no,ng,nh);}else{B[k]+=w*P(no,ng,nh);if(no){k[0]=SO;B[k]+=w*no*P(no-1,ng,nh);}if(ng){k[0]=SG;B[k]+=w*ng*P(no,ng-1,nh);}if(nh){k[0]=SN;B[k]+=w*nh*P(no,ng,nh-1);}}}
  double sB=0,sD=0;for(auto&p:res)for(double x:p)sD+=x;for(auto&e:B){auto&k=e.first;int r=dp.ri(k[1],k[2],k[3],k[4]);if(r<0||k[5]>=dp.rows[r].len)continue;double x=res[k[0]][dp.rows[r].off+k[5]];sB+=e.second;worst=max(worst,fabs(x-e.second)/e.second);}
  worst=max(worst,fabs(sB-sD)/sB);}
 printf("board %dx%d DK=%d pairs tested %d  max relative difference %.2e  (cells %d)\n",F,R,DK,(cnt+step-1)/step,worst,dp.ncell);}
