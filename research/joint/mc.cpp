// Monte Carlo over coloured shapes on 8x8, straight from the definitions: estimates (1) the one-term bound that the DP computes,
// (2) the exact number of plain positions with Inv, K and L1, (3) the part of (1) from shapes without any lettering.
#include "kauto.hpp"
#include "side.h"
static const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
int main(int c,char**v){long N=atol(v[1]);ifstream f("mctab.txt");int CAP;double wD[3],wM[3],dpv;f>>CAP;for(double&x:wD)f>>x;for(double&x:wM)f>>x;f>>dpv;vector<vector<double>> C(5,vector<double>(144));for(auto&t:C)for(double&x:t)f>>x;vector<double> H(9*9*256);double sH=0;for(double&x:H)f>>x,sH+=x;
 vector<double> q(H.size());for(size_t i=0;i<H.size();i++)q[i]=H[i]>0?H[i]+1e-4*sH/H.size():0;mt19937_64 g(atoi(v[2]));discrete_distribution<int> dd(q.begin(),q.end());double sq=0;for(double x:q)sq+=x;
 KAuto K(1,max(CAP,1),true);Side S;auto lC=[](int n,int k){return lgamma(n+1.)-lgamma(k+1.)-lgamma(n-k+1.);};
 double s1=0,s2=0,z1=0,z2=0,e1=0,e2=0;
 for(long t=0;t<N;t++){int i=dd(g);int a=i/2304,b=i/256%9,m=i/16%16,d=i%16;double lw=log(64.*64.)+lC(48,a)+lC(48-a,b)+lC(62-a-b,m)+lC(62-a-b-m,d);
  int km=g()%64,kd=g()%64;char B[64];memset(B,'.',64);int fm=km>>3,rm=km&7,fd=kd>>3,rd=kd&7;if(max(abs(fm-fd),abs(rm-rd))<=1)continue; // squares: file*8+rank
  bool bad=false;auto put=[&](int n,char ch,bool pw){while(n){int s=g()%64;if(pw&&((s&7)==0||(s&7)==7))continue;if(B[s]!='.')continue;B[s]=ch;n--;}};put(a,'P',true);put(b,'p',true);if(B[km]!='.'||B[kd]!='.')continue;B[km]='K';B[kd]='k';put(m,'M',false);put(d,'D',false);
  auto at=[&](int x,int y)->char{return x<0||y<0||x>7||y>7?0:B[x*8+y];};if(at(fm-1,rm+1)=='p'||at(fm+1,rm+1)=='p')continue;
  int w[8],fc=0;for(int x=0;x<8;x++){w[x]=1;int u=0;for(int y=0;y<8;y++){char h=B[x*8+y];if(h=='P')w[x]=2*w[x]+1,u++;else if(h=='p'){w[x]*=2;if(u)u--,fc++;}}}
  if(CAP&&2+a+b+m+d+K.eval(w)>32)continue;int cap=40+fc-(2+a+b+m+d)-a-b;if(cap<0)continue;
  int cd[64]={0},cm[64]={0};int no=0;double X=1;vector<int> I;
  for(int k=0;k<8;k++){for(int j=1;;j++){char h=at(fm+j*DX[k],rm+j*DY[k]);if(!h)break;if(h!='.'){if(h=='D')cd[(fm+j*DX[k])*8+rm+j*DY[k]]=k<4?1:2,X*=wD[k<4?0:1];break;}}
   if(at(fm+NX[k],rm+NY[k])=='D')cd[(fm+NX[k])*8+rm+NY[k]]=3,X*=wD[2];
   if(at(fd+DX[k],rd+DY[k])=='M'){int s=(fd+DX[k])*8+rd+DY[k];cm[s]=k<4?1:2;I.push_back(s);}if(at(fd+NX[k],rd+NY[k])=='M'){int s=(fd+NX[k])*8+rd+NY[k];cm[s]=3;I.push_back(s);}}
  int pc=(at(fd-1,rd-1)=='P')+(at(fd+1,rd-1)=='P');Cls vd{},vm{};for(int s=0;s<64;s++){if(B[s]=='D')vd[2*cd[s]+((s/8+s%8+fm+rm)&1)]++;if(B[s]=='M')vm[2*cm[s]+((s/8+s%8+fd+rd)&1)]++;}
  double BD[9],BM[9],WM[9]={0};Cum WD=S.get(vd);for(int e=0;e<9;e++)BD[e]=X*C[0][d*9+e],BM[e]=0;double all=1;for(int s:I)all*=wM[cm[s]-1];
  if(pc<=1){Cum x=S.get(vm);for(int e=0;e<9;e++)WM[e]+=x[e],BM[e]+=all*C[1][m*9+e];}
  if(pc==0)for(int s:I){int p=(s/8+s%8+fd+rd)&1,kk=cm[s];Cls y=vm;y[2*kk+p]--;y[kk==1?8:kk==2?9+p:11]++;Cum x=S.get(y);for(int e=0;e<9;e++)WM[e]+=x[e],BM[e]+=all/wM[kk-1]*C[1+kk][m*9+e];}
  double tb=0,te=0;for(int e=0;e<=8-a;e++){int l=min(8-b,cap-e);if(l<0)break;tb+=(BM[e]-(e?BM[e-1]:0))*BD[l];te+=(WM[e]-(e?WM[e-1]:0))*WD[l];}
  double z=2*exp(lw)*sq/q[i];s1+=z*tb;s2+=z*z*tb*tb;e1+=z*te;e2+=z*z*te*te;if(te==0)z1+=z*tb,z2+=z*z*tb*tb;}
 auto P=[&](const char*n,double x,double y){printf("%s %.4e +- %.1e\n",n,x/N,1.96*sqrt(y/N-x/N*x/N)/sqrt(N));};printf("DP value %.5e\n",dpv);P("MC of the bound       ",s1,s2);P("MC of the exact set   ",e1,e2);P("bound, empty shapes   ",z1,z2);}
