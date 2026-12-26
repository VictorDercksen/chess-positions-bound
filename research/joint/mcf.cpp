// Monte Carlo over coloured shapes on 8x8, straight from the definitions: estimates (1) the one-term bound that the DP computes,
// (2) the exact number of plain positions with Inv, K and L1, (3) the part of (1) from shapes without any lettering.
#include "kauto.hpp"
#include "side.h"
static const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
int main(int c,char**v){long N=atol(v[1]);ifstream f("mctab.txt");int CAP;double wD[3],wM[3],dpv;f>>CAP;for(double&x:wD)f>>x;for(double&x:wM)f>>x;f>>dpv;vector<vector<double>> C(5,vector<double>(144));for(auto&t:C)for(double&x:t)f>>x;vector<double> H(9*9*256);double sH=0;for(double&x:H)f>>x,sH+=x;
 vector<double> q(H.size());for(size_t i=0;i<H.size();i++)q[i]=H[i]>0?H[i]+1e-4*sH/H.size():0;mt19937_64 g(atoi(v[2]));discrete_distribution<int> dd(q.begin(),q.end());double sq=0;for(double x:q)sq+=x;
 KAuto K(1,max(CAP,1),true);Side S;auto lC=[](int n,int k){return lgamma(n+1.)-lgamma(k+1.)-lgamma(n-k+1.);};
 string b_,t_,c_,e_;while(cin>>b_>>t_>>c_>>e_){if(c_!="-"||e_!="-")continue;bool wt=t_=="w";char B[64];memset(B,'.',64);int y=7,x=0,km=0,kd=0,a=0,b=0,m=0,d=0;for(char ch:b_){if(ch=='/'){y--;x=0;continue;}if(isdigit(ch)){x+=ch-'0';continue;}int yy=wt?7-y:y;bool M=(isupper(ch)!=0)!=wt;char l=tolower(ch);int s=x*8+yy;if(l=='k'){B[s]=M?'K':'k';(M?km:kd)=s;}else if(l=='p'){B[s]=M?'P':'p';(M?a:b)++;}else{B[s]=M?'M':'D';(M?m:d)++;}x++;}
  int fm=km>>3,rm=km&7,fd=kd>>3,rd=kd&7;auto at=[&](int x,int y)->char{return x<0||y<0||x>7||y>7?0:B[x*8+y];};int fc=0;for(int x=0;x<8;x++){int u=0;for(int y=0;y<8;y++){char h=B[x*8+y];if(h=='P')u++;else if(h=='p'){if(u)u--,fc++;}}}
  int cap=40+fc-(2+a+b+m+d)-a-b;
  int cd[64]={0},cm[64]={0};int no=0;double X=1;vector<int> I;
  for(int k=0;k<8;k++){for(int j=1;;j++){char h=at(fm+j*DX[k],rm+j*DY[k]);if(!h)break;if(h!='.'){if(h=='D')cd[(fm+j*DX[k])*8+rm+j*DY[k]]=k<4?1:2,X*=wD[k<4?0:1];break;}}
   if(at(fm+NX[k],rm+NY[k])=='D')cd[(fm+NX[k])*8+rm+NY[k]]=3,X*=wD[2];
   if(at(fd+DX[k],rd+DY[k])=='M'){int s=(fd+DX[k])*8+rd+DY[k];cm[s]=k<4?1:2;I.push_back(s);}if(at(fd+NX[k],rd+NY[k])=='M'){int s=(fd+NX[k])*8+rd+NY[k];cm[s]=3;I.push_back(s);}}
  int pc=(at(fd-1,rd-1)=='P')+(at(fd+1,rd-1)=='P');Cls vd{},vm{};for(int s=0;s<64;s++){if(B[s]=='D')vd[2*cd[s]+((s/8+s%8+fm+rm)&1)]++;if(B[s]=='M')vm[2*cm[s]+((s/8+s%8+fd+rd)&1)]++;}
  double BD[9],BM[9],WM[9]={0};Cum WD=S.get(vd);for(int e=0;e<9;e++)BD[e]=X*C[0][d*9+e],BM[e]=0;double all=1;for(int s:I)all*=wM[cm[s]-1];
  if(pc<=1){Cum x=S.get(vm);for(int e=0;e<9;e++)WM[e]+=x[e],BM[e]+=all*C[1][m*9+e];}
  if(pc==0)for(int s:I){int p=(s/8+s%8+fd+rd)&1,kk=cm[s];Cls y=vm;y[2*kk+p]--;y[kk==1?8:kk==2?9+p:11]++;Cum x=S.get(y);for(int e=0;e<9;e++)WM[e]+=x[e],BM[e]+=all/wM[kk-1]*C[1+kk][m*9+e];}
  double tb=0,te=0;for(int e=0;e<=8-a;e++){int l=min(8-b,cap-e);if(l<0)break;tb+=(BM[e]-(e?BM[e-1]:0))*BD[l];te+=(WM[e]-(e?WM[e-1]:0))*WD[l];}
  printf("%.17g %.17g %.6g %d %d %d\n",tb,te,X,vm[0]+vm[1],vd[0]+vd[1],pc);}}
