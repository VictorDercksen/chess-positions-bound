// Monte Carlo over coloured shapes on 8x8, straight from the definitions: estimates (1) the one-term bound that the DP computes,
// (2) the exact number of plain positions with Inv, K and L1, (3) the part of (1) from shapes without any lettering.
#include "kauto.hpp"
#include "side.h"
#include "dray.h"
static const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
int main(int c,char**v){long N=atol(v[1]);ifstream f("mctab2.txt");int CAP,DK,nD,nM;double dpv;f>>CAP>>DK>>nD>>nM>>dpv;vector<array<double,3>> wD(nD),wM(nM);for(auto&w:wD)for(double&x:w)f>>x;for(auto&w:wM)for(double&x:w)f>>x;
 auto rd_=[&](int n){vector<vector<double>> C(n,vector<double>(144));for(auto&t:C)for(double&x:t)f>>x;return C;};auto CD=rd_(nD),C0=rd_(nM),CN=rd_(nM);vector<double> H(9*9*256);double sH=0;for(double&x:H)f>>x,sH+=x;
 vector<double> q(H.size());for(size_t i=0;i<H.size();i++)q[i]=H[i]>0?H[i]+1e-4*sH/H.size():0;mt19937_64 g(atoi(v[2]));discrete_distribution<int> dd(q.begin(),q.end());double sq=0;for(double x:q)sq+=x;
 KAuto K(1,max(CAP,1),true);Side S;auto lC=[](int n,int k){return lgamma(n+1.)-lgamma(k+1.)-lgamma(n-k+1.);};
 long viol=0;double s1=0,s2=0,z1=0,z2=0,e1=0,e2=0,d1=0,d2=0;
 for(long t=0;t<N;t++){int i=dd(g);int a=i/2304,b=i/256%9,m=i/16%16,d=i%16;double lw=log(64.*64.)+lC(48,a)+lC(48-a,b)+lC(62-a-b,m)+lC(62-a-b-m,d);
  int km=g()%64,kd=g()%64;char B[64];memset(B,'.',64);int fm=km>>3,rm=km&7,fd=kd>>3,rd=kd&7;if(max(abs(fm-fd),abs(rm-rd))<=1)continue; // squares: file*8+rank
  bool bad=false;auto put=[&](int n,char ch,bool pw){while(n){int s=g()%64;if(pw&&((s&7)==0||(s&7)==7))continue;if(B[s]!='.')continue;B[s]=ch;n--;}};put(a,'P',true);put(b,'p',true);if(B[km]!='.'||B[kd]!='.')continue;B[km]='K';B[kd]='k';put(m,'M',false);put(d,'D',false);
  auto at=[&](int x,int y)->char{return x<0||y<0||x>7||y>7?0:B[x*8+y];};if(at(fm-1,rm+1)=='p'||at(fm+1,rm+1)=='p')continue;
  int w[8],fc=0;for(int x=0;x<8;x++){w[x]=1;int u=0;for(int y=0;y<8;y++){char h=B[x*8+y];if(h=='P')w[x]=2*w[x]+1,u++;else if(h=='p'){w[x]*=2;if(u)u--,fc++;}}}
  if(CAP&&2+a+b+m+d+K.eval(w)>32)continue;int cap=40+fc-(2+a+b+m+d)-a-b;if(cap<0)continue;
  int cd[64]={0},cm[64]={0};int nf[3]={0,0,0};vector<int> I;vector<Item> it;
  for(int k=0;k<8;k++){for(int j=1;;j++){char h=at(fm+j*DX[k],rm+j*DY[k]);if(!h)break;if(h!='.'){if(h=='D')cd[(fm+j*DX[k])*8+rm+j*DY[k]]=k<4?1:2,nf[k<4?0:1]++;break;}}
   if(at(fm+NX[k],rm+NY[k])=='D')cd[(fm+NX[k])*8+rm+NY[k]]=3,nf[2]++;
   for(int j=1;j<=DK;j++){char h=at(fd+j*DX[k],rd+j*DY[k]);if(!h)break;if(h!='.'){if(h=='M'){int s=(fd+j*DX[k])*8+rd+j*DY[k];cm[s]=k<4?1:2;I.push_back(s);it.push_back({0,DX[k],DY[k],j>1,'Q'});}break;}}
   if(at(fd+NX[k],rd+NY[k])=='M'){int s=(fd+NX[k])*8+rd+NY[k];cm[s]=3;I.push_back(s);it.push_back({1,NX[k],NY[k],false,'N'});}}
  int pc=(at(fd-1,rd-1)=='P')+(at(fd+1,rd-1)=='P');Cls vd{},vm{};for(int s=0;s<64;s++){if(B[s]=='D')vd[2*cd[s]+((s/8+s%8+fm+rm)&1)]++;if(B[s]=='M')vm[2*cm[s]+((s/8+s%8+fd+rd)&1)]++;}
  double BD[9]={0},BM[9]={0},WM[9]={0},WX[9]={0};Cum WD=S.get(vd);for(int t=0;t<nD;t++){double X=pow(wD[t][0],nf[0])*pow(wD[t][1],nf[1])*pow(wD[t][2],nf[2]);for(int e=0;e<9;e++)BD[e]+=X*CD[t][d*9+e];}
  auto par=[&](int s){return (s/8+s%8+fd+rd)&1;};auto let=[&](int s)->string{return cm[s]==1?"RQ":cm[s]==2?"BQ":"N";};auto frc=[&](Cls y,char L,int s){int p=par(s);y[L=='N'?11:L=='B'?12+p:L=='R'?14:15]++;return y;};
  for(int t=0;t<nM;t++){double all=1;for(int s:I)all*=wM[t][cm[s]-1];double u0=pc<=1?all:0,uN=0;if(!pc)for(int s:I){if(cm[s]==3)uN+=all/wM[t][2];else u0+=.5*all/wM[t][cm[s]-1];}for(int e=0;e<9;e++)BM[e]+=u0*C0[t][m*9+e]+uN*CN[t][m*9+e];}
  if(pc<=1){Cum x=S.get(vm);for(int e=0;e<9;e++)WM[e]+=x[e];}
  if(pc==0)for(int s:I){int p=par(s),kk=cm[s];Cls y=vm;y[2*kk+p]--;y[kk==1?8:kk==2?9+p:11]++;Cum x=S.get(y);for(int e=0;e<9;e++)WM[e]+=x[e];}
  {int rr=rd;if(pc==0)for(size_t i=0;i<I.size();i++)for(size_t j=i+1;j<I.size();j++){Cls y=vm;y[2*cm[I[i]]+par(I[i])]--;y[2*cm[I[j]]+par(I[j])]--;for(char L:let(I[i]))for(char G:let(I[j])){Item a_=it[i],b_=it[j];a_.L=L;b_.L=G;if(okDouble(fd,rr,a_,b_)){Cum x=S.get(frc(frc(y,L,I[i]),G,I[j]));for(int e=0;e<9;e++)WX[e]+=x[e];}}}
   if(pc==1)for(size_t i=0;i<I.size();i++){Cls y=vm;y[2*cm[I[i]]+par(I[i])]--;Item P_{2,at(fd-1,rd-1)=='P'?-1:1,-1,false,'P'};for(char L:let(I[i])){Item a_=it[i];a_.L=L;if(okDouble(fd,rr,a_,P_)){Cum x=S.get(frc(y,L,I[i]));for(int e=0;e<9;e++)WX[e]+=x[e];}}}}
  double tb=0,te=0,tx=0;for(int e=0;e<=8-a;e++){int l=min(8-b,cap-e);if(l<0)break;tb+=(BM[e]-(e?BM[e-1]:0))*BD[l];te+=(WM[e]-(e?WM[e-1]:0))*WD[l];tx+=(WX[e]-(e?WX[e-1]:0))*WD[l];}
  if(tb<te*(1-1e-9))viol++;
  double z=2*exp(lw)*sq/q[i];s1+=z*tb;s2+=z*z*tb*tb;d1+=z*tx;d2+=z*z*tx*tx;e1+=z*te;e2+=z*z*te*te;if(te==0)z1+=z*tb,z2+=z*z*tb*tb;}
 auto P=[&](const char*n,double x,double y){printf("%s %.4e +- %.1e\n",n,x/N,1.96*sqrt(y/N-x/N*x/N)/sqrt(N));};printf("DP value %.5e\n",dpv);P("MC of the bound       ",s1,s2);P("MC of the exact set   ",e1,e2);P("exact set, allowed double checks",d1,d2);P("bound, empty shapes   ",z1,z2);printf("shapes with bound below the exact number: %ld\n",viol);}
