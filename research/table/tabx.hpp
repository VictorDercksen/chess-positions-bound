// Colour-free table in exact integers (unsigned 128 bit). Nbar[pc](n; v', v; a,b,cap), v' = classes at D's king, v = classes at M's king.
#pragma once
#include "side.hpp"
typedef unsigned __int128 U; typedef unsigned long long u64;
struct U256{U hi,lo;}; static inline bool le(U256 a,U256 b){return a.hi<b.hi||(a.hi==b.hi&&a.lo<=b.lo);}
static inline U256 mul(U a,U b){U a0=(u64)a,a1=a>>64,b0=(u64)b,b1=b>>64;U p00=a0*b0,p01=a0*b1,p10=a1*b0,p11=a1*b1;U m=(p00>>64)+(u64)p01+(u64)p10;return {p11+(p01>>64)+(p10>>64)+(m>>64),(m<<64)|(u64)p00};}
struct TabX{ Side<U> S; U C[40][40]; vector<array<int,3>> ogh; vector<int> sz; array<array<U,9>,225> WD[16]; vector<U> QM[2],QD; vector<vector<U>> UU;
 static int ix(int k,int v,int s,int e){return ((k*225+v)*17+s)*9+e;}
 TabX(){memset(C,0,sizeof C);for(int i=0;i<40;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
  for(int v=0;v<225;v++){ogh.push_back({v/45,v/9%5,v%9});sz.push_back(v/45+v/9%5+v%9);}
  for(int k=0;k<16;k++)for(int v=224;v>=0;v--)for(int e=0;e<9;e++){U x=S.CD[k][v][e]-(e?S.CD[k][v][e-1]:0);auto z=ogh[v];for(int f=0;f<3;f++){auto y=z;y[f]++;if(y[f]>(f==2?8:4)||y[0]+y[1]+y[2]>k)continue;x=max(x,WD[k][Side<U>::vi(y[0],y[1],y[2])][e]);}WD[k][v][e]=x;}
  QM[0].assign(16*225*17*9,0);QM[1]=QM[0];QD=QM[0];
  for(int v=0;v<225;v++){auto z=ogh[v];for(int i=0;i<=z[0];i++)for(int j=0;j<=z[1];j++)for(int l=0;l<=z[2];l++){U c=C[z[0]][i]*C[z[1]][j]*C[z[2]][l];int w=Side<U>::vi(i,j,l),s=i+j+l;for(int k=s;k<=15;k++)for(int e=0;e<9;e++){for(int pc=0;pc<2;pc++)QM[pc][ix(k,v,s,e)]+=c*S.CM[pc][k][w][e];QD[ix(k,v,sz[v]-s,e)]+=c*WD[k][w][e];}}}}
 void build(int n,int pc){UU.assign(81,vector<U>(50625,0));for(int v1=0;v1<225;v1++)for(int v=0;v<225;v++){int F=n-sz[v1]-sz[v];if(F<0)continue;U X[9][9];memset(X,0,sizeof X);
   for(int k=max(0,n-15);k<=min(15,n);k++)for(int r=0;r<=sz[v]&&r<=k;r++){const U*d=&QD[ix(n-k,v,r,0)];bool nz=false;for(int e=0;e<9;e++)nz|=d[e]!=0;if(!nz)continue;U a[9]={0};bool any=false;for(int s=max(0,k-r-F);s<=sz[v1]&&s+r<=k;s++){U c=C[F][k-s-r];const U*q=&QM[pc][ix(k,v1,s,0)];for(int e=0;e<9;e++)a[e]+=c*q[e];any=true;}
     if(any)for(int e=0;e<9;e++)if(d[e]!=0)for(int E=0;E<9;E++)X[E][e]+=a[E]*d[e];}
   for(int i=0;i<81;i++)UU[i][v1*225+v]=X[i/9][i%9];}}
 void get(int a,int b,int cap,vector<U>&N){N.assign(50625,0);for(int e=0;e<=min(8-b,cap);e++){const U*u=&UU[min(8-a,cap-e)*9+e][0];for(int i=0;i<50625;i++)N[i]+=u[i];}}
};
static string str(U x){if(!x)return "0";string s;while(x){s+=char('0'+(int)(x%10));x/=10;}reverse(s.begin(),s.end());return s;}
