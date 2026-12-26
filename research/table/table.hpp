// Nbar[pc](n; v' = classes at D's king, v = classes at M's king; a,b,cap): colour-free upper bound of N(u), all class vectors with p+q<=n
#pragma once
#include "side.hpp"
struct Tab{ typedef double T; Side<T> S; T C[40][40]; vector<array<int,3>> ogh; vector<int> sz; 
 array<array<T,9>,225> WD[16]; // increments of D, raised so that they do not grow when a flag is added (needed for the exchange step)
 vector<T> QM[2],QD; // QM[pc][k][v'][s][E] cumulative ; QD[k][v][r][e] increments, r = flagged squares that go to M
 static int ix(int k,int v,int s,int e){return ((k*225+v)*17+s)*9+e;}
 Tab(){memset(C,0,sizeof C);for(int i=0;i<40;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
  for(int v=0;v<225;v++){ogh.push_back({v/45,v/9%5,v%9});sz.push_back(v/45+v/9%5+v%9);}
  for(int k=0;k<16;k++)for(int v=224;v>=0;v--)for(int e=0;e<9;e++){T x=S.CD[k][v][e]-(e?S.CD[k][v][e-1]:0);auto z=ogh[v];for(int f=0;f<3;f++){auto y=z;y[f]++;if(y[f]>(f==2?8:4)||y[0]+y[1]+y[2]>k)continue;x=max(x,WD[k][Side<T>::vi(y[0],y[1],y[2])][e]);}WD[k][v][e]=x;}
  QM[0].assign(16*225*17*9,0);QM[1]=QM[0];QD=QM[0];
  for(int v=0;v<225;v++){auto z=ogh[v];for(int i=0;i<=z[0];i++)for(int j=0;j<=z[1];j++)for(int l=0;l<=z[2];l++){T c=C[z[0]][i]*C[z[1]][j]*C[z[2]][l];int w=Side<T>::vi(i,j,l),s=i+j+l;
    for(int k=s;k<=15;k++)for(int e=0;e<9;e++){for(int pc=0;pc<2;pc++)QM[pc][ix(k,v,s,e)]+=c*S.CM[pc][k][w][e];QD[ix(k,v,sz[v]-s,e)]+=c*WD[k][w][e];}}}}
 // U[E*9+e][v'*225+v]
 vector<vector<T>> U;
 void build(int n,int pc){U.assign(81,vector<T>(50625,0));
  for(int v1=0;v1<225;v1++)for(int v=0;v<225;v++){int F=n-sz[v1]-sz[v];if(F<0)continue;int id=v1*225+v;T X[9][9];memset(X,0,sizeof X);
   for(int k=max(0,n-15);k<=min(15,n);k++)for(int r=0;r<=sz[v]&&r<=k;r++){T a[9]={0};bool any=false;for(int s=max(0,k-r-F);s<=sz[v1]&&s+r<=k;s++){T c=C[F][k-s-r];const T*q=&QM[pc][ix(k,v1,s,0)];for(int e=0;e<9;e++)a[e]+=c*q[e];any=true;}
     if(!any)continue;const T*d=&QD[ix(n-k,v,r,0)];for(int e=0;e<9;e++)if(d[e]!=0)for(int E=0;E<9;E++)X[E][e]+=a[E]*d[e];}
   for(int i=0;i<81;i++)U[i][id]=X[i/9][i%9];}}
 void get(int a,int b,int cap,vector<T>&N){N.assign(50625,0);for(int e=0;e<=min(8-b,cap);e++){const T*u=&U[min(8-a,cap-e)*9+e][0];for(int i=0;i<50625;i++)N[i]+=u[i];}}
};
