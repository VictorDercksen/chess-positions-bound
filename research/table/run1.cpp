#include "table.hpp"
// run1 w_line w_kn w_adj w_kd2 w_pawn < tuples("n a b cap P") : c per tuple and the sum
int main(int c,char**v){double w[5];for(int i=0;i<5;i++)w[i]=atof(v[1+i]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 Tab T;fprintf(stderr,"side tables %.1fs\n",el());struct Tu{int a,b,cap;double P;};vector<vector<Tu>> tu(31);int n,a,b,cap;double P;while(cin>>n>>a>>b>>cap>>P)tu[n].push_back({a,b,cap,P});
 vector<double> W(50625);for(int v1=0;v1<225;v1++)for(int u=0;u<225;u++){auto x=T.ogh[v1],y=T.ogh[u];W[v1*225+u]=pow(w[2],x[0]+x[1])*pow(w[3],x[2])*pow(w[0],y[0]+y[1])*pow(w[1],y[2]);}
 vector<double> W2(50625);for(int v1=0;v1<225;v1++)for(int u=0;u<225;u++){auto x=T.ogh[v1];int j=T.sz[u];double m=1;for(int d=0;d<=min(8,j);d++){int o=min(d,8-x[0]-x[1]),h=min(d-o,8-x[2]);m=min(m,min(pow(w[2],o)*pow(w[3],h),1.));}W2[v1*225+u]=m;}
 double tot=0,totb=0;for(int n=0;n<=30;n++){if(tu[n].empty())continue;vector<vector<double>> cc(2,vector<double>(tu[n].size()));vector<array<int,2>> am(tu[n].size());vector<double> N;long nb=0;
  for(int pc=0;pc<2;pc++){T.build(n,pc);for(size_t i=0;i<tu[n].size();i++){auto&t=tu[n][i];T.get(t.a,t.b,t.cap,N);double m=0;int j0=0;double mb=0;for(int j=0;j<50625;j++){double x=N[j]/W[j];if(x>m)m=x,j0=j;if(T.sz[j/225]+T.sz[j%225]==n)mb=max(mb,x/W2[j]);}if(mb>m)nb++,m=mb;cc[pc][i]=pc?m/w[4]:m;am[i][pc]=j0;}}
  double s=0;for(size_t i=0;i<tu[n].size();i++){auto&t=tu[n][i];double m=max(cc[0][i],cc[1][i]);s+=4*m*t.P;auto x=T.ogh[am[i][0]/225],y=T.ogh[am[i][0]%225],z=T.ogh[am[i][1]/225],u=T.ogh[am[i][1]%225];
    printf("%d %d %d %d %.17g %.17g %.6e  %d%d%d %d%d%d  %d%d%d %d%d%d\n",n,t.a,t.b,t.cap,cc[0][i],cc[1][i],4*m*t.P,x[0],x[1],x[2],y[0],y[1],y[2],z[0],z[1],z[2],u[0],u[1],u[2]);}
  tot+=s;fprintf(stderr,"n %d: %zu tuples, part %.5e, %.1fs, boundary decides %ld\n",n,tu[n].size(),s,el(),nb);}
 fprintf(stderr,"TOTAL %.6e\n",tot);}
