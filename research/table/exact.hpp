// exact N(u) for class vectors with real square colours and no doubly flagged square
#pragma once
#include "table.hpp"
struct Ex{ typedef Side<double> S; typedef double T; 
 vector<T> M[2],D; // M[pc][v'][Md][Ml][E] (o',h' light, g' dark) cumulative ; D[(od,ol),g,h][Dd][Dl][e] increments (h light)
 int oid[5][5]; static int im(int v,int d,int l,int E){return ((v*16+d)*16+l)*9+E;}
 static void cum(const S::V&v,T*o){T c[9]={0};for(int i=0;i<72*9*2;i++)c[i/2%9]+=v[i];for(int e=1;e<9;e++)c[e]+=c[e-1];memcpy(o,c,72);}
 Ex(){int z=0;for(int a=0;a<5;a++)for(int b=0;a+b<5;b++)oid[a][b]=z++;M[0].assign(225*256*9,0);M[1]=M[0];D.assign(15*45*256*9,0);
  auto fr=[&](const S::V&v,int k,int mode,T*o,bool inc){S::V a=v;for(int fd=0;k+fd<=15;fd++){S::V b=a;for(int fl=0;k+fd+fl<=15;fl++){T*q=o+(fd*16+fl)*9;cum(b,q);if(inc)for(int e=8;e>0;e--)q[e]-=q[e-1];b=S::add(b,0,0,mode);}a=S::add(a,1,0,mode);}};
  auto rep=[&](S::V u,int c,int dark,int fl,int mode){for(int i=0;i<c;i++)u=S::add(u,dark,fl,mode);return u;};
  for(int mode=0;mode<2;mode++)for(int o=0;o<5;o++)for(int g=0;g<5;g++)for(int h=0;h<9&&o+g+h<16;h++)fr(rep(rep(rep(S::start(),o,0,1,mode),g,1,2,mode),h,0,3,mode),o+g+h,mode,&M[1-mode][im(S::vi(o,g,h),0,0,0)],false);
  for(int a=0;a<5;a++)for(int b=0;a+b<5;b++)for(int g=0;g<5;g++)for(int h=0;h<9&&a+b+g+h<16;h++)fr(rep(rep(rep(rep(S::start(),a,1,1,0),b,0,1,0),g,1,2,0),h,0,3,0),a+b+g+h,0,&D[im(oid[a][b]*45+g*9+h,0,0,0)],true);}
 // v'=(x0,x1,x2), same: c1==c0(dark)
 T C[40][40];
 void initC(){memset(C,0,sizeof C);for(int i=0;i<40;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}}
 struct Pre{int same;vector<array<int,3>> u; vector<vector<T>> q;}; // u=(ud,ul,|i|), q[Md*16+Ml][E] over v' split
 Pre pre(array<int,3> x,int pc,int same){Pre P;P.same=same;map<array<int,3>,int> id;for(int i=0;i<=x[0];i++)for(int j=0;j<=x[1];j++)for(int l=0;l<=x[2];l++){int s=i+j+l;if(s>15)continue;int a=x[0]-i+x[2]-l,b=x[1]-j;array<int,3> k=same?array<int,3>{b,a,s}:array<int,3>{a,b,s};
   auto it=id.find(k);if(it==id.end()){it=id.emplace(k,(int)P.u.size()).first;P.u.push_back(k);P.q.push_back(vector<T>(256*9,0));}T c=C[x[0]][i]*C[x[1]][j]*C[x[2]][l];auto&q=P.q[it->second];const T*m=&M[pc][im(S::vi(i,j,l),0,0,0)];
   for(int d=0;d<16;d++)for(int e=0;d+e+s<16;e++){const T*z=m+(same?d*16+e:e*16+d)*9;for(int E=0;E<9;E++)q[(d*16+e)*9+E]+=c*z[E];}}return P;}
 T eval(const Pre&P,int od,int ol,int g,int h,int Fd,int Fl,int n,int a,int b,int cap){T tot=0;int eb=min(8-b,cap);int Em[9];for(int e=0;e<=eb;e++)Em[e]=min(8-a,cap-e);
  for(int jo=0;jo<=od;jo++)for(int jl=0;jl<=ol;jl++)for(int jg=0;jg<=g;jg++)for(int jh=0;jh<=h;jh++){int J=jo+jl+jg+jh;if(J>15)continue;T c=C[od][jo]*C[ol][jl]*C[g][jg]*C[h][jh];int td=od-jo+g-jg,tl=ol-jl+h-jh;const T*d0=&D[im(oid[jo][jl]*45+jg*9+jh,0,0,0)];
   for(size_t z=0;z<P.u.size();z++){auto&u=P.u[z];const T*q=&P.q[z][0];for(int fd=0;fd<=Fd;fd++){int Md=td+fd,Dd=Fd-fd+u[0];if(Md>15||Dd>15)continue;for(int fl=max(0,J+Dd+Fl+u[1]-15);fl<=Fl;fl++){int Ml=tl+fl,Dl=Fl-fl+u[1];if(Md+Ml+u[2]>15)break;const T*m=q+(Md*16+Ml)*9,*w=d0+(Dd*16+Dl)*9;T s=0;for(int e=0;e<=eb;e++)s+=m[Em[e]]*w[e];tot+=c*C[Fd][fd]*C[Fl][fl]*s;}}}}
  return tot;}
};
