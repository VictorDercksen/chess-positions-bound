// intermediate bounds. mode B2: colours of v' (kd classes) exact with c1 = dark, colours of km-flagged squares worst case per side, Fd exact and maximised at the end
// mode B1: also v' worst case.
#include "exact.hpp"
struct Mid{Ex&X; typedef double T; vector<T> Mt[2],Dt; int mode; // Mt[pc][v'][r][xd][xl][E], r = squares of v given to M, worst colours ; Dt[v][s2 or (ud,ul)...]
 // Dt2[v][yd][yl][e] : worst over orth split and c0 (h light/dark) ; yd,yl = known-colour squares of D
 Mid(Ex&X):X(X){for(int pc=0;pc<2;pc++){Mt[pc].assign((size_t)225*17*256*9,0);for(int v=0;v<225;v++)for(int r=0;r<16;r++)for(int d=0;d<16;d++)for(int l=0;d+l+r<16;l++){T*o=&Mt[pc][im(v,r,d,l)];for(int q=0;q<=r;q++){const T*m=&X.M[pc][Ex::im(v,d+q,l+r-q,0)];for(int e=0;e<9;e++)o[e]=max(o[e],m[e]);}}}
  Dt.assign((size_t)225*256*9,0);vector<T> cu=X.D;for(size_t i=0;i<cu.size();i+=9)for(int e=1;e<9;e++)cu[i+e]+=cu[i+e-1];
  for(int o=0;o<5;o++)for(int g=0;g<5;g++)for(int h=0;h<9;h++)for(int d=0;d<16;d++)for(int l=0;d+l<16;l++){T*t=&Dt[Ex::im(o*45+g*9+h,d,l,0)];for(int a=0;a<=o;a++)for(int f=0;f<2;f++){const T*m=&cu[Ex::im(X.oid[a][o-a]*45+g*9+h,f?l:d,f?d:l,0)];for(int e=0;e<9;e++)t[e]=max(t[e],m[e]);}for(int e=8;e>0;e--)t[e]-=t[e-1];}}
 static size_t im(int v,int r,int d,int l){return ((((size_t)v*17+r)*16+d)*16+l)*9;}
 // v' split list with c1 dark: o',h' light, g' dark
 T eval(array<int,3>x,array<int,3>y,int pc,int Fd,int Fl,int a,int b,int cap,int n){auto&C=X.C;int eb=min(8-b,cap),Em[9];for(int e=0;e<=eb;e++)Em[e]=min(8-a,cap-e);T tot=0;int q=y[0]+y[1]+y[2];
  // aggregate D over j by |j|
  static vector<T> Q;Q.assign(17*256*9,0);for(int i=0;i<=y[0];i++)for(int j=0;j<=y[1];j++)for(int l=0;l<=y[2];l++){int J=i+j+l;if(J>15)continue;T c=C[y[0]][i]*C[y[1]][j]*C[y[2]][l];const T*d=&Dt[Ex::im(i*45+j*9+l,0,0,0)];T*o=&Q[(q-J)*256*9];for(int z=0;z<256*9;z++)o[z]+=c*d[z];}
  for(int i=0;i<=x[0];i++)for(int j=0;j<=x[1];j++)for(int l=0;l<=x[2];l++){int s=i+j+l;if(s>15)continue;T c=C[x[0]][i]*C[x[1]][j]*C[x[2]][l];int ud=x[1]-j,ul=x[0]-i+x[2]-l,vi=i*45+j*9+l;
   for(int r=0;r<=q&&r+s<16;r++)for(int fd=0;fd<=Fd;fd++)for(int fl=0;fl<=Fl;fl++){int k=s+r+fd+fl;if(k>15)break;int Dd=Fd-fd+ud,Dl=Fl-fl+ul;if(n-k>15||Dd>15||Dl>15)continue;const T*m=&Mt[pc][im(vi,r,fd,fl)],*w=&Q[(r*256+Dd*16+Dl)*9];T z=0;for(int e=0;e<=eb;e++)z+=m[Em[e]]*w[e];tot+=c*C[Fd][fd]*C[Fl][fl]*z;}}
  return tot;}
};
int main(int c,char**v){double w[5];for(int i=0;i<5;i++)w[i]=atof(v[1+i]);Tab T;Ex X;X.initC();Mid Y(X);auto t0=chrono::steady_clock::now();
 vector<double> W(50625);for(int v1=0;v1<225;v1++)for(int u=0;u<225;u++){auto x=T.ogh[v1],y=T.ogh[u];W[v1*225+u]=pow(w[2],x[0]+x[1])*pow(w[3],x[2])*pow(w[0],y[0]+y[1])*pow(w[1],y[2]);}
 int n,a,b,cap;double P,sf=0,se=0;while(cin>>n>>a>>b>>cap>>P){vector<pair<double,int>> o;for(int pc=0;pc<2;pc++){T.build(n,pc);vector<double> N;T.get(a,b,cap,N);for(int j=0;j<50625;j++)if(N[j]>0)o.push_back({N[j]/W[j]/(pc?w[4]:1),pc*50625+j});}
   sort(o.rbegin(),o.rend());double best=0;string arg;int k=0;for(;k<(int)o.size()&&o[k].first>best;k++){int pc=o[k].second/50625,j=o[k].second%50625;auto x=T.ogh[j/225],y=T.ogh[j%225];int F=n-T.sz[j/225]-T.sz[j%225];double ww=W[j]*(pc?w[4]:1);
     for(int Fd=0;Fd<=F;Fd++){double r=Y.eval(x,y,pc,Fd,F-Fd,a,b,cap,n)/ww;if(r>best){best=r;char s[99];sprintf(s,"pc%d %d%d%d %d%d%d F %d+%d",pc,x[0],x[1],x[2],y[0],y[1],y[2],Fd,F-Fd);arg=s;}}}
   sf+=4*P*o[0].first;se+=4*P*best;printf("%d %d %d %d  free %.5e mid %.5e ratio %.4f cand %d  %s  cum %.5e %.5e t=%.0f\n",n,a,b,cap,o[0].first,best,o[0].first/best,k,arg.c_str(),sf,se,chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);}}
