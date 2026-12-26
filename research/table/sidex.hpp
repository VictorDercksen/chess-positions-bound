// Side tables with free sizes: k <= KM, excess <= EM-1 (needed for the extension step)
#pragma once
#include <bits/stdc++.h>
using namespace std;
struct SideX{ typedef double T; static const int KM=24,EM=18; typedef array<T,72*EM*2> V; vector<array<array<T,EM>,225>> CD,CM[2];
 static int id(int q,int r,int n,int d,int l){return (((q*3+r)*3+n)*2+d)*2+l;}
 static V add(const V&v,int dark,int fl,int mode){V w;w.fill(0);for(int s=0;s<72;s++){int l=s%2,d=s/2%2,n=s/4%3,r=s/12%3,q=s/36;int nx[4]={n<2?id(q,r,n+1,d,l):-1,r<2?id(q,r+1,n,d,l):-1,q<1?id(1,r,n,d,l):-1,dark?(d?-1:id(q,r,n,1,l)):(l?-1:id(q,r,n,d,1))};
   for(int e=0;e<EM;e++)for(int c=0;c<2;c++){T x=v[(s*EM+e)*2+c];if(x==0)continue;for(int L=0;L<4;L++){bool at=fl==1?(L==1||L==2):fl==2?(L==2||L==3):fl==3?L==0:false;int c2=c;if(at){if(!mode||c)continue;c2=1;}int s2=nx[L]<0?s:nx[L],e2=e+(nx[L]<0);if(e2<EM)w[(s2*EM+e2)*2+c2]+=x;}}}return w;}
 static V start(){V v;v.fill(0);v[0]=1;return v;}
 static void acc(const V&v,T*o){T c[EM]={0};for(int i=0;i<72*EM*2;i++)c[i/2%EM]+=v[i];for(int e=1;e<EM;e++)c[e]+=c[e-1];for(int e=0;e<EM;e++)o[e]=max(o[e],c[e]);}
 void frees(const V&v,int k,int mode,vector<array<array<T,EM>,225>>&C,int idx){V a=v;for(int fd=0;k+fd<=KM;fd++){V b=a;for(int fl=0;k+fd+fl<=KM;fl++){acc(b,C[k+fd+fl][idx].data());b=add(b,0,0,mode);}a=add(a,1,0,mode);}}
 SideX(){array<array<T,EM>,225> z;for(auto&x:z)x.fill(0);CD.assign(KM+1,z);CM[0]=CM[1]=CD;auto rep=[&](V u,int c,int dk,int fl,int m){while(c-->0)u=add(u,dk,fl,m);return u;};
  for(int g=0;g<5;g++)for(int h=0;h<9;h++){V vh=rep(rep(start(),g,1,2,0),h,0,3,0);for(int od=0;od<5;od++)for(int ol=0;od+ol<5;ol++)frees(rep(rep(vh,od,1,1,0),ol,0,1,0),g+h+od+ol,0,CD,(od+ol)*45+g*9+h);}
  for(int m=0;m<2;m++)for(int o=0;o<5;o++)for(int g=0;g<5;g++)for(int h=0;h<9;h++)frees(rep(rep(rep(start(),o,0,1,m),g,1,2,m),h,0,3,m),o+g+h,m,CM[1-m],o*45+g*9+h);}
};
