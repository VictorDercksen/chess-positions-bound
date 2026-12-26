#pragma once
#include <bits/stdc++.h>
using namespace std;
// Number of ways to put officers (N,B,R,Q) on labelled squares by class; cumulative in excess e<=E, E=0..8.
// classes: 0 Fd 1 Fl (all) ; 2 Od 3 Ol (no R,Q); 4 Gd 5 Gl (no B,Q); 6 Hd 7 Hl (no N);
// forced: 8 {R,Q}; 9 {B,Q} dark; 10 {B,Q} light; 11 {N}; 12 {B} dark 13 {B} light 14 {R} 15{Q}(not used)
typedef array<double,9> Cum; typedef array<unsigned char,16> Cls;
struct Side{ typedef array<double,648> V; static int id(int q,int r,int n,int d,int l,int e){return ((((q*3+r)*3+n)*2+d)*2+l)*9+e;}
 unordered_map<unsigned long long,Cum> memo;
 static unsigned long long key(const Cls&c){unsigned long long k=0;for(int i=0;i<16;i++)k|=(unsigned long long)c[i]<<(4*i);return k;}
 static V start(){V v;v.fill(0);v[0]=1;return v;}
 static V add(const V&v,int cl){V w;w.fill(0);bool dark=cl==0||cl==2||cl==4||cl==6||cl==9||cl==12;
  bool N=cl<=5||cl==11,B=(cl<=3)||cl==6||cl==7||cl==9||cl==10||cl==12||cl==13,R=cl<=1||(cl>=4&&cl<=8)||cl==14,Q=cl<=1||cl==6||cl==7||(cl>=8&&cl<=10)||cl==15;
  for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++)for(int e=0;e<9;e++){double x=v[id(q,r,n,d,l,e)];if(x==0)continue;
   if(N){if(n<2)w[id(q,r,n+1,d,l,e)]+=x;else if(e<8)w[id(q,r,n,d,l,e+1)]+=x;}
   if(R){if(r<2)w[id(q,r+1,n,d,l,e)]+=x;else if(e<8)w[id(q,r,n,d,l,e+1)]+=x;}
   if(Q){if(q<1)w[id(q+1,r,n,d,l,e)]+=x;else if(e<8)w[id(q,r,n,d,l,e+1)]+=x;}
   if(B){if(dark){if(!d)w[id(q,r,n,1,l,e)]+=x;else if(e<8)w[id(q,r,n,d,l,e+1)]+=x;}else{if(!l)w[id(q,r,n,d,1,e)]+=x;else if(e<8)w[id(q,r,n,d,l,e+1)]+=x;}}}
  return w;}
 static Cum cum(const V&v){Cum c;c.fill(0);for(int i=0;i<648;i++)c[i%9]+=v[i];for(int e=1;e<9;e++)c[e]+=c[e-1];return c;}
 const Cum& get(const Cls&c){auto k=key(c);auto it=memo.find(k);if(it!=memo.end())return it->second;V v=start();for(int i=0;i<16;i++)for(int j=0;j<c[i];j++)v=add(v,i);return memo[k]=cum(v);}
};
