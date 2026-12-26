#pragma once
#include "letters.hpp"
// exact number of letterings for a shape: squares by colour s (king's colour) / opposite, types f,o,g / f,o,h
struct ExactLet{ Letters&L; vector<vector<u128>> bt; // bt[as*32+ao][E] own letters exactly excess E
 ExactLet(Letters&l):L(l),bt(1024){} 
 const vector<u128>&beta(int as,int ao){auto&v=bt[as*32+ao];if(v.empty()){v.assign(9,0);int a=as+ao;for(int bs=0;bs<=as;bs++)for(int bo=0;bo<=ao;bo++){int r=a-bs-bo;int eb=max(bs-1,0)+max(bo-1,0);if(eb>8)continue;u128 cb=L.C[as][bs]*L.C[ao][bo];for(int q=0;q<=r;q++){int e1=eb+max(q-1,0);if(e1>8)break;for(int k=0;k<=r-q;k++){int e=e1+max(k-2,0)+max(r-q-k-2,0);if(e<9)v[e]+=cb*L.C[r][q]*L.C[r-q][k];}}}}return v;}
 struct It{int q,r,n,b,k;double v;};
 vector<It> side(int f,int o,int x,bool diag){ // x: diag (no Q,B) or knight squares (no N)
  map<array<int,4>,double> m; for(int q1=0;q1<=min(f,9);q1++)for(int q2=0;q2<=(diag?0:min(x,9-q1));q2++)for(int r1=0;r1<=min(f-q1,10);r1++)for(int r2=0;r2<=min(x-q2,10-r1);r2++){int e0=max(q1+q2-1,0)+max(r1+r2-2,0);if(e0>8)break;double w=(double)L.C[f][q1]*(double)L.C[x][q2]*(double)L.C[f-q1][r1]*(double)L.C[x-q2][r2];int ff=f-q1-r1,xx=x-q2-r2;
    for(int b1=0;b1<=min(ff,9);b1++)for(int b2=0;b2<=min(o,9-b1);b2++)for(int b3=0;b3<=(diag?0:min(xx,9-b1-b2));b3++){int b=b1+b2+b3,e1=e0+max(b-1,0);if(e1>8)break;double w2=w*(double)L.C[ff][b1]*(double)L.C[o][b2]*(double)L.C[xx][b3];int av=ff-b1+o-b2+(diag?xx:0);for(int n=0;n<=min(av,10);n++){if(e1+max(n-2,0)>8)break;m[{q1+q2,r1+r2,n,b}]+=w2*(double)L.C[av][n];}}}
  vector<It>v;for(auto&[k,x]:m)v.push_back({k[0],k[1],k[2],k[3],k[0]+k[1]+k[2]+k[3],x});return v;}
 double count(int fs,int os,int g,int fo,int oo,int h,int Ew,int Eb,int j){auto A=side(fs,os,g,true),B=side(fo,oo,h,false);int ns=fs+os+g,no=fo+oo+h; vector<array<double,9>> bc((ns+1)*(no+1)); for(int a=0;a<=ns;a++)for(int b=0;b<=no;b++){auto&v=beta(a,b);double s=0;for(int e=0;e<9;e++)bc[a*(no+1)+b][e]=s+=(double)v[e];}
  double t=0;for(auto&a:A){int ea=max(a.b-1,0);for(auto&b:B){int e=ea+max(b.b-1,0)+max(a.q+b.q-1,0)+max(a.r+b.r-2,0)+max(a.n+b.n-2,0);if(e>Ew||a.k+b.k>15)continue;int lim=min(Eb,Ew+Eb-j-e);if(lim<0)continue;t+=a.v*b.v*bc[(ns-a.k)*(no+1)+no-b.k][lim];}}return t;}
};
