// One-side tables, cumulative in the excess, maximum over the square colours.
//  CD[k][v][E]    letterings of k officers of D (o: no R,Q ; g: no B,Q ; h: no N ; rest free), excess <= E
//  CM[pc][k][v][E] letterings of k officers of M, at most 1-pc of them attacks D's king (o: R,Q attack ; g: B,Q ; h: N), excess <= E
// class index v = o*45+g*9+h, o,g<=4, h<=8
#pragma once
#include <bits/stdc++.h>
using namespace std;
template<class T> struct Side{
 typedef array<T,72*9*2> V; // letter state (q r n d l), excess, checkers
 static int id(int q,int r,int n,int d,int l){return (((q*3+r)*3+n)*2+d)*2+l;}
 // fl: 0 free 1 orth 2 diag 3 knight ; mode 0: attackers forbidden, 1: attackers counted (at most one)
 static V add(const V&v,int dark,int fl,int mode){V w;w.fill(0);
  for(int s=0;s<72;s++){int l=s%2,d=s/2%2,n=s/4%3,r=s/12%3,q=s/36;
   int nx[4]={n<2?id(q,r,n+1,d,l):-1, r<2?id(q,r+1,n,d,l):-1, q<1?id(1,r,n,d,l):-1, dark?(d?-1:id(q,r,n,1,l)):(l?-1:id(q,r,n,d,1))}; // N R Q B
   for(int e=0;e<9;e++)for(int c=0;c<2;c++){T x=v[(s*9+e)*2+c];if(x==0)continue;
    for(int L=0;L<4;L++){bool at=fl==1?(L==1||L==2):fl==2?(L==2||L==3):fl==3?L==0:false;int c2=c;if(at){if(!mode||c)continue;c2=1;}
     int s2=nx[L]<0?s:nx[L],e2=e+(nx[L]<0);if(e2<9)w[(s2*9+e2)*2+c2]+=x;}}}
  return w;}
 static V start(){V v;v.fill(0);v[0]=1;return v;}
 static void acc(const V&v,T*out,bool&any){T c[9];for(auto&x:c)x=0;for(int i=0;i<72*9*2;i++)c[i/2%9]+=v[i];for(int e=1;e<9;e++)c[e]+=c[e-1];for(int e=0;e<9;e++)if(c[e]>out[e])out[e]=c[e];any=true;}
 static int vi(int o,int g,int h){return o*45+g*9+h;}
 vector<array<array<T,9>,225>> CD,CM[2]; vector<array<char,225>> ok;
 // colour patterns of D: orth any split, diag irrelevant (no bishops there), knight all of one colour (light, by flip), free any split
 // colour patterns of M: orth and knight light, diag dark (flip symmetric), free any split
 void frees(const V&v,int k,int mode,vector<array<array<T,9>,225>>&C,int idx){ // all splits of free squares
  V a=v;for(int fd=0;k+fd<=15;fd++){V b=a;for(int fl=0;k+fd+fl<=15;fl++){bool x;acc(b,C[k+fd+fl][idx].data(),x);b=add(b,0,0,mode);}a=add(a,1,0,mode);}}
 bool allcol=false; // allow every colour pattern for the flagged squares
 Side(){array<array<T,9>,225> z;for(auto&x:z)x.fill(0);CD.assign(16,z);CM[0]=CM[1]=CD;
  for(int g=0;g<5;g++){V vg=start();for(int i=0;i<g;i++)vg=add(vg,1,2,0);
   for(int h=0;h<9&&g+h<16;h++){V vh=vg;for(int i=0;i<h;i++)vh=add(vh,0,3,0);
    for(int od=0;od<5;od++)for(int ol=0;od+ol<5&&g+h+od+ol<16;ol++){V u=vh;for(int i=0;i<od;i++)u=add(u,1,1,0);for(int i=0;i<ol;i++)u=add(u,0,1,0);frees(u,g+h+od+ol,0,CD,vi(od+ol,g,h));}}}
  for(int mode=0;mode<2;mode++)for(int o=0;o<5;o++)for(int g=0;g<5;g++)for(int h=0;h<9&&o+g+h<16;h++){V u=start();for(int i=0;i<o;i++)u=add(u,0,1,mode);for(int i=0;i<g;i++)u=add(u,1,2,mode);for(int i=0;i<h;i++)u=add(u,0,3,mode);
    frees(u,o+g+h,mode,CM[1-mode],vi(o,g,h));}
 }
};
