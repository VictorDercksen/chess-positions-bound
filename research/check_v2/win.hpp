// Own window library (referee). Types 0..7: wO wD wL wN bO bD bL bN ; cells: col*3+row, dark if (col+row) even
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; typedef unsigned char u8;
typedef array<u8,8> Con;
static inline int cellcol(int c){return ((c/3)+(c%3))&1;} // 0 dark
static inline bool fits(int t,int c){int k=t&3; if(k==1)return cellcol(c)==0; if(k==2)return cellcol(c)==1; return true;}
static inline int nib(u64 k,int c){return (k>>(4*(11-c)))&15;} // 0 empty, t+1
static inline u64 setn(int c,int v){return (u64)v<<(4*(11-c));}
struct Geo{ vector<int> ray[12][8]; vector<int> kn[12]; Geo(){int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1};
 for(int c=0;c<12;c++){int x=c/3,y=c%3; for(int d=0;d<8;d++){int a=x+dx[d],b=y+dy[d];while(a>=0&&a<4&&b>=0&&b<3){ray[c][d].push_back(a*3+b);a+=dx[d];b+=dy[d];}}
 for(int a=0;a<4;a++)for(int b=0;b<3;b++){int p=abs(a-x),q=abs(b-y);if(p*q==2)kn[c].push_back(a*3+b);}}}};
static Geo G;
static inline int tot(const Con&c){int s=0;for(int i=0;i<8;i++)s+=c[i];return s;}
static void enumRec(int c,Con&r,int left,int dl,int ll,u64 k,vector<u64>&out){ // dl/ll free dark, light bishops counts left
  if(c==12){if(!left)out.push_back(k);return;}
  if(left>12-c)return;
  int dc=0,lc=0;for(int i=c;i<12;i++)if(cellcol(i))lc++;else dc++;
  if(r[1]+r[5]>dc||r[2]+r[6]>lc)return;
  enumRec(c+1,r,left,dl,ll,k,out);
  for(int t=0;t<8;t++)if(r[t]&&fits(t,c)){r[t]--;enumRec(c+1,r,left-1,dl,ll,k|setn(c,t+1),out);r[t]++;}
}
static void enumP(Con c,vector<u64>&out){out.clear();enumRec(0,c,tot(c),0,0,0,out);} // sorted ascending
static inline long rankK(const vector<u64>&v,u64 k){auto it=lower_bound(v.begin(),v.end(),k);if(it==v.end()||*it!=k)return -1;return it-v.begin();}
template<class F> static inline void moves(u64 k,int side,F f){ // side 0 white
  for(int c=0;c<12;c++){int v=nib(k,c);if(!v)continue;int t=v-1;if((t>>2)!=side)continue;u64 b=k&~setn(c,15);int kd=t&3;
   if(kd==3){for(int e:G.kn[c])if(!nib(k,e))f(b|setn(e,v),c,e);}
   else{int d0=kd==0?0:4;for(int d=d0;d<d0+4;d++)for(int e:G.ray[c][d]){if(nib(k,e))break;f(b|setn(e,v),c,e);}}}
}
// all contents with <=6 men, total dark bishops<=4, light<=4
static vector<Con> allCon(){vector<Con> r;Con c{};function<void(int,int)> f=[&](int i,int l){if(i==8){if(c[1]+c[5]<=4&&c[2]+c[6]<=4)r.push_back(c);return;}for(int n=0;n<=l;n++){c[i]=n;f(i+1,l-n);}c[i]=0;};f(0,6);return r;}
