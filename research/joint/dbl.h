#pragma once
#include "lm.h"
// line info of square s seen from k: ray index i (0..3 orth,4..7 diag) and distance, or i=-1
inline void ln(int k,int s,int&i,int&d){int a=(s&7)-(k&7),b=(s>>3)-(k>>3);i=-1;d=0;if(a&&b&&abs(a)!=abs(b))return;d=max(abs(a),abs(b));int x=a/d,y=b/d;for(int j=0;j<8;j++)if(KD[j][0]==x&&KD[j][1]==y)i=j;}
inline bool isN(int s,int t){int a=abs((s&7)-(t&7)),b=abs((s>>3)-(t>>3));return a*b==2;}
// can {x discovered, y moved} be a double check on k, by M? geo: exact alignment of the un-move, else types only
inline bool dblDir(const char*B,int k,bool M,int x,int y,bool geo){char X=low(B[x]),Y=low(B[y]);int up=M?1:-1;
 if(X=='n'||X=='p'||X=='k'||Y=='k')return false;int ix,dx,iy,dy;ln(k,x,ix,dx);ln(k,y,iy,dy);if(dx<2)return false;
 for(int j=1;j<dx;j++){int s=k+j*(KD[ix][0]+8*KD[ix][1]);int i,d;ln(s,y,i,d);
  if(Y=='n'&&(!geo||isN(s,y)))return true;
  if(Y=='b'&&ix<4&&(!geo||i>=4))return true;
  if(Y=='r'&&ix>=4&&(!geo||(i>=0&&i<4)))return true;
  if(Y=='p'&&KD[ix][0]==0&&KD[ix][1]==-up&&j==2&&dx>=3)return true;
  if(Y!='p'&&(y>>3)==(M?7:0)&&(s>>3)==(M?6:1)&&(!geo||abs((s&7)-(y&7))<=1))return true;}
 return false;}
inline bool dblEp(const char*B,int k,bool M,int x,int y){ // two sliders opened by one en passant capture
 int er=M?4:3;int ix,dx,iy,dy;ln(k,x,ix,dx);ln(k,y,iy,dy);if(ix<0||iy<0)return false;char X=low(B[x]),Y=low(B[y]);if(X=='n'||X=='p'||Y=='n'||Y=='p')return false;
 for(int a=1;a<dx;a++){int s=k+a*(KD[ix][0]+8*KD[ix][1]);if((s>>3)!=er)continue;for(int b=1;b<dy;b++){int t=k+b*(KD[iy][0]+8*KD[iy][1]);if((t>>3)==er&&abs(s-t)==1)return true;}}return false;}
inline bool dblOk(const char*B,int k,bool M,int x,int y,bool geo){return dblDir(B,k,M,x,y,geo)||dblDir(B,k,M,y,x,geo)||dblEp(B,k,M,x,y);}
