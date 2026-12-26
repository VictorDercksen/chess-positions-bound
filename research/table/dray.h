// ray-level necessary condition for a double check on kd (rank r, file f), M=white orientation (flip ranks for black).
// item: kind of place 0 line (index i, far = distance>=2), 1 knight square (offset dx,dy), 2 pawn; letter in RQBN P
#pragma once
#include <bits/stdc++.h>
struct Item{int t,dx,dy;bool far;char L;}; // t=0: (dx,dy) unit direction; t=1: knight offset; t=2 pawn (dx=+-1,dy=-1)
inline bool dOrth(int dx,int dy){return dx==0||dy==0;}
// can x (line item, far) be the discovered piece and y the moved one, by an ordinary move or a promotion?
inline bool okXY(int f,int r,const Item&x,const Item&y){
 if(x.t!=0||!x.far)return false; auto on=[](int a,int b){return a>=0&&a<8&&b>=0&&b<8;}; bool xo=dOrth(x.dx,x.dy);
 if(y.t==2)return x.dx==0&&x.dy==-1;                               // capture by a pawn that left the file below the king
 for(int j=1;on(f+(j+1)*x.dx,r+(j+1)*x.dy);j++){int sx=j*x.dx,sy=j*x.dy; // source square of the moved piece, x further out
  if(y.t==1&&y.L=='N'){int a=abs(sx-y.dx),b=abs(sy-y.dy);if(a*b==2)return true;}
  if(r+sy==6){ // promotion from rank 7 to rank 8
   if(y.t==1&&r+y.dy==7&&abs(sx-y.dx)<=1)return true;
   if(y.t==0){for(int d=1;d<8;d++)if(r+d*y.dy==7&&abs(d*y.dx-sx)<=1&&(d==1)==(!y.far)&&on(f+d*y.dx,7))return true;}}}
 if(y.t==0&&y.L=='B'&&xo&&!dOrth(y.dx,y.dy)&&(x.dx==y.dx||x.dy==y.dy)){int d=y.far?2:1;return on(f+(2*d+1)*x.dx,r+(2*d+1)*x.dy);} // needs source at distance 2d
 if(y.t==0&&y.L=='R'&&!xo&&dOrth(y.dx,y.dy)&&(x.dx==y.dx||x.dy==y.dy)){int d=y.far?2:1;return on(f+(d+1)*x.dx,r+(d+1)*x.dy);}   // source at distance d
 return false;}
inline bool okEP(int f,int r,const Item&x,const Item&y){ // both discovered by an en passant capture: emptied squares adjacent on rank 5 (index 4)
 if(x.t||y.t||!x.far||!y.far)return false;int dy=4-r;if(dy!=1&&dy!=-1)return false;if(x.dy!=dy||y.dy!=dy)return false;return abs(x.dx-y.dx)==1;}
inline bool okDouble(int f,int r,const Item&x,const Item&y){return okXY(f,r,x,y)||okXY(f,r,y,x)||okEP(f,r,x,y);}
