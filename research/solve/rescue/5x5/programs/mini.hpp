// 5x5 chess (Gardner): no double step, no castling, no en passant. squares 5*rank+file
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef uint32_t B32; typedef uint64_t U;
enum{P,N,B,R,Q,K};
static B32 NA[25],KA[25],PA[2][25];static int RY[25][8][5];
static const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1};
static void init(){for(int s=0;s<25;s++){int x=s%5,y=s/5;for(int d=0;d<8;d++){int n=0;for(int k=1;k<5;k++){int a=x+k*DX[d],b=y+k*DY[d];if(a<0||a>4||b<0||b>4)break;RY[s][d][n++]=5*b+a;}RY[s][d][n]=-1;}
 for(int dx=-2;dx<=2;dx++)for(int dy=-2;dy<=2;dy++){int a=x+dx,b=y+dy;if(a<0||a>4||b<0||b>4)continue;if(abs(dx*dy)==2)NA[s]|=1u<<(5*b+a);if(max(abs(dx),abs(dy))==1)KA[s]|=1u<<(5*b+a);}
 for(int c=0;c<2;c++)for(int dx=-1;dx<=1;dx+=2){int a=x+dx,b=y+(c?-1:1);if(a>=0&&a<5&&b>=0&&b<5)PA[c][s]|=1u<<(5*b+a);}}}
struct Pos{B32 p[2][6];B32 o[2];int t;};
struct Mv{int8_t s,d,k,pr;};
static inline B32 slide(int s,B32 occ,int a,int b){B32 r=0;for(int d=a;d<b;d++)for(int*q=RY[s][d];*q>=0;q++){r|=1u<<*q;if(occ>>*q&1)break;}return r;}
static inline bool att(const Pos&x,int c,int s){const B32*p=x.p[c];if((NA[s]&p[N])||(KA[s]&p[K])||(PA[c^1][s]&p[P]))return true;B32 occ=x.o[0]|x.o[1];if((p[R]|p[Q])&&(slide(s,occ,0,4)&(p[R]|p[Q])))return true;return (p[B]|p[Q])&&(slide(s,occ,4,8)&(p[B]|p[Q]));}
static inline bool chk(const Pos&x,int c){return att(x,c^1,__builtin_ctz(x.p[c][K]));}
static inline Pos mk(const Pos&x,Mv m){Pos y=x;int c=x.t;B32 s=1u<<m.s,d=1u<<m.d;y.p[c][m.k]&=~s;y.p[c][m.pr?m.pr:m.k]|=d;y.o[c]^=s|d;if(y.o[c^1]&d){y.o[c^1]^=d;for(int k=0;k<6;k++)y.p[c^1][k]&=~d;}y.t=c^1;return y;}
static int gen(const Pos&x,Mv*l){int n=0,c=x.t;B32 own=x.o[c],op=x.o[c^1],occ=own|op;for(int k=N;k<=K;k++)for(B32 b=x.p[c][k];b;b&=b-1){int s=__builtin_ctz(b);B32 a=k==N?NA[s]:k==K?KA[s]:k==B?slide(s,occ,4,8):k==R?slide(s,occ,0,4):slide(s,occ,0,8);for(a&=~own;a;a&=a-1)l[n++]={(int8_t)s,(int8_t)__builtin_ctz(a),(int8_t)k,0};}
 for(B32 b=x.p[c][P];b;b&=b-1){int s=__builtin_ctz(b);B32 a=PA[c][s]&op;int d=s+(c?-5:5);if(d>=0&&d<25&&!(occ>>d&1))a|=1u<<d;for(;a;a&=a-1){int t=__builtin_ctz(a);if(t/5==(c?0:4))for(int k:{Q,N,R,B})l[n++]={(int8_t)s,(int8_t)t,P,(int8_t)k};else l[n++]={(int8_t)s,(int8_t)t,P,0};}}return n;}
static int legal(const Pos&x,Mv*l,Pos*y){Mv t[200];int n=gen(x,t),m=0;for(int i=0;i<n;i++){Pos z=mk(x,t[i]);if(!chk(z,x.t)){l[m]=t[i];y[m++]=z;}}return m;}
static U Z[25][12],ZT;static void zinit(){mt19937_64 g(7);for(auto&a:Z)for(U&u:a)u=g();ZT=g();}
static U hsh(const Pos&x){U h=x.t?ZT:0;for(int c=0;c<2;c++)for(int k=0;k<6;k++)for(B32 b=x.p[c][k];b;b&=b-1)h^=Z[__builtin_ctz(b)][6*c+k];return h;}
static Pos parse(const string&f){Pos x;memset(&x,0,sizeof x);istringstream i(f);string b,t;i>>b>>t;int r=4,q=0;for(char h:b){if(h=='/'){r--;q=0;}else if(isdigit(h))q+=h-'0';else{int k=string("pnbrqk").find(tolower(h)),c=isupper(h)?0:1;x.p[c][k]|=1u<<(5*r+q);x.o[c]|=1u<<(5*r+q);q++;}}x.t=t=="b";return x;}
static string fen(const Pos&x){string r;for(int y=4;y>=0;y--){int e=0;for(int f=0;f<5;f++){int s=5*y+f;char h=0;for(int c=0;c<2;c++)for(int k=0;k<6;k++)if(x.p[c][k]>>s&1)h="PNBRQKpnbrqk"[6*c+k];if(!h)e++;else{if(e)r+=char('0'+e);e=0;r+=h;}}if(e)r+=char('0'+e);if(y)r+='/';}return r+(x.t?" b":" w");}
static const char*START="rnbqk/ppppp/5/PPPPP/RNBQK w";
static U perft(const Pos&x,int d){Mv l[200];Pos y[200];int n=legal(x,l,y);if(d<=1)return n;U r=0;for(int i=0;i<n;i++)r+=perft(y[i],d-1);return r;}
