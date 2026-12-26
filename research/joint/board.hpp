#pragma once
#include "flow.hpp"
struct Pos{ char B[8][8]; int word[8]; int p[2],e[2],d[2],m[2],exL[2],exD[2],men,f; bool wtm; int kx,ky; }; // side 0 = white
inline bool on(int x,int y){return x>=0&&x<8&&y>=0&&y<8;}
inline bool attacked(const char(*B)[8],int kx,int ky,bool byW){auto P=[&](char c){return byW?(char)toupper(c):(char)tolower(c);};
 int N[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}}; for(auto&d:N)if(on(kx+d[0],ky+d[1])&&B[ky+d[1]][kx+d[0]]==P('n'))return 1;
 for(int dx=-1;dx<2;dx++)for(int dy=-1;dy<2;dy++)if(dx||dy){int x=kx+dx,y=ky+dy,k=1;while(on(x,y)){char c=B[y][x];if(c!='.'){if(c==P('q')||c==P(dx&&dy?'b':'r'))return 1;if(k==1&&c==P('k'))return 1;if(k==1&&c==P('p')&&dx&&dy==(byW?-1:1))return 1;break;}x+=dx;y+=dy;k++;}}
 return 0;}
inline void parse(const string&b,const string&t,Pos&q){ memset(q.B,'.',64);int y=7,x=0;for(char ch:b){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else q.B[y][x++]=ch;}
 q.wtm=t=="w"; int n[128]={0},dk[128]={0};q.men=0; for(y=0;y<8;y++)for(x=0;x<8;x++){char c=q.B[y][x];if(c=='.')continue;q.men++;n[(int)c]++;if((x+y)%2==0)dk[(int)c]++;if(c==(q.wtm?'k':'K'))q.kx=x,q.ky=y;}
 q.f=0;for(x=0;x<8;x++){int w=0;q.word[x]=1;for(y=0;y<8;y++){char c=q.B[y][x];if(c=='P'){w++;q.word[x]=2*q.word[x]+1;}else if(c=='p'){q.word[x]*=2;if(w)w--,q.f++;}}}
 for(int s=0;s<2;s++){auto P=[&](char c){return (int)(s?c:toupper(c));};int D=dk[P('b')],L=n[P('b')]-D; int c[5]={n[P('q')],n[P('r')],n[P('n')],D,L},i[5]={1,2,2,1,1}; q.p[s]=n[P('p')];q.e[s]=q.d[s]=0;for(int k=0;k<5;k++){q.e[s]+=max(c[k]-i[k],0);q.d[s]+=max(i[k]-c[k],0);} q.m[s]=8-q.p[s]-q.e[s]; q.exD[s]=max(D-1,0);q.exL[s]=max(L-1,0);}
}
inline bool invOK(const Pos&q){return q.m[0]>=0&&q.m[1]>=0&&q.men+16-q.m[0]-q.m[1]<=40+q.f&&!attacked(q.B,q.kx,q.ky,q.wtm);}
