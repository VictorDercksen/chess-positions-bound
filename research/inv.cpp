#include <bits/stdc++.h>
using namespace std; char B[8][8]; // B[rank][file]
bool on(int x,int y){return x>=0&&x<8&&y>=0&&y<8;}
bool attacked(int kx,int ky,bool byW){auto P=[&](char c){return byW?(char)toupper(c):(char)tolower(c);};
 int N[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};
 for(auto&d:N)if(on(kx+d[0],ky+d[1])&&B[ky+d[1]][kx+d[0]]==P('n'))return 1;
 for(int dx=-1;dx<2;dx++)for(int dy=-1;dy<2;dy++)if(dx||dy){int x=kx+dx,y=ky+dy,k=1;while(on(x,y)){char c=B[y][x];if(c!='.'){if(c==P('q')||c==P(dx&&dy?'b':'r'))return 1;if(k==1&&c==P('k'))return 1;if(k==1&&c==P('p')&&dx&&dy==(byW?-1:1))return 1;break;}x+=dx;y+=dy;k++;}}
 return 0;}
int main(){string b,t,c,e;while(cin>>b>>t>>c>>e){memset(B,'.',64);int y=7,x=0;for(char ch:b){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else B[y][x++]=ch;}
 int n[128]={0},d[128]={0},men=0,kx=0,ky=0;for(y=0;y<8;y++)for(x=0;x<8;x++){char ch=B[y][x];if(ch=='.')continue;men++;n[ch]++;if((x+y)%2==0)d[ch]++;if(ch==(t=="w"?'k':'K'))kx=x,ky=y;}
 auto u=[&](bool w){auto P=[&](char ch){return w?(char)toupper(ch):ch;};auto m=[](int a,int b){return max(a-b,0);};int D=d[(int)P('b')],L=n[(int)P('b')]-D;return n[(int)P('p')]+m(n[(int)P('q')],1)+m(n[(int)P('r')],2)+m(n[(int)P('n')],2)+m(D,1)+m(L,1);};
 int f=0;for(x=0;x<8;x++){int w=0;for(y=0;y<8;y++){if(B[y][x]=='P')w++;else if(B[y][x]=='p'&&w){w--;f++;}}}
 int a=u(1),q=u(0);puts(a<=8&&q<=8&&men+a+q<=40+f&&!attacked(kx,ky,t=="w")?"1":"0");}}
