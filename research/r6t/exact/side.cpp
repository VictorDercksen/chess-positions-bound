// writes wm.txt: i(150: o0 o1 g h) x0 x1 -> 9 cumulative counts (at most 1 attacker); bl.txt: start state q r n d l, d0 d1 -> 9 exact counts of free men
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
#define main main0
#include "exi_core.h"
#undef main
int main(){V one;memset(&one,0,sizeof one);for(int c=0;c<2;c++)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++)one.v[c][q][r][n][d][l][0]=1;
 FILE*f=fopen("wm.txt","w"),*g=fopen("bl.txt","w");
 auto st=[&](V&U,int k,int a,int b){V W;for(int i=0;i<k;i++){step(W,U,a,b);U=W;}};
 for(int o0=0;o0<4;o0++)for(int o1=0;o0+o1<4;o1++)for(int gg=0;gg<3;gg++)for(int h=0;h<5;h++){V U=one;st(U,o0,1,1);st(U,o1,1,0);st(U,gg,2,1);st(U,h,3,0);int s=o0+o1+gg+h;V A=U;for(int x0=0;x0+s<16;x0++){V B=A;for(int x1=0;x0+x1+s<16;x1++){fprintf(f,"%d %d %d %d %d %d",o0,o1,gg,h,x0,x1);u64 c=0;for(int e=0;e<9;e++){c+=B.v[1][0][0][0][0][0][e];fprintf(f," %llu",c);}fprintf(f,"\n");
    if(s==0)for(int q=0;q<2;q++)for(int r=0;r<3;r++)for(int n=0;n<3;n++)for(int d=0;d<2;d++)for(int l=0;l<2;l++){fprintf(g,"%d %d %d %d %d %d %d",q,r,n,d,l,x0,x1);for(int e=0;e<9;e++)fprintf(g," %llu",B.v[0][q][r][n][d][l][e]);fprintf(g,"\n");}
    st(B,1,0,0);}st(A,1,0,1);}}}
