// finite check behind the exchange step for the colour-free tables
#include "table.hpp"
int main(){Tab T;auto&S=T.S;auto inc=[&](auto&C,int k,int v,int e){return C[k][v][e]-(e?C[k][v][e-1]:0.);};long bad[6]={0},all=0;double worst=0;
 for(int k=0;k<=15;k++)for(int v=0;v<225;v++){auto z=T.ogh[v];if(T.sz[v]+1>k)continue;for(int f=0;f<3;f++){auto y=z;y[f]++;if(y[f]>(f==2?8:4))continue;int u=Side<double>::vi(y[0],y[1],y[2]);for(int e=0;e<9;e++){all++;
   if(S.CD[k][u][e]>S.CD[k][v][e])bad[0]++;if(inc(S.CD,k,u,e)>inc(S.CD,k,v,e)){bad[1]++;}
   for(int pc=0;pc<2;pc++){if(S.CM[pc][k][u][e]>S.CM[pc][k][v][e])bad[2+2*pc]++;double a=inc(S.CM[pc],k,u,e),b=inc(S.CM[pc],k,v,e);if(a>b){bad[3+2*pc]++;worst=max(worst,(a-b)/S.CM[pc][k][v][e]);if(bad[3+2*pc]<4)printf("pc%d k%d v%d%d%d f%d e%d: %g > %g\n",pc,k,z[0],z[1],z[2],f,e,a,b);}}}}}
 printf("tests %ld  violations: CD cumulative %ld, CD increment %ld, CM(pc0) cum %ld inc %ld, CM(pc1) cum %ld inc %ld, worst %g\n",all,bad[0],bad[1],bad[2],bad[3],bad[4],bad[5],worst);}
