#include "tabx.hpp"
int main(int c,char**v){int n=atoi(v[1]);TabX T;for(int pc=0;pc<2;pc++)for(int k=max(0,n-15);k<=min(15,n);k++)for(int x=0;x<225;x++)for(int s=0;s<=min(k,T.sz[x]);s++)for(int e=0;e<9;e++){U z=T.QM[pc][T.ix(k,x,s,e)];if(z)printf("M%d %d %d %d %d %s\n",pc,k,x,s,e,str(z).c_str());}
 for(int k=max(0,n-15);k<=min(15,n);k++)for(int x=0;x<225;x++)for(int r=0;r<=T.sz[x];r++)for(int e=0;e<9;e++){U z=T.QD[T.ix(k,x,r,e)];if(z)printf("D %d %d %d %d %s\n",k,x,r,e,str(z).c_str());}}
