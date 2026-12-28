#define main main0
#include "transE.cpp"
#undef main
int main(int ac,char**av){ini();u64 w=strtoull(av[1],0,16),p=strtoull(av[2],0,16);int a=sq(av[3]),b=sq(av[4]);T0=26-pc(w|p);St S;printf("closed %d\n",closed(S,a,b,w,p));bkstart(S);useclr();purge(S);puts(show(S).c_str());
 for(int i=0;i<2;i++)FOR(t,KA[S.K[i]])if(edg(t)&&dist(t,S.K[1-i])>=2)for(int dp=1;dp<=2;dp++){DEPTH=dp;for(int o=0;o<3;o++){ORDER=o;St T;WHY="";bool g=kingstep(S,i,t,T,400,60000);printf("king %d -> %s depth %d order %d: %d budget left %ld nodes %d %s\n",i,nm(t).c_str(),dp,o,g,BUDGET,NODES,g?"":WHY.c_str());if(g)break;}}}
