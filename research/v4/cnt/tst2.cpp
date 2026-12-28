#define main main0
#include "trans8.cpp"
#undef main
int main(int ac,char**av){ini();u64 w=strtoull(av[1],0,16),p=strtoull(av[2],0,16);int a=sq(av[3]),b=sq(av[4]),i=atoi(av[5]),t=sq(av[6]);T0=26-pc(w|p);St S;printf("closed %d\n",closed(S,a,b,w,p));purge(S);puts(show(S).c_str());St T;bkstart(S);useclr();for(int dp=1;dp<=2;dp++){DEPTH=dp;bool g=kingstep(S,i,t,T,400,40000);printf("depth %d step %d budget %ld\n%s\n",dp,g,BUDGET,WHY.c_str());}
 DEPTH=1;for(int way=0;way<8;way++){WH2.clear();St Q=S;BUDGET=100000;bool c=canonN(Q,way);printf("way %d canon %d ",way,c);if(c)printf("park %d",parkall(Q));for(auto&x:WH2)printf(" %s",x.first.c_str());puts("");if(way==0)puts(show(Q).c_str());}}
