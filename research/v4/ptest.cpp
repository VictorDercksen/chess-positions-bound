#define main main0
#include "samp5.cpp"
#undef main
int main(int ac,char**av){ini();rdg();int k=atoi(av[1]),N=atoi(av[2]);g.seed(5);int cap=atoi(av[3]);int r[3]={0,0,0};for(int t=0;t<N;){Nd n;n.a=g()&63;n.b=g()&63;n.w=n.p=0;if(dist(n.a,n.b)<4)continue;int pp[4]={0,1,2,3};shuffle(pp,pp+4,g);for(int i=0;i<k;i++)(g()&1?n.w:n.p)|=bb((1+g()%6)*8+pp[i]*2+(g()&1));St S;if(!nodeS(n,S))continue;t++;int need[4];auto t0=clock();int x=path(n,cap,need);r[x+1]++;if(x!=1&&t<=atoi(av[4])){printf("result %d  %.1f s\n%s",x,(clock()-t0)/1e6,show(S).c_str());for(int i=0;i<2;i++)FOR(u,KA[S.K[i]]){St T;if(dist(u,S.K[1-i])>=2){bool q=kingstep(S,i,u,T,40,2500);printf("%s%d%s ",nm(u).c_str(),q,q?"":WHY.substr(0,WHY.find('\n')).c_str());}}for(int c=0;c<2;c++)FOR(x,S.P[c]){St T;printf("pawn %s %d ",nm(x).c_str(),pawnback(S,c,x,T,2500));}puts("");}}
 printf("k=%d stopped %d none %d found %d\n",k,r[0],r[1],r[2]);}
