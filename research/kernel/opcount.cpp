#include "count.hpp"
int main(int argc,char**argv){int CAP=atoi(argv[1]);W w;Counter<Dbl> C(w,1,CAP,false,false);auto on=[](int a,int b){return a>=0&&a<8&&b>=0&&b<8;};
 double mul=0,coef=0;long maxm=0;Counter<Dbl>::Col col;for(int ky=0;ky<8;ky++)for(int kx=0;kx<4;kx++){int init=0;for(int dy=-1;dy<2;dy++)if(on(kx+1,ky+dy))init|=dy==1?1:dy==0?2:4;long m=0;
  set<array<int,3>> live{{0,7,0}}; // (kstate, bits, ek)
  for(int x=0;x<8;x++){C.column(kx,ky,x,col,init);set<array<int,3>>nx;vector<int>rp(C.K.msize[x],-1);for(size_t s=0;s<C.K.S[x].size();s++)rp[C.K.mid[x][s]]=s;if(x==0)live={{C.K.mid[0][0],7,0}};
   for(auto&[k,in,ek]:live)for(int out=0;out<8;out++)for(int de=0;de+ek<2;de++){set<int>cl;for(auto&e:col[in][out][de]){cl.insert(C.wg[e.wg].cls);}for(int c:cl){m++;nx.insert({C.K.mid[x+1][C.K.D[x][rp[k]][c]],out,ek+de});}}
   live=nx;}
  mul+=m;maxm=max(maxm,m);}
 printf("CAP %d: K states per depth",CAP);for(int x:C.K.msize)printf(" %d",x);printf("; pawn states");for(auto&p:C.ps)printf(" %zu",p.size());printf("; packed multiplications over 32 king squares %.3e, max per square %ld\n",mul,maxm);
 if(CAP==5){const char*nm[6]={"0","BR","BL","WL","WR","*"};map<array<int,4>,const char*>N{{{0,0,0,0},"0"},{{1,0,0,0},"WR"},{{0,1,0,0},"WL"},{{0,0,1,0},"BR"},{{0,0,0,1},"BL"}};
  puts("X(w;l,r), finite entries for normal edges:");for(size_t c=0;c<C.K.rep.size();c++){printf("%s:",C.K.rep[c]==1?"-":Local::toS(C.K.rep[c]).c_str());for(int v=0;v<2;v++){printf(v?" | X=1:":" X=0:");for(int l=0;l<5;l++)for(int r=0;r<5;r++){int a=C.K.A[C.K.rep[c]][l*6+r];if(a>=99)continue;int x=a-C.K.E[l][0]-C.K.E[l][2]-C.K.E[r][1]-C.K.E[r][3];if(x==v)printf(" (%s,%s)",N[C.K.E[l]],N[C.K.E[r]]);}}puts("");}}}
