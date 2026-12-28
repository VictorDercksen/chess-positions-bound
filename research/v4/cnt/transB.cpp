// transitivity of the nodes: every member can be brought to one arrangement that depends only on the material.  usage: trans8 k part parts -> nodesB/T<k>_<index>.txt : for every node that passes "t a b use..." (non dominated demands)
#include "eng11.hpp"
#include <sys/stat.h>
static bool edg(int s){int x=s%8,y=s/8;return x==0||x==7||y==0||y==7;}
static map<string,long> WH2;
// all neighbours of the kings get men of fixed classes; ways: order and class lists
static bool canonN(St&S,int way){ int cs[2]={way&1,1-(way&1)}; for(int c:cs){u64 n=KA[S.K[c]]&~S.pw()&~S.kk();if(c==1)n&=~KA[S.K[0]];vector<int> zs;FOR(z,n)zs.push_back(z);if(way&2)reverse(zs.begin(),zs.end());
   bool prog=true;vector<int> left=zs;while(!left.empty()&&prog){prog=false;vector<int> nx;for(int z:left){bool ok=false;St T=S;BUDGET=1500;
      if(!(S.O>>z&1)){for(int km:{15,11,8,3}){T=S;if(put(T,z,c,km)){ok=true;break;}}}
      else {vector<int> kl=way&4?vector<int>{11,15,8,3}:vector<int>{15,11,8,3};signed char q1[2][9][3][3];memcpy(q1,QA,sizeof q1);Use u1=USE;for(int km:kl){T=S;memcpy(QA,q1,sizeof q1);USE=u1;if(exchange(T,c,z,255,{km})&&(T.cert()>>z&1)&&T.id[z]==cls(c,km)){ok=true;break;}}if(!ok){memcpy(QA,q1,sizeof q1);USE=u1;}}
      if(ok){T.X=0;if(!settle(T)){nx.push_back(z);continue;}S=T;S.kp&=NB(S);prog=true;}else nx.push_back(z);}left=nx;}
   if(!left.empty()){WH2["neighbour squares"]++;return false;} } return true;}
static bool parkall(St S){ S.X=0;S.kp&=NB(S);if(!settle(S))return false;if(S.O&~NB(S)){purge(S);if(S.O&~NB(S)){WH2["hidden men stay"]++;return false;}} int n=T0-pc(S.O);S.nR=min(S.nR,n);S.nR=n;S.ct=0; int d=0,l=0,st=0; u64 mk=KNA[S.K[0]]|KNA[S.K[1]];
  while(n>2){ int bs=-9999;St B; for(int ps=0;ps<2&&bs==-9999;ps++)FOR(t,~(S.blk()|NB(S)|S.BL|mk)){ if(ps==0&&(S.R>>t&1))continue;if(ps==1&&!(S.R>>t&1))continue; int dk=DARK>>t&1; if(st<8&&(dk?d:l)>=4)continue; St T=S,V=S;BUDGET=100;if(!put(T,t,0,15))continue;if(!put(V,t,1,15))continue;if(T.R!=V.R||T.O!=V.O)continue;T.id[t]=255;T.X=0;if(T.O&~S.O&~bb(t))continue;int sc=4*ucells(T,T.R)-pc(KA[t]&T.pass());if(sc>bs)bs=sc,B=T;}
    if(bs==-9999){WH2["parking stops at "+to_string(n)]++;return false;} (pc(B.O&~S.O&DARK)?d:l)++;st++;S=B;n--;S.nR=n; } return true;}
int main(int ac,char**av){ini();int k=atoi(av[1]),part=atoi(av[2]),parts=atoi(av[3]);auto le=ule;
 for(int i=part;;i+=parts){ifstream f("nodesB/P"+to_string(k)+"_"+to_string(i)+".txt");if(!f.good())break;string fn="nodesB/T"+to_string(k)+"_"+to_string(i)+".txt";if(ifstream(fn).good())continue;FILE*o=fopen((fn+".tmp").c_str(),"w");auto t0=clock();string l;u64 w=0,p=0;long nn=0,ok=0,ne=0;while(getline(f,l)){if(l[0]=='P'){sscanf(l.c_str(),"P %lx %lx",&w,&p);continue;}if(l[0]!='n')continue;int a,b;sscanf(l.c_str(),"n %d %d",&a,&b);nn++;St S0;if(!closed(S0,a,b,w,p))continue;NORMZ[0]=NORMZ[1]=0;useclr();purge(S0);vector<Use> U;map<array<u64,4>,vector<Use>> EE;
   for(int way=0;way<8;way++){St S=S0;bkstart(S);useclr();if(!canonN(S,way))continue;usefin();useout(S.bk);Use u=USE;bool dom=false;for(auto&x:U)if(le(x,u))dom=true;if(dom)continue;if(!parkall(S))continue;U.push_back(u);
}
   ok+=!U.empty();for(auto&u:U){fprintf(o,"t %d %d",a,b);uput(o,u);fprintf(o,"\n");}for(auto&e:EE)for(auto&u:e.second){ne++;fprintf(o,"c %d %d %d %d %lx %lx",a,b,(int)e.first[0],(int)e.first[1],e.first[2],e.first[3]);uput(o,u);fprintf(o,"\n");}}
  fclose(o);rename((fn+".tmp").c_str(),fn.c_str());printf("%d nodes %ld transitive %ld edges %ld  %.1f s\n",i,nn,ok,ne,(clock()-t0)/1e6);for(auto&x:WH2)printf("   %s %ld\n",x.first.c_str(),x.second);WH2.clear();fflush(stdout);}}
