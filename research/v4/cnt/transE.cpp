// transitivity of the nodes: every member can be brought to one arrangement that depends only on the material.  usage: trans8 k part parts -> nodesE/T<k>_<index>.txt : for every node that passes "t a b use..." (non dominated demands)
#include "eng13.hpp"
#include <sys/stat.h>
static bool edg(int s){int x=s%8,y=s/8;return x==0||x==7||y==0||y==7;}
static map<string,long> WH2;
// all neighbours of the kings get men of fixed classes (way: order of the slots and class lists; if CLF is given: the classes in CLF); CLS_ returns the classes
static int CLS_[64];
static bool canonN(St&S,int way,const int*CLF=0){ int cs[2]={way&1,1-(way&1)}; for(int c:cs){u64 n=KA[S.K[c]]&~S.pw()&~S.kk();if(c==1)n&=~KA[S.K[0]];vector<int> left;FOR(z,n)left.push_back(z);if(way&2)reverse(left.begin(),left.end());
   bool prog=true;while(!left.empty()&&prog){prog=false;vector<int> nx;for(int z:left){bool ok=false;St T=S;BUDGET=1500;vector<int> kl;if(CLF)kl={CLF[z]};else if(way&4)kl={11,15,8,3};else kl={15,11,8,3};signed char q1[2][9][3][3];memcpy(q1,QA,sizeof q1);Use u1=USE;
      for(int km:kl){T=S;memcpy(QA,q1,sizeof q1);USE=u1;BUDGET=1500;if(!(S.O>>z&1)?put(T,z,c,km):(exchange(T,c,z,255,{km})&&(T.cert()>>z&1)&&T.id[z]==cls(c,km))){ok=true;CLS_[z]=km;break;}}
      if(ok){T.X=0;if(!settle(T))ok=false;}if(!ok){memcpy(QA,q1,sizeof q1);USE=u1;nx.push_back(z);continue;}S=T;S.kp&=NB(S);prog=true;}left=nx;}
   if(!left.empty()){WH2["neighbour squares"]++;return false;} } return true;}
// second pass: every slot can be exchanged again when all slots hold own men of known classes, and the region comes back
static bool pass2(const St&S0){St S=S0;S.X=0;for(int c=0;c<2;c++){u64 n=KA[S.K[c]]&~S.pw()&~S.kk();if(c==1)n&=~KA[S.K[0]];FOR(z,n){St T=S;BUDGET=1500;if(!exchange(T,c,z,255,{CLS_[z]})||!(T.cert()>>z&1)){WH2["second pass"]++;return false;}T.X=0;if(!settle(T)||T.R!=S.R||(T.O&~S.O)){WH2["second pass, region"]++;return false;}}}return true;}
static bool parkall(St S){ S.X=0;S.kp&=NB(S);if(!settle(S))return false;if(S.O&~NB(S)){purge(S);if(S.O&~NB(S)){WH2["hidden men stay"]++;return false;}} int n=T0-pc(S.O);S.nR=min(S.nR,n);S.nR=n;S.ct=0; int d=0,l=0,st=0; u64 mk=KNA[S.K[0]]|KNA[S.K[1]];
  while(n>2){ int bs=-9999;St B; for(int ps=0;ps<2&&bs==-9999;ps++)FOR(t,~(S.blk()|NB(S)|S.BL|mk)){ if(ps==0&&(S.R>>t&1))continue;if(ps==1&&!(S.R>>t&1))continue; int dk=DARK>>t&1; if(st<8&&(dk?d:l)>=4)continue; St T=S,V=S;BUDGET=100;if(!put(T,t,0,15))continue;if(!put(V,t,1,15))continue;if(T.R!=V.R||T.O!=V.O)continue;T.id[t]=255;T.X=0;if(T.O&~S.O&~bb(t))continue;int sc=4*ucells(T,T.R)-pc(KA[t]&T.pass());if(sc>bs)bs=sc,B=T;}
    if(bs==-9999){WH2["parking stops at "+to_string(n)]++;return false;} (pc(B.O&~S.O&DARK)?d:l)++;st++;S=B;n--;S.nR=n; } return true;}
int main(int ac,char**av){ini();int k=atoi(av[1]),part=atoi(av[2]),parts=atoi(av[3]);auto le=ule;
 for(int i=part;;i+=parts){ifstream f("nodesE/P"+to_string(k)+"_"+to_string(i)+".txt");if(!f.good())break;string fn="nodesE/T"+to_string(k)+"_"+to_string(i)+".txt";if(ifstream(fn).good())continue;FILE*o=fopen((fn+".tmp").c_str(),"w");auto t0=clock();string l;u64 w=0,p=0;long nn=0,ok=0,ne=0;while(getline(f,l)){if(l[0]=='P'){sscanf(l.c_str(),"P %lx %lx",&w,&p);continue;}if(l[0]!='n')continue;int a,b;sscanf(l.c_str(),"n %d %d",&a,&b);nn++;St S0;if(!closed(S0,a,b,w,p))continue;NORMZ[0]=NORMZ[1]=0;useclr();purge(S0);
   double bs=-1e9;Use bu;int bc[64];for(int way=0;way<8;way++){St S=S0;bkstart(S);useclr();if(!canonN(S,way))continue;useout(S.bk);St V=S;V.kp&=NB(V);if(!pass2(V))continue;usefin();Use u=USE;double sc=0;for(int c=0;c<2;c++){int m=0;for(int i=0;i<9;i++)m=max(m,(int)u.q[c][i]-max(0,3-i/3-i%3));sc-=m+1.5*u.n8[c]+u.n3[c]+.7*u.o8[c]+.3*u.o3[c];}if(sc<=bs)continue;int cl[64];memcpy(cl,CLS_,sizeof cl);if(!parkall(S))continue;bs=sc;bu=u;memcpy(bc,cl,sizeof cl);}
   if(bs>-1e9){ok++;u64 sl=(KA[a]|KA[b])&~(w|p)&~bb(a)&~bb(b);fprintf(o,"t %d %d %d",a,b,pc(sl));FOR(z,sl)fprintf(o," %d %d",z,bc[z]);uput(o,bu);fprintf(o,"\n");}}
  fclose(o);rename((fn+".tmp").c_str(),fn.c_str());printf("%d nodes %ld transitive %ld edges %ld  %.1f s\n",i,nn,ok,ne,(clock()-t0)/1e6);for(auto&x:WH2)printf("   %s %ld\n",x.first.c_str(),x.second);WH2.clear();fflush(stdout);}}
