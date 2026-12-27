// Monte Carlo: uniform in class F placements with kings on (a,b) of each start class; weight = orbit * number
#include "my.hpp"
#include <cmath>
int main(int ac,char**av){initg();load("../lower/classV1.txt");long N=atol(av[1]);int seed=atoi(av[2]);const char*out=(ac>3&&av[3][0]!=45)?av[3]:0;FILE*fo=out?fopen(out,"w"):0;mt19937_64 R(seed);
 double lf[65];lf[0]=0;for(int i=1;i<65;i++)lf[i]=lf[i-1]+log((double)i);double tot=0,var=0;map<int,pair<double,double>> pc;
 for(auto&sc:SC){if(ac>4&&strcmp((string(sc[0])+sc[1]).c_str(),av[4]))continue;int a=sq(sc[0]),b=sq(sc[1]);int orb=0;for(auto&c:CF)if(c.a==a&&c.b==b)orb=c.orb;
  // check the orbit size: number of (ordered) king pairs of the class under 8 symmetries and colour exchange
  {set<pair<int,int>> o;for(int g=0;g<8;g++){o.insert({symsq(g,a),symsq(g,b)});o.insert({symsq(g,b),symsq(g,a)});}if((int)o.size()*1!=orb)printf("ORBIT %s%s mine %zu file %d\n",sc[0],sc[1],o.size(),orb);}
  int D=32-dark(a)-dark(b),Lt=62-D;struct M{int c[10];};vector<M> ms;vector<double> w;double base=0;
  // kinds: wQ wR wN wD wL bQ bR bN bD bL
  int lo[10]={1,2,2,1,1,1,2,2,1,1};int c[10];
  function<void(int,int)> rec=[&](int i,int left){if(i==10){if(left)return;int nw=c[0]+c[1]+c[2]+c[3]+c[4];if(nw<11||nw>15)return;if(c[3]+c[8]>4||c[4]+c[9]>4)return;
    int B1=c[3]+c[8],B2=c[4]+c[9],o=c[0]+c[1]+c[2]+c[5]+c[6]+c[7];double x=lf[D]-lf[D-B1]-lf[c[3]]-lf[c[8]]+lf[Lt]-lf[Lt-B2]-lf[c[4]]-lf[c[9]]+lf[62-B1-B2]-lf[62-B1-B2-o]-lf[c[0]]-lf[c[1]]-lf[c[2]]-lf[c[5]]-lf[c[6]]-lf[c[7]];M m;memcpy(m.c,c,40);ms.push_back(m);w.push_back(exp(x-80));return;}
   for(int v=lo[i];v<=left;v++){c[i]=v;rec(i+1,left-v);}};
  rec(0,26);for(double x:w)base+=x;discrete_distribution<int> dd(w.begin(),w.end());double tb=base*exp(80.)*orb*2; // both sides to move
  long hit=0;vector<int> ds,ls;for(int s=0;s<64;s++)if(s!=a&&s!=b)(dark(s)?ds:ls).push_back(s);int code[10]={1,2,4,3,3,9,10,12,11,11};long n[2]={0,0};map<int,long> pcl;
  for(long it=0;it<N;it++){const M&m=ms[dd(R)];int bd[64]={};bd[a]=5;bd[b]=13;auto put=[&](vector<int>&v,int&k,int cd){int j=k+(int)(((unsigned __int128)R()*(v.size()-k))>>64);swap(v[j],v[k]);bd[v[k]]=cd;k++;};int kd=0,kl=0;
   for(int i=0;i<m.c[3];i++)put(ds,kd,3);for(int i=0;i<m.c[8];i++)put(ds,kd,11);for(int i=0;i<m.c[4];i++)put(ls,kl,3);for(int i=0;i<m.c[9];i++)put(ls,kl,11);
   int fr[64],nf=0;for(int s=0;s<64;s++)if(!bd[s])fr[nf++]=s;int k=0;bool dead=false;
   for(int i:{0,1,2,5,6,7})for(int j=0;j<m.c[i];j++){int q=k+(int)(((unsigned __int128)R()*(nf-k))>>64);swap(fr[q],fr[k]);bd[fr[k++]]=code[i];}
   (void)dead;int cid=-1;int r=memNorm(bd,a,b,&cid);if(r==1){hit++;pcl[cid]++;if(fo&&(R()&15)==0){for(int s=0;s<64;s++)fputc(".QRBNK...qrbnk"[bd[s]],fo);fprintf(fo," %d\n",cid);}}}
  double p=(double)hit/N;tot+=p*tb;var+=p*(1-p)/N*tb*tb;for(auto&x:pcl){double q=(double)x.second/N;pc[x.first]={q*tb,sqrt(q*(1-q)/N)*tb};}
  printf("%s%s materials %zu total %.4e hits %ld -> %.4e +- %.1e\n",sc[0],sc[1],ms.size(),tb,hit,p*tb,sqrt(p*(1-p)/N)*tb);fflush(stdout);}
 printf("TOTAL %.5e +- %.1e\n",tot,sqrt(var));for(auto&x:pc)printf("conf %d %.4e +- %.1e\n",x.first,x.second.first,x.second.second);}
