// true size of Nbar/w on vectors with more doubles than free squares (F=0, j doubles), beam search over the types of the doubles
#include "table.hpp"
int main(int c,char**v){double w[5];for(int i=0;i<5;i++)w[i]=atof(v[1+i]);int BEAM=atoi(v[6]);Tab T;int n,a,b,cap;double P;double wf[3]={w[0],w[0],w[1]},wg[3]={w[2],w[2],w[3]};int sh[3]={45,9,1};vector<double> LW(50625);
 for(int j=0;j<50625;j++){auto x=T.ogh[j/225],y=T.ogh[j%225];LW[j]=pow(w[2],x[0]+x[1])*pow(w[3],x[2])*pow(w[0],y[0]+y[1])*pow(w[1],y[2]);}
 while(cin>>n>>a>>b>>cap>>P){double best=0;vector<vector<double>> T0(2);for(int pc=0;pc<2;pc++){T.build(n,pc);T.get(a,b,cap,T0[pc]);for(int j=0;j<50625;j++)best=max(best,T0[pc][j]/LW[j]/(pc?w[4]:1));}
  printf("%d %d %d %d c %.4e :",n,a,b,cap,best);
  for(int pc=0;pc<2;pc++){struct S{vector<int> d;vector<double> A;double r;string s;};vector<S> cur{{{},T0[pc],0,""}};printf(" pc%d",pc);
   for(int d=1;d<=8;d++){vector<S> nx;for(auto&s:cur)for(int t=(s.d.empty()?0:s.d.back());t<9;t++){int f=t/3,g=t%3;S z;z.r=0;z.d=s.d;z.d.push_back(t);int cf[3]={0},cg[3]={0};double wd=1;for(int q:z.d)cf[q/3]++,cg[q%3]++,wd*=wf[q/3]*wg[q%3];if(max(cf[0],cf[1])>4||max(cg[0],cg[1])>4)continue;z.A.assign(50625,0);
      for(int v1=0;v1<225;v1++){auto x=T.ogh[v1];if(x[g]+1>(g==2?8:4))continue;for(int u=0;u<225;u++){auto y=T.ogh[u];if(y[f]+1>(f==2?8:4)||T.sz[v1]+T.sz[u]+d>n)continue;int j=v1*225+u;double val=s.A[j+sh[f]]+s.A[j+225*sh[g]]-s.A[j];z.A[j]=val;
         bool ok=true;for(int i=0;i<3;i++)if(x[i]+cg[i]>(i==2?8:4)||y[i]+cf[i]>(i==2?8:4))ok=false;if(ok&&T.sz[v1]+T.sz[u]+d==n){double r=val/LW[j]/wd/(pc?w[4]:1)/best;if(r>z.r){z.r=r;char q[60];sprintf(q,"%d%d%d/%d%d%d",x[0],x[1],x[2],y[0],y[1],y[2]);z.s=q;}}}}
      nx.push_back(move(z));}
    sort(nx.begin(),nx.end(),[](const S&a,const S&b){return a.r>b.r;});if((int)nx.size()>BEAM)nx.resize(BEAM);cur.swap(nx);if(cur.empty()||cur[0].r==0)break;printf(" d%d %.3f(%s;",d,cur[0].r,cur[0].s.c_str());for(int q:cur[0].d)printf("%d",q);printf(")");}}
  printf("\n");fflush(stdout);}}
