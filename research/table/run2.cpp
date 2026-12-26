#include "exact.hpp"
// run2 w5 < tuples (n a b cap P): exact maximum c over all coloured class vectors without double flags, by branch and bound with the colour-free table
int main(int c,char**v){double w[5];for(int i=0;i<5;i++)w[i]=atof(v[1+i]);Tab T;Ex X;X.initC();auto t0=chrono::steady_clock::now();
 vector<double> W(50625);for(int v1=0;v1<225;v1++)for(int u=0;u<225;u++){auto x=T.ogh[v1],y=T.ogh[u];W[v1*225+u]=pow(w[2],x[0]+x[1])*pow(w[3],x[2])*pow(w[0],y[0]+y[1])*pow(w[1],y[2]);}
 int n,a,b,cap;double P,sf=0,se=0;map<int,vector<array<double,4>>> tu;while(cin>>n>>a>>b>>cap>>P)tu[n].push_back({(double)a,(double)b,(double)cap,P});
 for(auto it=tu.rbegin();it!=tu.rend();++it){n=it->first;vector<vector<double>> U[2];for(int pc=0;pc<2;pc++){T.build(n,pc);U[pc]=T.U;}
  for(auto&t:it->second){a=t[0];b=t[1];cap=t[2];P=t[3];vector<pair<double,int>> o;for(int pc=0;pc<2;pc++){T.U.swap(U[pc]);vector<double> N;T.get(a,b,cap,N);T.U.swap(U[pc]);for(int j=0;j<50625;j++)if(N[j]>0)o.push_back({N[j]/W[j]/(pc?w[4]:1),pc*50625+j});}
   sort(o.rbegin(),o.rend());double best=0;string arg;int k=0;long ev=0;for(;k<(int)o.size()&&o[k].first>best;k++){int pc=o[k].second/50625,j=o[k].second%50625;auto x=T.ogh[j/225],y=T.ogh[j%225];int F=n-T.sz[j/225]-T.sz[j%225];double ww=W[j]*(pc?w[4]:1);
     for(int same=0;same<2;same++){auto Pr=X.pre(x,pc,same);for(int od=0;od<=y[0];od++)for(int q=0;q<=F;q++){int Fd=F/2+(q%2?(q+1)/2:-(q/2));if(Fd<0||Fd>F)continue;double r=X.eval(Pr,od,y[0]-od,y[1],y[2],Fd,F-Fd,n,a,b,cap)/ww;ev++;if(r>best){best=r;char s[99];sprintf(s,"pc%d %d%d%d %d+%d,%d,%d same%d F %d+%d",pc,x[0],x[1],x[2],od,y[0]-od,y[1],y[2],same,Fd,F-Fd);arg=s;}}}}
   sf+=4*P*o[0].first;se+=4*P*best;printf("%d %d %d %d  free %.5e exact %.5e ratio %.4f cand %d ev %ld  %s  cum %.5e %.5e t=%.0f\n",n,a,b,cap,o[0].first,best,o[0].first/best,k,ev,arg.c_str(),sf,se,chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);}}}
