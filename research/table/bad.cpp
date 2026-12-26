// singles vectors with F=0 or small F: how far is N/w below c, as a function of p (kd flags) and q (km flags)
#include "table.hpp"
int main(int c,char**v){double w[5];for(int i=0;i<5;i++)w[i]=atof(v[1+i]);Tab T;int n,a,b,cap;double P;while(cin>>n>>a>>b>>cap>>P){vector<double> N;double R[2][17][17]={};double best=0;for(int pc=0;pc<2;pc++){T.build(n,pc);T.get(a,b,cap,N);for(int j=0;j<50625;j++)if(N[j]>0){auto x=T.ogh[j/225],y=T.ogh[j%225];double z=N[j]/(pow(w[2],x[0]+x[1])*pow(w[3],x[2])*pow(w[0],y[0]+y[1])*pow(w[1],y[2])*(pc?w[4]:1));best=max(best,z);double&r=R[pc][T.sz[j/225]][T.sz[j%225]];r=max(r,z);}}
 printf("%d %d %d %d\n",n,a,b,cap);for(int p=0;p<=16;p+=1){printf("p%2d:",p);for(int q=0;q<=16;q+=2)if(p+q<=n)printf(" %.3f",max(R[0][p][q],R[1][p][q])/best);printf("\n");}}}
