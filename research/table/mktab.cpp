// mktab ln ld  kn kd  an ad  tn td  pn pd : weights line, knight (M's king), adjacent, knight (D's king), pawn, as fractions. Writes for every tuple the smallest INTEGER c with
// Nbar <= c * weight for all class vectors with p+q<=n. All comparisons in exact 256 bit integers.
#include "tabx.hpp"
int main(int c,char**v){long w[10];for(int i=0;i<10;i++)w[i]=atol(v[1+i]);TabX T;auto pw=[](long b,int e){U r=1;while(e--)r*=b;return r;};
 vector<U> nu(50625),de(50625);vector<long double> W(50625);for(int j=0;j<50625;j++){auto x=T.ogh[j/225],y=T.ogh[j%225];nu[j]=pw(w[0],y[0]+y[1])*pw(w[2],y[2])*pw(w[4],x[0]+x[1])*pw(w[6],x[2]);de[j]=pw(w[1],y[0]+y[1])*pw(w[3],y[2])*pw(w[5],x[0]+x[1])*pw(w[7],x[2]);W[j]=(long double)nu[j]/de[j];}
 set<array<int,3>> tu;long cnt=0;for(int n=0;n<=30;n++){tu.clear();for(int a=0;a<=8;a++)for(int b=0;b<=8;b++)for(int f=0;f<=min(a,b);f++){int cap=min(38+f-2*a-2*b-n,16-a-b);if(cap>=0)tu.insert({a,b,cap});}
  vector<array<int,3>> t(tu.begin(),tu.end());vector<U> cc(t.size(),0);vector<array<int,2>> arg(t.size());vector<U> N;
  for(int pc=0;pc<2;pc++){T.build(n,pc);for(size_t i=0;i<t.size();i++){T.get(t[i][0],t[i][1],t[i][2],N);auto ok=[&](int j,U C){U a=nu[j],d=de[j];U L=N[j];if(pc){L*=w[9];a*=w[8];}return le(mul(L,d),mul(C,a));};
    long double m=0;int j0=0;for(int j=0;j<50625;j++){long double r=(long double)N[j]/W[j];if(r>m)m=r,j0=j;}
    U lo=0,hi=(U)(m*1.3L)+2;while(lo<hi){U h=(lo+hi)/2;if(ok(j0,h))hi=h;else lo=h+1;}U C=max(lo,cc[i]);if(C>cc[i])arg[i]={pc,j0};
    for(int j=0;j<50625;j++)while(!ok(j,C)){C+=1+(C>>60);arg[i]={pc,j};}cc[i]=C;}}
  for(size_t i=0;i<t.size();i++){auto x=T.ogh[arg[i][1]/225],y=T.ogh[arg[i][1]%225];printf("%d %d %d %d %s  %d %d%d%d %d%d%d\n",n,t[i][0],t[i][1],t[i][2],str(cc[i]).c_str(),arg[i][0],x[0],x[1],x[2],y[0],y[1],y[2]);cnt++;}}
 fprintf(stderr,"%ld tuples\n",cnt);}
