// coloured version, leftover shapes: colour X has j>=1 doubly flagged officers and no free one, the other colour has >= j free ones. Exact N by L_fg = L_f0 + L_0g - L_00.
// left w5 OUT < exactc.txt : for every tuple the maximum of N/w over these shapes divided by the exact c of run2; only totals (v',v) with Nbar/w > c matter.
#include "exact.hpp"
int main(int c,char**v){double w[5];for(int i=0;i<5;i++)w[i]=atof(v[1+i]);Tab T;Ex X;X.initC();vector<double> W(50625);for(int v1=0;v1<225;v1++)for(int u=0;u<225;u++){auto x=T.ogh[v1],y=T.ogh[u];W[v1*225+u]=pow(w[2],x[0]+x[1])*pow(w[3],x[2])*pow(w[0],y[0]+y[1])*pow(w[1],y[2]);}
 set<string> done;{ifstream f(v[6]);string l;while(getline(f,l)){stringstream z(l);string a,b,d,e;z>>a>>b>>d>>e;done.insert(a+" "+b+" "+d+" "+e);}}FILE*O=fopen(v[6],"a");string line;
 while(getline(cin,line)){stringstream z(line);int n,a,b,cap;double cf,cb;z>>n>>a>>b>>cap>>cf>>cb;{char q[60];sprintf(q,"%d %d %d %d",n,a,b,cap);if(done.count(q))continue;}double best=0;long ev=0,cand=0,vec=0;string arg;map<array<int,10>,double> memo;map<array<int,5>,Ex::Pre> pm;
  for(int pc=0;pc<2;pc++){T.build(n,pc);vector<double> N;T.get(a,b,cap,N);memo.clear();pm.clear();
   for(int id=0;id<50625;id++){double ww=W[id]*(pc?w[4]:1);if(N[id]/ww<=cb)continue;cand++;auto x=T.ogh[id/225],y=T.ogh[id%225];int F=n-T.sz[id/225]-T.sz[id%225];
    for(int same=0;same<2;same++)for(int od=0;od<=y[0];od++)for(int Xc=0;Xc<2;Xc++){ // Xc 0: dark = colour of M's king
      int kO=Xc==0?od:y[0]-od,k2=Xc==0?y[1]:y[2]; // km flags of colour X: orth kO, second type (diag if dark, knight if light) k2
      bool gl=(Xc==0)==(same==1); // kd classes of colour X: diag if colour of D's king, else orth and knight
      int d1=gl?x[1]:x[0],d2=gl?0:x[2];
      for(int A=0;A<=kO;A++)for(int B=0;A+B<=kO;B++)for(int C=0;C<=k2;C++)for(int D=0;C+D<=k2;D++){int j=A+B+C+D;if(!j||A+C>d1||B+D>d2)continue;int Fy=F+j;if(Fy<j)continue; // n = singles + j + Fy with singles = p+q-2j
        // totals include doubles: distinct officers = p+q-j+Fy = n
        vec++;int ty[4]={A,B,C,D};double tot=0;int a4[4],b4[4];
        function<void(int,double)> rec=[&](int t,double co){if(t==4){int fx=0,m1=0,m2=0,g1=0,g2=0;for(int i=0;i<4;i++){fx+=ty[i]-a4[i]-b4[i];(i<2?m1:m2)+=ty[i]-a4[i];(i%2==0?g1:g2)+=ty[i]-b4[i];}
            array<int,3> xx=x,yy=y;int oo=od;if(gl)xx[1]-=g1;else xx[0]-=g1,xx[2]-=g2;yy[0]-=m1;if(Xc==0)oo-=m1,yy[1]-=m2;else yy[2]-=m2;
            int Fd=Xc==0?fx:Fy,Fl=Xc==0?Fy:fx;array<int,10> k{xx[0],xx[1],xx[2],yy[0],yy[1],yy[2],oo,same,Fd,Fl};auto it=memo.find(k);double val;if(it!=memo.end())val=it->second;else{array<int,5> pk{xx[0],xx[1],xx[2],same,pc};auto pi=pm.find(pk);if(pi==pm.end())pi=pm.emplace(pk,X.pre(xx,pc,same)).first;val=memo[k]=X.eval(pi->second,oo,yy[0]-oo,yy[1],yy[2],Fd,Fl,n,a,b,cap);ev++;}tot+=co*val;return;}
          for(int i=0;i<=ty[t];i++)for(int l=0;i+l<=ty[t];l++){a4[t]=i;b4[t]=l;int r=ty[t]-i-l;rec(t+1,co*X.C[ty[t]][i]*X.C[ty[t]-i][l]*(r&1?-1:1));}};
        rec(0,1);double q=tot/ww/cb;if(q>best){best=q;char s[120];sprintf(s,"pc%d %d%d%d %d+%d,%d,%d same%d X%d dbl %d%d%d%d Fy %d",pc,x[0],x[1],x[2],od,y[0]-od,y[1],y[2],same,Xc,A,B,C,D,Fy);arg=s;}}}}}
  fprintf(O,"%d %d %d %d  largest N/(c w) on leftover shapes %.6f  cand %ld vectors %ld evals %ld  %s\n",n,a,b,cap,best,cand,vec,ev,arg.c_str());fflush(O);}}
