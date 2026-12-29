// Compression of the pawn states with a certificate in the space of ALL column patterns (kappa = types of files d..7, N = final number of officers).
// U_i(kappa,N) <= sum_j a_ij C_j(kappa,N) for every i, kappa, N. C_j = function of a representative (or of a mixture), built from the coefficients of depth d+1.
// types: 0..6 = k pawns, any colours; 7: one white pawn; 8: two pawns, lower white; 9: two pawns, upper white. Types 7..9 only on files F-1, F+1 for some F.
// args: J7,J6,...  L  passes  out  dmin
#include "../../lp.hpp"
typedef vector<double> VD;static const int NN=31,NT=10;static const int Q28[NT]={0,1,2,3,4,5,6,7,8,13};static const int LEN[NT]={0,1,2,3,4,5,6,1,2,2};
static double Wk[7][9];struct Dep{int S;vector<int> cls;vector<array<vector<pair<int,int>>,NT>> tr;};static vector<Dep> D(9);
static LP lp;static long nlp=0,its=0,nfail=0;
struct Basis{int J=0;vector<VD> f;vector<array<vector<pair<int,double>>,NT>> B;vector<VD> al;/*al[state] dense J*/};static vector<Basis> bs(9);
typedef vector<double> Mat; // rows x NN
static vector<Mat> U(9),C(9);
static void stepU(int e,int t){auto&o=U[e];auto&in=U[e+1];o.assign((size_t)D[e].S*NN,0);for(int i=0;i<D[e].S;i++){double*q=&o[(size_t)i*NN];for(auto&x:D[e].tr[i][t]){const double*p=&in[(size_t)x.second*NN];double m=x.first;for(int n=0;n<NN;n++)q[n]+=m*p[n];}}}
static void stepC(int e,int t){auto&b=bs[e];auto&o=C[e];auto&in=C[e+1];o.assign((size_t)b.J*NN,0);for(int j=0;j<b.J;j++){double*q=&o[(size_t)j*NN];for(auto&x:b.B[j][t]){const double*p=&in[(size_t)x.first*NN];for(int n=0;n<NN;n++)q[n]+=x.second*p[n];}}}
static int ty[8];
static int NOX=0;static bool spOK(int d){if(NOX)return false;int c=0,p[8];for(int e=d;e<8;e++)if(ty[e]>=7)p[c++]=e;return c==0||c==1||(c==2&&p[1]-p[0]==2);}
template<class Fn> static void dfs(int e,int d,Fn&fn){ // files 7 down to d ; U[e+1],C[e+1] are ready
 for(int t=0;t<NT;t++){ty[e]=t;if(t>=7){if(!spOK(e))continue;}int s=0;for(int x=e;x<8;x++)s+=LEN[ty[x]];if(s>16)continue;stepU(e,t);if(e>d||bs[d].J)stepC(e,t);if(e==d)fn();else dfs(e-1,d,fn);}ty[e]=0;}
int main(int ac,char**av){vector<int> Js;{stringstream s(av[1]);string p;while(getline(s,p,','))Js.push_back(stoi(p));}double L=atof(av[2]);int PASS=atoi(av[3]);int dmin=atoi(av[5]);NOX=getenv("NOX")!=0;
 auto cb=[](int n,int k){double r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return k>n?0.:r;};for(int k=0;k<7;k++)for(int j=0;j<9;j++)Wk[k][j]=j<=8-k?cb(6,k)*cb(8-k,j)*pow(.95,j):0;
 vector<VD> G8;{ifstream f(getenv("G8")?getenv("G8"):"g8.txt");string l;while(getline(f,l)){stringstream s(l);int c;s>>c;D[8].cls.push_back(c);VD v(NN);for(auto&x:v)s>>x;G8.push_back(v);}D[8].S=G8.size();}
 for(int d=0;d<8;d++){ifstream f("/home/claude/r3/tracks/lean5/vals/rows"+to_string(d)+".txt");string l;while(getline(f,l)){stringstream s(l);string p;getline(s,p,';');array<vector<pair<int,int>>,NT> a;int i=0;while(getline(s,p,';')){stringstream q(p);int x,y;for(int t=0;t<NT;t++)if(Q28[t]==i){stringstream q(p);while(q>>x>>y)a[t].push_back({x,y});}i++;}D[d].tr.push_back(a);}D[d].S=D[d].tr.size();}
 D[0].cls={0};for(int d=0;d<7;d++){D[d+1].cls.assign(D[d+1].S,-1);for(int i=0;i<D[d].S;i++)for(int q=0;q<7;q++)for(auto&e:D[d].tr[i][q])D[d+1].cls[e.second]=D[d].cls[i]+q;}
 vector<vector<VD>> F(9);for(int d=0;d<9;d++)F[d].assign(D[d].S,VD(NN,0));F[0][0][0]=1;for(int d=0;d<8;d++)for(int i=0;i<D[d].S;i++)for(int q=0;q<7;q++)for(auto&e:D[d].tr[i][q])for(int j=0;j<=8-q;j++)for(int n=0;n+j<NN;n++)F[d+1][e.second][n+j]+=Wk[q][j]*e.first*F[d][i][n];
 double DEL=getenv("DEL")?atof(getenv("DEL")):1e-5;vector<vector<VD>> F2=F;{vector<VD> Vx=G8;for(int d=8;d>=0;d--){if(d<8){vector<VD> w(D[d].S,VD(NN,0));for(int i=0;i<D[d].S;i++)for(int q=0;q<7;q++)for(auto&e:D[d].tr[i][q])for(int j=0;j<=8-q;j++)for(int n=0;n+j<NN;n++)w[i][n]+=Wk[q][j]*e.first*Vx[e.second][n+j];Vx=w;}
  VD mxv(NN,0);for(auto&v:Vx)for(int n=0;n<NN;n++)mxv[n]=max(mxv[n],v[n]);for(int i=0;i<D[d].S;i++){double ow=0,s=0;for(int n=0;n<NN;n++){ow+=F[d][i][n]*Vx[i][n];if(mxv[n]>0)s=max(s,Vx[i][n]/mxv[n]);}for(int n=0;n<NN;n++)if(mxv[n]>0&&s>0)F2[d][i][n]+=DEL*ow/(NN*max(Vx[i][n],1e-2*s*mxv[n]));}}}
 double TOT=0;VD sc(NN,0);for(int i=0;i<D[8].S;i++)for(int n=0;n<NN;n++)TOT+=F[8][i][n]*G8[i][n],sc[n]+=F[8][i][n]*G8[i][n];for(auto&x:sc)if(x==0)x=1;
 // scale of N: value function numbers divided so that the contribution of each N is comparable
 U[8].resize((size_t)D[8].S*NN);for(int i=0;i<D[8].S;i++)for(int n=0;n<NN;n++)U[8][(size_t)i*NN+n]=G8[i][n]/TOT;bs[8].J=NN;for(int n=0;n<NN;n++){VD f(NN,0);f[n]=1;bs[8].f.push_back(f);}C[8].assign(NN*NN,0);for(int n=0;n<NN;n++)C[8][n*NN+n]=1;
 bs[8].al.resize(D[8].S);for(int i=0;i<D[8].S;i++){bs[8].al[i].assign(NN,0);for(int n=0;n<NN;n++)bs[8].al[i][n]=U[8][(size_t)i*NN+n];}
 auto t0=chrono::steady_clock::now();auto tm=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};FILE*fo=fopen(av[4],"w");fprintf(fo,"T %.17g\n",TOT);mt19937 rg(1);
 for(int d=7;d>=dmin;d--){int S=D[d].S,J=min(Js[min((int)Js.size()-1,7-d)],S);Basis&nb=bs[d+1];Basis&b=bs[d];b.J=0;
  // candidate row of a state in the basis of depth d+1
  auto rowOf=[&](int i){array<vector<pair<int,double>>,NT> r;for(int t=0;t<NT;t++){VD v(nb.J,0);for(auto&x:D[d].tr[i][t])for(int k=0;k<nb.J;k++)v[k]+=x.first*nb.al[x.second][k];for(int k=0;k<nb.J;k++)if(v[k]!=0)r[t].push_back({k,v[k]});}return r;};
  vector<VD> g[7];for(int q=0;q<7;q++){g[q].assign(nb.J,VD(NN,0));for(int r=0;r<nb.J;r++)for(int j=0;j<=8-q;j++)for(int n=0;n+j<NN;n++)g[q][r][n]+=Wk[q][j]*nb.f[r][n+j];}
  auto valOf=[&](const array<vector<pair<int,double>>,NT>&r){VD f(NN,0);for(int t=0;t<7;t++)for(auto&x:r[t])for(int n=0;n<NN;n++)f[n]+=x.second*g[t][x.first][n];return f;};
  // true value of each state in the present approximation: own cost
  vector<array<vector<pair<int,double>>,NT>> Rw(S);vector<VD> fv(S);VD own(S);double cur=0;for(int i=0;i<S;i++){Rw[i]=rowOf(i);fv[i]=valOf(Rw[i]);own[i]=0;for(int n=0;n<NN;n++)own[i]+=F[d][i][n]*fv[i][n];cur+=own[i];}
  // sample of rows by importance
  struct Row{int k;VD u;VD c;};vector<Row> smp;for(int half=0;half<2;half++){ // reservoir with weights (Efraimidis)
   priority_queue<pair<double,int>,vector<pair<double,int>>,greater<pair<double,int>>> pq;int R=half?600:500;size_t off0=smp.size();double ex=half?.05:.6;uniform_real_distribution<double> u01(1e-12,1);VD Fb(NN,0);for(int i=0;i<S;i++)for(int n=0;n<NN;n++)Fb[n]+=F[d][i][n];double fs=accumulate(Fb.begin(),Fb.end(),0.);for(auto&x:Fb)x/=fs;
   auto fn=[&](){double P[NN]={0};P[0]=1;double w=1;for(int e=d;e<8;e++){double Q[NN]={0};int k=LEN[ty[e]];if(ty[e]>=7)w*=.1;for(int n=0;n<NN;n++)if(P[n]>0)for(int j=0;j<=8-k&&n+j<NN;j++)Q[n+j]+=P[n]*Wk[k][j];memcpy(P,Q,sizeof P);}
     for(int N=0;N<NN;N++){double pw=0;for(int n=0;n<=N;n++)pw+=Fb[n]*P[N-n];if(pw<=0)continue;double m=0;for(int i=0;i<S;i++)m+=U[d][(size_t)i*NN+N]*own[i];if(m<=0)continue;double key=log(u01(rg))/pow(m*pw*w,ex);if((int)pq.size()<R||key>pq.top().first){Row r;r.u.resize(S);for(int i=0;i<S;i++)r.u[i]=U[d][(size_t)i*NN+N];int slot;if((int)pq.size()<R){slot=smp.size();(void)off0;smp.push_back(r);}else{slot=pq.top().second;pq.pop();smp[slot]=r;}pq.push({key,slot});}}};
   dfs(7,d,fn);}
  int R=smp.size();
  // choice of representatives: greedy single cover on the sample, then insertion of the worst after LPs
  vector<int> reps;{vector<float> X((size_t)S*R);for(int k=0;k<R;k++){double mx=1e-300;for(int i=0;i<S;i++)mx=max(mx,smp[k].u[i]/own[i]);for(int i=0;i<S;i++)X[(size_t)i*R+k]=smp[k].u[i]/own[i]/mx;}
   vector<vector<float>> cst(S);VD best(S,1e30);{VD fc(NN,0);for(int i=0;i<S;i++)for(int n=0;n<NN;n++)fc[n]+=fv[i][n]*cur/S/own[i];for(int i=0;i<S;i++){double z=0;for(int n=0;n<NN;n++)z+=F2[d][i][n]*fc[n];best[i]=own[i]*S/cur*z;}}int J0=max(1,(int)(J*(getenv("J0")?atof(getenv("J0")):.67)));vector<float> Cm((size_t)S*S);
   for(int j=0;j<S;j++){const float*y=&X[(size_t)j*R];double fj=0;vector<float> iv(R);for(int k=0;k<R;k++)iv[k]=y[k]>0?1/y[k]:1e30f;for(int i=0;i<S;i++){const float*x=&X[(size_t)i*R];float m=0;for(int k=0;k<R;k++)m=max(m,x[k]*iv[k]);double c=0;for(int n=0;n<NN;n++)c+=F2[d][i][n]*fv[j][n];Cm[(size_t)j*S+i]=(float)min(1e30,m*c*own[i]/own[j]);}(void)fj;}
   for(int z=0;z<J0;z++){int bj=-1;double bv=1e300;for(int j=0;j<S;j++){double v=0;const float*c=&Cm[(size_t)j*S];for(int i=0;i<S;i++)v+=min(best[i],(double)c[i]);if(v<bv)bv=v,bj=j;}reps.push_back(bj);const float*c=&Cm[(size_t)bj*S];for(int i=0;i<S;i++)best[i]=min(best[i],(double)c[i]);}printf("   single cover %.4f\n",accumulate(best.begin(),best.end(),0.)/cur-1);}
  // covers = mixtures of the states of a group of classes
  vector<int> grp(S);int NG=0;{map<int,int> id;for(int i=0;i<S;i++){int c=D[d].cls[i];int g=c<=2?0:c>=10?8:c-2;if(!id.count(g)){int z=id.size();id[g]=z;}grp[i]=id[g];}NG=id.size();}VD own_g(NG,0);vector<int> cntg(NG,0);for(int i=0;i<S;i++)own_g[grp[i]]+=own[i],cntg[grp[i]]++;for(int g=0;g<NG;g++)own_g[g]/=cntg[g];int nrep=0;
  double KAP=getenv("KAP")?atof(getenv("KAP")):64;VD cw(S);{VD Vm(NN,0);for(int i=0;i<S;i++)for(int n=0;n<NN;n++)Vm[n]=max(Vm[n],fv[i][n]);VD ss(S,0),sg(NG,0);for(int i=0;i<S;i++){for(int n=0;n<NN;n++)if(Vm[n]>0)ss[i]=max(ss[i],fv[i][n]/Vm[n]);sg[grp[i]]+=ss[i]/cntg[grp[i]];}
   for(int i=0;i<S;i++)cw[i]=min(own_g[grp[i]]/own[i],KAP*sg[grp[i]]/ss[i]);}
  auto build=[&](){b.J=0;b.f.clear();b.B.clear();for(int r:reps){b.B.push_back(Rw[r]);b.f.push_back(fv[r]);b.J++;}nrep=b.J;for(int gr=0;gr<NG;gr++){array<vector<pair<int,double>>,NT> cv;for(int t=0;t<NT;t++){VD v(nb.J,0);for(int i=0;i<S;i++)if(grp[i]==gr)for(auto&x:Rw[i][t])v[x.first]+=x.second*cw[i];for(int k=0;k<nb.J;k++)if(v[k]!=0)cv[t].push_back({k,v[k]});}b.B.push_back(cv);b.f.push_back(valOf(cv));b.J++;}};
  build();
  // values of the basis on the sampled rows need the same pass: evaluate rows again with C
  vector<vector<pair<VD,double>>> act(S); // per state: extra rows (C values, u)
  vector<pair<VD,VD>> glob; // sampled rows: C values, u for all states
  auto resample=[&](){glob.clear();for(int half=0;half<2;half++){priority_queue<pair<double,int>,vector<pair<double,int>>,greater<pair<double,int>>> pq;mt19937 g2(7);uniform_real_distribution<double> u01(1e-12,1);VD Fb(NN,0);for(int i=0;i<S;i++)for(int n=0;n<NN;n++)Fb[n]+=F[d][i][n];double fs=accumulate(Fb.begin(),Fb.end(),0.);for(auto&x:Fb)x/=fs;int RR=half?150:250;double ex=half?.05:.5;
   auto fn=[&](){double P[NN]={0};P[0]=1;double w=1;for(int e=d;e<8;e++){double Q[NN]={0};int k=LEN[ty[e]];if(ty[e]>=7)w*=.1;for(int n=0;n<NN;n++)if(P[n]>0)for(int j=0;j<=8-k&&n+j<NN;j++)Q[n+j]+=P[n]*Wk[k][j];memcpy(P,Q,sizeof P);}
    for(int N=0;N<NN;N++){double pw=0;for(int n=0;n<=N;n++)pw+=Fb[n]*P[N-n];double cv=0;for(int gr=0;gr<NG;gr++)cv+=C[d][(size_t)(nrep+gr)*NN+N];if(pw<=0||cv<=0)continue;double key=log(u01(g2))/pow(cv*pw*w,ex);if((int)pq.size()<RR||key>pq.top().first){pair<VD,VD> r;r.first.resize(b.J);for(int j=0;j<b.J;j++)r.first[j]=C[d][(size_t)j*NN+N];r.second.resize(S);for(int i=0;i<S;i++)r.second[i]=U[d][(size_t)i*NN+N];int slot;if((int)pq.size()<RR){slot=glob.size();glob.push_back(r);}else{slot=pq.top().second;pq.pop();glob[slot]=r;}pq.push({key,slot});}}};
   dfs(7,d,fn);}};
  vector<VD> a(S);VD val(S);
  auto solve=[&](int i)->double{int nB=b.J;VD cost(nB,0),u(nB);for(int j=0;j<nB;j++){for(int n=0;n<NN;n++)cost[j]+=F2[d][i][n]*b.f[j][n];u[j]=own[i]/max(cost[j],1e-9*own[i]);}int m=glob.size()+act[i].size();VD A((size_t)m*nB),bb(m),c(nB,1.),x;
    for(int k=0;k<m;k++){const VD&cv=k<(int)glob.size()?glob[k].first:act[i][k-glob.size()].first;double ub=k<(int)glob.size()?glob[k].second[i]:act[i][k-glob.size()].second;double mx=ub,sl=0;for(int j=0;j<nB;j++)mx=max(mx,cv[j]*u[j]),sl+=cv[j]*u[j];if(mx<=0)mx=1;for(int j=0;j<nB;j++)A[(size_t)k*nB+j]=cv[j]*u[j]/mx;bb[k]=(ub+L*sl)/mx;}
    nlp++;bool ok=lp.solve(m,nB,A,bb,c,x);its+=lp.it;a[i].assign(nB,0);if(!ok){nfail++;a[i][nrep+grp[i]]=1/cw[i];}else for(int j=0;j<nB;j++)a[i][j]=(x[j]-L)*u[j];double v=0;for(int j=0;j<nB;j++)v+=a[i][j]*cost[j];return v;};
  double tt=0;
  while(true){resample();tt=0;for(int i=0;i<S;i++){auto it=find(reps.begin(),reps.end(),i);if(it!=reps.end()){a[i].assign(b.J,0);a[i][it-reps.begin()]=1;val[i]=own[i];}else val[i]=solve(i);tt+=val[i];}
    if((int)reps.size()>=J)break;int add=min(J-(int)reps.size(),max(3,J/9));vector<int> o(S);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return val[x]-own[x]>val[y]-own[y];});for(int k=0;k<add;k++)reps.push_back(o[k]);build();}
  printf("  depth %d J %d sampled rows loss %.5f t %.0f\n",d,b.J,tt/cur-1,tm());fflush(stdout);
  VD theta(S);double lossv=0;vector<vector<int>> wrst(S);VD wu(S),wc(S);
  for(int ps=0;ps<=PASS;ps++){ // pass: violations
   struct Vi{double v;int j;};vector<vector<pair<double,pair<VD,double>>>> vio(S);fill(theta.begin(),theta.end(),0.);vector<double> Am((size_t)S*b.J);for(int i=0;i<S;i++)for(int j=0;j<b.J;j++)Am[(size_t)i*b.J+j]=a[i][j];long nrow=0;
   auto fn=[&](){double Y[NN];for(int i=0;i<S;i++){const double*cv=&C[d][(size_t)(nrep+grp[i])*NN];const double*u=&U[d][(size_t)i*NN];for(int n=0;n<NN;n++)Y[n]=-u[n];const double*am=&Am[(size_t)i*b.J];for(int j=0;j<b.J;j++)if(am[j]!=0){const double*c=&C[d][(size_t)j*NN];double z=am[j];for(int n=0;n<NN;n++)Y[n]+=z*c[n];}
      for(int n=0;n<NN;n++)if(Y[n]<0&&cv[n]>0){double r=-Y[n]/cv[n];if(r>theta[i]){theta[i]=r;if(ps==PASS){auto&w_=wrst[i];w_.assign(ty+d,ty+8);w_.push_back(n);w_.push_back((int)(1e6*u[n]*1e-0/ (own[i]+1e-300)));wu[i]=u[n];wc[i]=cv[n];}}double thr=1e-6*1/cw[i];if(ps<PASS&&r>thr){auto&vv=vio[i];if(vv.size()<30||r>vv.back().first){pair<VD,double> row;row.second=u[n];row.first.resize(b.J);for(int j=0;j<b.J;j++)row.first[j]=C[d][(size_t)j*NN+n];vv.push_back({r,row});sort(vv.begin(),vv.end(),[](auto&x,auto&y){return x.first>y.first;});if(vv.size()>30)vv.pop_back();}}}
      nrow++;}};
   dfs(7,d,fn);
   VD ccost(S,0);tt=0;double fix=0;for(int i=0;i<S;i++){for(int n=0;n<NN;n++)ccost[i]+=F[d][i][n]*b.f[nrep+grp[i]][n];double v=0;for(int j=0;j<b.J;j++){double z=0;for(int n=0;n<NN;n++)z+=F[d][i][n]*b.f[j][n];v+=a[i][j]*z;}tt+=v;fix+=theta[i]*(1+1e-9)*ccost[i];}
   printf("   pass %d patterns %ld loss %.5f + repair %.5f t %.0f its/lp %.0f fail %ld\n",ps,nrow,tt/cur-1,fix/cur,tm(),(double)its/max(1L,nlp),nfail);fflush(stdout);
   if(ps==PASS){vector<int> o(S);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return theta[x]*ccost[x]>theta[y]*ccost[y];});for(int k=0;k<12;k++){int i=o[k];printf("      state %d s %d own %.2e repair %.2e row",i,0,own[i]/cur,theta[i]*ccost[i]/cur);for(int x:wrst[i])printf(" %d",x);printf(" u/cover %.3g\n",wu[i]/wc[i]);}for(int i=0;i<S;i++)a[i][nrep+grp[i]]+=theta[i]*(1+1e-9);lossv=(tt+fix)/cur-1;break;}
   for(int i=0;i<S;i++)if(vio[i].size()){for(auto&x:vio[i])act[i].push_back(x.second);solve(i);}}
  b.al=a;double real=0,nza=0,neg=0;for(int i=0;i<S;i++)for(int j=0;j<b.J;j++){double z=0;for(int n=0;n<NN;n++)z+=F[d][i][n]*b.f[j][n];real+=a[i][j]*z;nza+=fabs(a[i][j]*z)>1e-9*own[i];neg+=min(0.,a[i][j]*z);}double nzB=0;for(auto&x:b.B)for(int t=0;t<7;t++)nzB+=x[t].size();
  printf("depth %d states %d J %d loss %.5f total %.5f neg %.3f nzA %.1f nzB %.1f t %.0f\n",d,S,b.J,lossv,real-1,neg/real,nza/S,nzB/b.J,tm());fflush(stdout);
  for(int j=0;j<b.J;j++){fprintf(fo,"B %d %d",d,j);for(int t=0;t<NT;t++)for(auto&x:b.B[j][t])fprintf(fo," %d %d %.17g",t,x.first,x.second);fprintf(fo,"\n");}
  for(int i=0;i<S;i++){fprintf(fo,"A %d %d",d,i);for(int j=0;j<b.J;j++)if(a[i][j]!=0)fprintf(fo," %d %.17g",j,a[i][j]);fprintf(fo,"\n");}fflush(fo);}
}
