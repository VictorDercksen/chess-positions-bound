// cert6 mach.txt out.txt : integer certificate at depth 2, exactly as in Lean (LL with division by 2^sb); repairs the combinations A
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;typedef unsigned __int128 u128;
static const int NN=31,NT=10,Q28[NT]={0,1,2,3,4,5,6,7,8,13},LEN[NT]={0,1,2,3,4,5,6,1,2,2};
struct M{int S;vector<array<vector<pair<u64,int>>,NT>> tr;};static M U[9],C[9];static int sb,sa,Mb,ua,sig[NN];
static vector<u64> u[9],c[9];static vector<vector<pair<u64,int>>> A;static int ty[8];static long npat=0,nviol=0;
static bool spOK(int d){int k=0,p[8];for(int e=d;e<8;e++)if(ty[e]>=7)p[k++]=e;return k==0||k==1||(k==2&&p[1]-p[0]==2);}
static void step(M&m,int t,const vector<u64>&in,vector<u64>&o,int s){o.assign((size_t)m.S*NN,0);u128 a[NN];for(int i=0;i<m.S;i++){memset(a,0,sizeof a);for(auto&x:m.tr[i][t]){const u64*p=&in[(size_t)x.second*NN];for(int n=0;n<NN;n++)a[n]+=(u128)x.first*p[n];}for(int n=0;n<NN;n++)o[(size_t)i*NN+n]=(u64)(a[n]>>s);}}
static vector<double> mr,cost;static u64 mxU=0,mxC=0;static double tightest=1e300;
template<class F> static void dfs(int e,F&fn){for(int t=0;t<NT;t++){ty[e]=t;if(t>=7&&!spOK(e))continue;int s=0;for(int x=e;x<8;x++)s+=LEN[ty[x]];if(s>16)continue;step(U[e],t,u[e+1],u[e],0);step(C[e],t,c[e+1],c[e],sb);if(e==2)fn();else dfs(e-1,fn);}ty[e]=0;}
int main(int ac,char**av){ifstream f(av[1]);f>>sb>>sa>>Mb>>ua;for(int&x:sig)f>>x;int k;f>>k;C[8].S=k;c[8].resize(k*NN);for(auto&x:c[8])f>>x;
 auto rd=[&](){int n;f>>n;vector<pair<u64,int>> l(n);for(auto&x:l)f>>x.first>>x.second;return l;};
 for(int d=7;d>1;d--){f>>C[d].S;C[d].tr.resize(C[d].S);for(auto&r:C[d].tr)for(auto&l:r)l=rd();}f>>k;for(int i=0;i<k;i++)A.push_back(rd());
 for(int d=2;d<8;d++){ifstream g("/home/claude/r3/tracks/lean5/vals/rows"+to_string(d)+".txt");string l;while(getline(g,l)){stringstream s(l);string p;getline(s,p,';');array<vector<pair<u64,int>>,NT> a;int i=0;while(getline(s,p,';')){for(int t=0;t<NT;t++)if(Q28[t]==i){stringstream q(p);u64 x;int y;while(q>>x>>y)a[t].push_back({x,y});}i++;}U[d].tr.push_back(a);}U[d].S=U[d].tr.size();}
 {ifstream g("u8.txt");u64 x;vector<u64> v;while(g>>x)v.push_back(x);u[8]=v;U[8].S=v.size()/NN;}
 // typical cost of the functions
 {auto cb=[](int n,int k){double r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return k>n?0.:r;};vector<vector<double>> v(C[8].S,vector<double>(NN));for(int i=0;i<C[8].S;i++)for(int n=0;n<NN;n++)v[i][n]=ldexp((double)c[8][i*NN+n],sig[n]-112+3*n);
  for(int d=7;d>1;d--){vector<vector<double>> w(C[d].S,vector<double>(NN,0));for(int i=0;i<C[d].S;i++)for(int q=0;q<7;q++)for(auto&x:C[d].tr[i][q])for(int j=0;j<=8-q;j++)for(int n=0;n+j<NN;n++)w[i][n]+=cb(6,q)*cb(8-q,j)*pow(.95/8,j)*8*ldexp((double)x.first,-sb)*v[x.second][n+j];v=w;}
  for(auto&x:v){double s=0;for(int n=4;n<13;n++)s+=x[n]*cb(16,n)*pow(.95,n)/pow(8,n);cost.push_back(s);}}
 int S=U[2].S,J=C[2].S;printf("states %d functions %d\n",S,J);double c0=0;for(auto&l:A)for(auto&y:l)c0+=ldexp((double)y.first,-sa)*cost[y.second];
 for(int ps=0;ps<6;ps++){mr.assign((size_t)S*J,0);npat=nviol=0;auto t0=chrono::steady_clock::now();
  auto fn=[&](){npat++;for(int i=0;i<S;i++){u128 y[NN]={0};for(auto&x:A[i]){const u64*p=&c[2][(size_t)x.second*NN];for(int n=0;n<NN;n++)y[n]+=(u128)x.first*p[n];}const u64*p=&u[2][(size_t)i*NN];
    for(int n=0;n<NN;n++){mxU=max(mxU,p[n]);u128 q=(u128)p[n]<<ua;if(q>y[n]){nviol++;double d=(double)(q-y[n]);for(int j=0;j<J;j++){u64 z=c[2][(size_t)j*NN+n];double&r=mr[(size_t)i*J+j];r=z?max(r,d/z):1e300;}}}}};
  dfs(7,fn);double add=0;int ns=0;for(int i=0;i<S;i++){int b=-1;double bv=1e300;bool any=false;for(int j=0;j<J;j++){double r=mr[(size_t)i*J+j];if(r>0)any=true;if(r<1e299&&(ceil(r)+1)*cost[j]<bv)bv=(ceil(r)+1)*cost[j],b=j;}if(!any)continue;ns++;if(b<0){printf("state %d cannot be repaired\n",i);continue;}u64 z=(u64)ceil(mr[(size_t)i*J+b])+1;add+=ldexp(z*cost[b],-sa);bool fd=false;for(auto&x:A[i])if(x.second==b)x.first+=z,fd=true;if(!fd)A[i].push_back({z,b});}
  u64 mc=0;for(auto x:c[2])mc=max(mc,x);
  printf("pass %d: patterns %ld, violations %ld in %d states, repair %.2e of the cost, max U %.1f bits, %.0f s\n",ps,npat,nviol,ns,add/c0,log2((double)mxU),chrono::duration<double>(chrono::steady_clock::now()-t0).count());fflush(stdout);if(!ns)break;}
 // write back: copy of the input with the new A
 ifstream g(av[1]);string l;vector<string> all;while(getline(g,l))all.push_back(l);ofstream o(av[2]);for(size_t i=0;i+A.size()<all.size();i++)o<<all[i]<<"\n";for(auto&r:A){o<<r.size();for(auto&x:r)o<<" "<<x.first<<" "<<x.second;o<<"\n";}
 u64 ms=0;double nz=0;for(auto&r:A){u64 s=0;for(auto&x:r)s+=x.first;ms=max(ms,s);nz+=r.size();}printf("max sum of A %.3f, terms %.2f\n",ldexp((double)ms,-sa),nz/A.size());}
